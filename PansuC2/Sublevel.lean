/-
Sublevel bounds (CKL-JS §2, CKL-JS Corollary 2.2 and CKL-JS Lemma 2.5), in an abstract form.

Setting: `E`, `F` finite-dimensional real normed spaces, `μ` a Haar measure on `E`, a parameter space `P`
(a real normed space; `P = ℝᵐ` in the source), and `G : P × E → F`, `C¹` near `{0} × K`, `K ⊆ E` compact.
If at every zero `x ∈ K` of `G(0,·)` the partial differential `D_x G(0,x)` has rank `≥ n`, then
there are `δ, r₀ > 0` and `C < ∞` with `μ(K ∩ {|G(s,·)| < r}) ≤ C rⁿ` for `|s| < δ`, `0 < r < r₀`
(`uniform_sublevel`), and the weighted bound `∫_{K ∩ {|G(s,·)| < r}} |G(s,·)|^{−γ} ≤ C rⁿ⁻ᵞ` for
`0 ≤ γ < n` follows (`uniform_sublevel_rpow`); in particular `{G(s,·) = 0} ∩ K` is null.

Proof (the source's): at a zero `x₀` choose coordinates `(a, b)` with `a = π ∘ G(0,·)` (`π` a projection
onto the range of `D_xG(0,x₀)`) and `b` linear; the map `x ↦ T⁻¹(a(s,x), b(x))` has differential `≈ Id`
near `(0, x₀)`, so it expands measure by at least `1/2` (`mul_le_addHaar_image_of_lt_det`, no injectivity
or differentiability of the inverse needed), and it maps `{|G(s,·)| < r}` into a set
`{|a| < c r, |b| ≤ M}`, whose measure is `(c r)^k` times a constant (linear scaling). Compactness of `K`
gives finitely many such neighbourhoods; off the zeros `|G|` is bounded below.
-/
module

public import PansuC2.Prelude

@[expose] public section

open Filter Topology Set MeasureTheory Metric Module
open scoped NNReal ENNReal

noncomputable section

namespace PansuC2

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {R K : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- Scaling of the "slab" `{‖a‖ < ρ, ‖b‖ ≤ M}` in linear coordinates `T = (a, b)`:
its measure is `ρ^{dim R}` times that of `{‖a‖ < 1, ‖b‖ ≤ M}`. -/
lemma addHaar_preimage_ball_prod (μ : Measure E) [μ.IsAddHaarMeasure] (T : E ≃L[ℝ] R × K)
    {ρ : ℝ} (hρ : 0 < ρ) (M : ℝ) :
    μ (T ⁻¹' (ball 0 ρ ×ˢ closedBall 0 M)) =
      ENNReal.ofReal (ρ ^ finrank ℝ R) * μ (T ⁻¹' (ball 0 1 ×ˢ closedBall 0 M)) := by
  set f : (R × K) →ₗ[ℝ] R × K := LinearMap.prodMap (ρ • LinearMap.id) LinearMap.id
  set e : (R × K) ≃ₗ[ℝ] E := T.symm.toLinearEquiv
  set L : E →ₗ[ℝ] E := (e : (R × K) →ₗ[ℝ] E) ∘ₗ f ∘ₗ (e.symm : E →ₗ[ℝ] R × K)
  have hL : ∀ y, L y = T.symm (ρ • (T y).1, (T y).2) := fun y => rfl
  have himg : T ⁻¹' (ball 0 ρ ×ˢ closedBall 0 M) = L '' (T ⁻¹' (ball 0 1 ×ˢ closedBall 0 M)) := by
    ext y
    simp only [mem_preimage, mem_prod, mem_ball_zero_iff, mem_closedBall_zero_iff, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨T.symm (ρ⁻¹ • (T y).1, (T y).2), ?_, ?_⟩
      · simp only [ContinuousLinearEquiv.apply_symm_apply]
        refine ⟨?_, h2⟩
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_lt_iff₀ hρ, mul_one]
        exact h1
      · rw [hL]
        simp only [ContinuousLinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hρ.ne',
          one_smul, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
    · rintro ⟨y', ⟨h1, h2⟩, rfl⟩
      rw [hL]
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      refine ⟨?_, h2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      calc ρ * ‖(T y').1‖ < ρ * 1 := mul_lt_mul_of_pos_left h1 hρ
        _ = ρ := mul_one ρ
  have hdet : LinearMap.det L = ρ ^ finrank ℝ R := by
    rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
      LinearMap.det_id, mul_one, mul_one]
  rw [himg, Measure.addHaar_image_linearMap, hdet, abs_of_pos (pow_pos hρ _)]

omit [BorelSpace E] [FiniteDimensional ℝ R] [FiniteDimensional ℝ K] in
/-- The slab `{‖a‖ < 1, ‖b‖ ≤ M}` has finite measure. -/
lemma addHaar_preimage_ball_prod_lt_top (μ : Measure E) [μ.IsAddHaarMeasure] (T : E ≃L[ℝ] R × K)
    (M : ℝ) : μ (T ⁻¹' (ball 0 1 ×ˢ closedBall 0 M)) < ⊤ := by
  refine (Bornology.IsBounded.measure_lt_top ?_)
  have hb : Bornology.IsBounded (ball (0 : R) 1 ×ˢ closedBall (0 : K) M) :=
    isBounded_ball.prod isBounded_closedBall
  have : T ⁻¹' (ball 0 1 ×ˢ closedBall 0 M) = T.symm '' (ball 0 1 ×ˢ closedBall 0 M) :=
    (T.symm.image_eq_preimage_symm _).symm
  rw [this]
  exact T.symm.lipschitzWith.isBounded_image hb

end Scaling

section Local

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The partial differential `D_x G(p)` of `G : P × E → F`. -/
def fderivSnd (G : P × E → F) (p : P × E) : E →L[ℝ] F :=
  (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ P E)

/-- **Local uniform sublevel bound** (proof of CKL-JS Lemma 2.5, one ball): near a point
`x₀`, for `|s|` small and every `r > 0`, `μ(B ∩ {|G(s,·)| < r}) ≤ C r^k`, `k = rank D_xG(0,x₀)`. -/
theorem local_uniform_sublevel (μ : Measure E) [μ.IsAddHaarMeasure] {G : P × E → F} {x₀ : E}
    (hG : ContDiffAt ℝ 1 G (0, x₀)) :
    ∃ B ∈ 𝓝 x₀, ∃ δ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : P, ‖s‖ < δ → ∀ r : ℝ, 0 < r →
      μ (B ∩ {x | ‖G (s, x)‖ < r}) ≤
        C * ENNReal.ofReal (r ^ finrank ℝ (LinearMap.range (fderivSnd G (0, x₀) : E →ₗ[ℝ] F))) := by
  classical
  set D := fderivSnd G (0, x₀)
  set R := LinearMap.range (D : E →ₗ[ℝ] F)
  set Kr := LinearMap.ker (D : E →ₗ[ℝ] F)
  obtain ⟨Rc, hRc⟩ := R.exists_isCompl
  obtain ⟨Kc, hKc⟩ := Kr.exists_isCompl
  set π : F →L[ℝ] R := (R.projectionOnto Rc hRc).toContinuousLinearMap
  set Q : E →L[ℝ] Kr := (Kr.projectionOnto Kc hKc).toContinuousLinearMap
  set T0 : E →ₗ[ℝ] R × Kr := (D : E →ₗ[ℝ] F).rangeRestrict.prod (Kr.projectionOnto Kc hKc)
  have hT0inj : Function.Injective T0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : (D : E →ₗ[ℝ] F).rangeRestrict v = 0 := congrArg Prod.fst hv
    have h2 : Kr.projectionOnto Kc hKc v = 0 := congrArg Prod.snd hv
    have hvK : v ∈ Kr := by
      rw [LinearMap.mem_ker]
      have := congrArg Subtype.val h1
      simpa using this
    rw [Submodule.projectionOnto_apply_of_mem_left hKc hvK] at h2
    exact congrArg Subtype.val h2
  have hdim : finrank ℝ E = finrank ℝ (R × Kr) := by
    rw [Module.finrank_prod]; exact (LinearMap.finrank_range_add_finrank_ker _).symm
  have hT0bij : Function.Bijective T0 :=
    ⟨hT0inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hT0inj⟩
  set T : E ≃L[ℝ] R × Kr := (LinearEquiv.ofBijective T0 hT0bij).toContinuousLinearEquiv
  -- the straightening map `Ψ(s, x) = T⁻¹(π G(s,x), Q x)`
  set Ψ : P × E → E := fun p => T.symm (π (G p), Q p.2)
  have hGs : HasStrictFDerivAt G (fderiv ℝ G (0, x₀)) (0, x₀) :=
    hG.hasStrictFDerivAt (by norm_num)
  set L : P × E →L[ℝ] E := (T.symm : R × Kr →L[ℝ] E).comp
    ((π.comp (fderiv ℝ G (0, x₀))).prod (Q.comp (ContinuousLinearMap.snd ℝ P E)))
  have hΨ : HasStrictFDerivAt Ψ L (0, x₀) :=
    (T.symm : R × Kr →L[ℝ] E).hasStrictFDerivAt.comp (0, x₀)
      ((π.hasStrictFDerivAt.comp (0, x₀) hGs).prodMk
        (Q.hasStrictFDerivAt.comp (0, x₀) hasStrictFDerivAt_snd))
  have hL : ∀ v : E, L (0, v) = v := by
    intro v
    have hπ : π (D v) = ⟨D v, LinearMap.mem_range_self _ v⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hRc _
    have hD : fderiv ℝ G (0, x₀) (0, v) = D v := rfl
    have hT : T v = (⟨D v, LinearMap.mem_range_self _ v⟩, Q v) := rfl
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd']
    rw [hD, hπ, ← hT]
    exact T.symm_apply_apply v
  -- measure expansion by at least `1/2` under maps close to the identity
  have hm : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal |(ContinuousLinearMap.id ℝ E).det| := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one,
      ENNReal.ofReal_one]
    exact_mod_cast (by norm_num : (2⁻¹ : ℝ≥0) < 1)
  obtain ⟨δ, hδ, hδpos⟩ := ((mul_le_addHaar_image_of_lt_det μ (ContinuousLinearMap.id ℝ E)
    hm).and self_mem_nhdsWithin).exists
  obtain ⟨W, hW, hWapprox⟩ := hΨ.approximates_deriv_on_nhds (Or.inr hδpos)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨δ₁, hδ₁, hδ₁u⟩ := Metric.mem_nhds_iff.mp hu
  set B := v ∩ ball x₀ 1
  refine ⟨B, inter_mem hv (ball_mem_nhds x₀ one_pos), δ₁, hδ₁, ?_⟩
  set M := ‖Q‖ * (‖x₀‖ + 1)
  set k := finrank ℝ R
  have hfin := addHaar_preimage_ball_prod_lt_top μ T M
  refine ⟨2 * ENNReal.ofReal ((‖π‖ + 1) ^ k) * μ (T ⁻¹' (ball 0 1 ×ˢ closedBall 0 M)), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hfin.ne
  intro s hs r hr
  set A := B ∩ {x | ‖G (s, x)‖ < r}
  have hsu : s ∈ u := hδ₁u (mem_ball_zero_iff.mpr hs)
  have happrox : ApproximatesLinearOn (fun x => Ψ (s, x)) (ContinuousLinearMap.id ℝ E) A δ := by
    intro x hx x' hx'
    have h := hWapprox _ (huv (show ((s, x) : P × E) ∈ u ×ˢ v from ⟨hsu, hx.1.1⟩))
      _ (huv (show ((s, x') : P × E) ∈ u ×ˢ v from ⟨hsu, hx'.1.1⟩))
    have e1 : ((s, x) : P × E) - (s, x') = (0, x - x') := by ext <;> simp
    rw [e1, hL, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at h
    simpa using h
  have h1 := hδ A (fun x => Ψ (s, x)) happrox
  have hsub : (fun x => Ψ (s, x)) '' A ⊆ T ⁻¹' (ball 0 ((‖π‖ + 1) * r) ×ˢ closedBall 0 M) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [mem_preimage, Ψ, ContinuousLinearEquiv.apply_symm_apply, mem_prod,
      mem_ball_zero_iff, mem_closedBall_zero_iff]
    have hxr : ‖G (s, x)‖ < r := hx.2
    have hxb : ‖x - x₀‖ < 1 := by rw [← dist_eq_norm]; exact hx.1.2
    constructor
    · calc ‖π (G (s, x))‖ ≤ ‖π‖ * ‖G (s, x)‖ := π.le_opNorm _
        _ < (‖π‖ + 1) * r := by nlinarith [norm_nonneg π, norm_nonneg (G (s, x))]
    · calc ‖Q x‖ ≤ ‖Q‖ * ‖x‖ := Q.le_opNorm _
        _ ≤ ‖Q‖ * (‖x₀‖ + 1) := by
          gcongr
          calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
            _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
            _ ≤ ‖x₀‖ + 1 := by linarith
  have h2 := measure_mono (μ := μ) hsub
  rw [addHaar_preimage_ball_prod μ T (by positivity) M, mul_pow,
    ENNReal.ofReal_mul (by positivity)] at h2
  have h3 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ A ≤
      ENNReal.ofReal ((‖π‖ + 1) ^ k) * ENNReal.ofReal (r ^ k) *
        μ (T ⁻¹' (ball 0 1 ×ˢ closedBall 0 M)) := h1.trans h2
  calc μ A = 2 * (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ A) := by
        rw [← mul_assoc, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (ENNReal.ofReal ((‖π‖ + 1) ^ k) * ENNReal.ofReal (r ^ k) *
        μ (T ⁻¹' (ball 0 1 ×ˢ closedBall 0 M))) := by gcongr
    _ = _ := by ring

end Local

section Global

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- One neighbourhood of the covering: at a zero of `G(0,·)` with rank `≥ n` (bound `C rⁿ` for
`r < 1`), or at a nonzero point (the sublevel set is empty for small `r`). -/
lemma eventually_local_sublevel (μ : Measure E) [μ.IsAddHaarMeasure] {G : P × E → F} {x₀ : E}
    (hG : ContDiffAt ℝ 1 G (0, x₀)) {n : ℕ}
    (hrank : G (0, x₀) = 0 → n ≤ finrank ℝ (LinearMap.range (fderivSnd G (0, x₀) : E →ₗ[ℝ] F))) :
    ∃ B ∈ 𝓝 x₀, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ),
      μ (B ∩ {x | ‖G (p.1, x)‖ < p.2}) ≤ C * ENNReal.ofReal (p.2 ^ n) := by
  by_cases h0 : G (0, x₀) = 0
  · obtain ⟨B, hB, δ, hδ, C, hC, hbound⟩ := local_uniform_sublevel μ hG
    refine ⟨B, hB, C, hC, ?_⟩
    have h1 : ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ), p ∈ ball (0 : P) δ ×ˢ (Ioi 0 ∩ Iio 1) :=
      prod_mem_prod (ball_mem_nhds 0 hδ)
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)))
    filter_upwards [h1] with p hp
    obtain ⟨hs, hr0, hr1⟩ := hp
    refine (hbound p.1 (mem_ball_zero_iff.mp hs) p.2 hr0).trans ?_
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one
      (le_of_lt (mem_Ioi.mp hr0)) (le_of_lt (mem_Iio.mp hr1)) (hrank h0))) C
  · have hpos : 0 < ‖G (0, x₀)‖ := norm_pos_iff.mpr h0
    have hc : 0 < ‖G (0, x₀)‖ / 2 := by positivity
    have hev : ∀ᶠ p in 𝓝 ((0 : P), x₀), ‖G (0, x₀)‖ / 2 < ‖G p‖ :=
      hG.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self hpos))
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hev
    refine ⟨v, hv, 0, ENNReal.zero_ne_top, ?_⟩
    have h1 : ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ), p ∈ u ×ˢ Iio (‖G (0, x₀)‖ / 2) :=
      prod_mem_prod hu (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc))
    filter_upwards [h1] with p hp
    obtain ⟨hs, hr⟩ := hp
    have : v ∩ {x | ‖G (p.1, x)‖ < p.2} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hx
      have := huv (show (p.1, x) ∈ u ×ˢ v from ⟨hs, hx⟩)
      exact le_of_lt (lt_trans (mem_Iio.mp hr) this)
    rw [this, measure_empty, zero_mul]

/-- **Uniform sublevel bound** (CKL-JS Lemma 2.5, `γ = 0`; at `s = 0` this is
CKL-JS Corollary 2.2 for `γ = 0`): if `G` is `C¹` near `{0} × K`, `K` compact, and `rank D_xG(0,x) ≥ n` at
every zero `x ∈ K` of `G(0,·)`, then `μ(K ∩ {|G(s,·)| < r}) ≤ C rⁿ` for all `(s, r)` near `(0, 0⁺)`. -/
theorem uniform_sublevel_eventually (μ : Measure E) [μ.IsAddHaarMeasure] {G : P × E → F}
    {K : Set E} (hK : IsCompact K) (hG : ∀ x ∈ K, ContDiffAt ℝ 1 G (0, x)) {n : ℕ}
    (hrank : ∀ x ∈ K, G (0, x) = 0 →
      n ≤ finrank ℝ (LinearMap.range (fderivSnd G (0, x) : E →ₗ[ℝ] F))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ),
      μ (K ∩ {x | ‖G (p.1, x)‖ < p.2}) ≤ C * ENNReal.ofReal (p.2 ^ n) := by
  classical
  have hloc : ∀ x ∈ K, ∃ B ∈ 𝓝 x, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ),
      μ (B ∩ {y | ‖G (p.1, y)‖ < p.2}) ≤ C * ENNReal.ofReal (p.2 ^ n) := fun x hx =>
    eventually_local_sublevel μ (hG x hx) (hrank x hx)
  choose! B hB C hC hev using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover B hB
  refine ⟨∑ x ∈ t, C x, ENNReal.sum_ne_top.mpr fun x hx => hC x (htK x hx), ?_⟩
  filter_upwards [(Filter.eventually_all_finset t).mpr fun x hx => hev x (htK x hx)] with p hp
  calc μ (K ∩ {x | ‖G (p.1, x)‖ < p.2})
      ≤ μ (⋃ x ∈ t, B x ∩ {y | ‖G (p.1, y)‖ < p.2}) := by
        refine measure_mono fun y hy => ?_
        obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hcov hy.1)
        exact mem_iUnion₂.mpr ⟨x, hx, hyx, hy.2⟩
    _ ≤ ∑ x ∈ t, μ (B x ∩ {y | ‖G (p.1, y)‖ < p.2}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ t, C x * ENNReal.ofReal (p.2 ^ n) := Finset.sum_le_sum fun x hx => hp x hx
    _ = (∑ x ∈ t, C x) * ENNReal.ofReal (p.2 ^ n) := (Finset.sum_mul _ _ _).symm

/-- `uniform_sublevel_eventually` with explicit constants `δ, r₀, C` (CKL-JS Lemma 2.5, `γ = 0`). -/
theorem uniform_sublevel (μ : Measure E) [μ.IsAddHaarMeasure] {G : P × E → F}
    {K : Set E} (hK : IsCompact K) (hG : ∀ x ∈ K, ContDiffAt ℝ 1 G (0, x)) {n : ℕ}
    (hrank : ∀ x ∈ K, G (0, x) = 0 →
      n ≤ finrank ℝ (LinearMap.range (fderivSnd G (0, x) : E →ₗ[ℝ] F))) :
    ∃ δ > 0, ∃ r₀ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : P, ‖s‖ < δ → ∀ r : ℝ, 0 < r → r < r₀ →
      μ (K ∩ {x | ‖G (s, x)‖ < r}) ≤ C * ENNReal.ofReal (r ^ n) := by
  obtain ⟨C, hC, hev⟩ := uniform_sublevel_eventually μ hK hG hrank
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.mp hpa
  obtain ⟨r₀, hr₀, hr₀b⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hpb)
  refine ⟨δ, hδ, r₀, hr₀, C, hC, fun s hs r hr hrr => ?_⟩
  refine hp (hδa (by rwa [dist_zero_right])) (hr₀b ?_ hr)
  rw [Real.dist_eq, sub_zero, abs_of_pos hr]
  exact hrr

end Global

section Weighted

variable {α : Type*} [MeasurableSpace α]

lemma dyadic_identity {r γ : ℝ} (hr : 0 < r) (n k : ℕ) :
    (r * (2 : ℝ)⁻¹ ^ (k + 1)) ^ (-γ) * (r * (2 : ℝ)⁻¹ ^ k) ^ n =
      r ^ ((n : ℝ) - γ) * 2 ^ γ * ((2 : ℝ)⁻¹ ^ ((n : ℝ) - γ)) ^ k := by
  have h1 : ∀ m : ℕ, (2 : ℝ)⁻¹ ^ m = (2 : ℝ) ^ (-(m : ℝ)) := fun m => by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have h2 : (2 : ℝ)⁻¹ ^ ((n : ℝ) - γ) = (2 : ℝ) ^ (γ - n) := by
    rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
  rw [h1, h1, h2, ← Real.rpow_natCast ((2 : ℝ) ^ (γ - n)) k, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (r * 2 ^ (-(k : ℝ))) n, Real.mul_rpow hr.le (by positivity),
    Real.mul_rpow hr.le (by positivity), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  have e : r ^ (-γ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * -γ) * (r ^ (n : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * n))
      = (r ^ (-γ) * r ^ (n : ℝ)) * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * -γ) *
        (2 : ℝ) ^ (-(k : ℝ) * n)) := by ring
  rw [e, ← Real.rpow_add hr, ← Real.rpow_add (by norm_num), mul_assoc,
    ← Real.rpow_add (by norm_num)]
  congr 2 <;> push_cast <;> ring

/-- From the sublevel measure bound to the weighted bound (CKL-JS Corollary 2.2, CKL-JS Lemma 2.5,
general `0 ≤ γ < n`), by a dyadic decomposition of `{g < r}`: if `μ(K ∩ {g < r}) ≤ C rⁿ` for
`0 < r < r₀`, then `∫_{K ∩ {g < r}} g^{−γ} ≤ C' r^{n−γ}` there, with `C' = C 2^γ/(1 − 2^{γ−n})`. -/
theorem lintegral_rpow_neg_le_of_sublevel {n : ℕ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < n) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ (μ : Measure α) {K : Set α} {g : α → ℝ} {r₀ : ℝ}, (∀ x, 0 ≤ g x) →
      (∀ r, 0 < r → r < r₀ → μ (K ∩ {x | g x < r}) ≤ C * ENNReal.ofReal (r ^ n)) →
      ∀ r, 0 < r → r < r₀ →
      ∫⁻ x in K ∩ {x | g x < r}, ENNReal.ofReal (g x) ^ (-γ) ∂μ ≤
        C' * ENNReal.ofReal (r ^ ((n : ℝ) - γ)) := by
  set q : ℝ := (2 : ℝ)⁻¹ ^ ((n : ℝ) - γ)
  have hnγ : 0 < (n : ℝ) - γ := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hnγ
  refine ⟨C * ENNReal.ofReal ((2 : ℝ) ^ γ) * (1 - ENNReal.ofReal q)⁻¹, ?_, ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) ?_
    rw [ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hq1)).ne'
  intro μ K g r₀ hg hbound r hr hrr
  set a : ℕ → ℝ := fun k => r * (2 : ℝ)⁻¹ ^ k
  have ha : ∀ k, 0 < a k := fun k => by positivity
  have hak : ∀ k, a k ≤ r := fun k => mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num)
    (by norm_num))
  have hlt : ∀ k, a k < r₀ := fun k => (hak k).trans_lt hrr
  set S : ℕ → Set α := fun k => K ∩ {x | g x < a k} ∩ {x | a (k + 1) ≤ g x}
  set Z : Set α := K ∩ {x | g x = 0}
  -- the zero set is null
  have hZ : μ Z = 0 := by
    have hle : ∀ k, μ Z ≤ C * ENNReal.ofReal (a k ^ n) := fun k =>
      (measure_mono (show Z ⊆ K ∩ {x | g x < a k} from fun x hx =>
        ⟨hx.1, by simp only [mem_ofPred_eq, hx.2.out]; exact ha k⟩)).trans
        (hbound _ (ha k) (hlt k))
    have htend : Tendsto (fun k => C * ENNReal.ofReal (a k ^ n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => a k ^ n) atTop (𝓝 0) := by
        have : Tendsto a atTop (𝓝 (r * 0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul r
        rw [mul_zero] at this
        have hn : n ≠ 0 := by
          rintro rfl; simp at hγ; linarith
        simpa [zero_pow hn] using this.pow n
      have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (Or.inr hC)
      simpa using h2
    exact le_antisymm (ge_of_tendsto' htend hle) bot_le
  -- the dyadic cover
  have hcov : K ∩ {x | g x < r} ⊆ Z ∪ ⋃ k, S k := by
    intro x ⟨hxK, hxr⟩
    rcases (hg x).eq_or_lt with h0 | hpos
    · exact Or.inl ⟨hxK, h0.symm⟩
    · right
      have hex : ∃ k, a (k + 1) ≤ g x := by
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hpos hr) (by norm_num : (2 : ℝ)⁻¹ < 1)
        refine ⟨k, ?_⟩
        have : a k < g x := by
          simp only [a]
          rw [lt_div_iff₀ hr] at hk
          linarith
        exact (show a (k + 1) ≤ a k by
          simp only [a, pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k]).trans
          this.le
      classical
      set k := Nat.find hex
      have hk : a (k + 1) ≤ g x := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨k, ⟨hxK, ?_⟩, hk⟩
      show g x < a k
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h]; simpa [a] using hxr
      · have := Nat.find_min hex (show k - 1 < k by omega)
        rw [not_le, show k - 1 + 1 = k by omega] at this
        exact this
  -- the bound on each dyadic piece
  have hpiece : ∀ k, ∫⁻ x in S k, ENNReal.ofReal (g x) ^ (-γ) ∂μ ≤
      C * ENNReal.ofReal (r ^ ((n : ℝ) - γ) * 2 ^ γ) * ENNReal.ofReal q ^ k := by
    intro k
    have hf : ∀ x ∈ S k, ENNReal.ofReal (g x) ^ (-γ) ≤ ENNReal.ofReal (a (k + 1) ^ (-γ)) := by
      intro x hx
      have hgx : 0 < g x := (ha (k + 1)).trans_le hx.2
      rw [ENNReal.ofReal_rpow_of_pos hgx]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (ha _) hx.2 (by linarith))
    calc ∫⁻ x in S k, ENNReal.ofReal (g x) ^ (-γ) ∂μ
        ≤ ∫⁻ x in S k, ENNReal.ofReal (a (k + 1) ^ (-γ)) ∂μ := setLIntegral_mono measurable_const hf
      _ = ENNReal.ofReal (a (k + 1) ^ (-γ)) * μ (S k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (a (k + 1) ^ (-γ)) * (C * ENNReal.ofReal (a k ^ n)) := by
          gcongr
          exact (measure_mono fun x hx => hx.1).trans (hbound _ (ha k) (hlt k))
      _ = C * ENNReal.ofReal (a (k + 1) ^ (-γ) * a k ^ n) := by
          rw [ENNReal.ofReal_mul (by positivity)]; ring
      _ = C * ENNReal.ofReal (r ^ ((n : ℝ) - γ) * 2 ^ γ) * ENNReal.ofReal q ^ k := by
          rw [mul_assoc, ← ENNReal.ofReal_pow hq0, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          exact dyadic_identity hr n k
  calc ∫⁻ x in K ∩ {x | g x < r}, ENNReal.ofReal (g x) ^ (-γ) ∂μ
      ≤ ∫⁻ x in Z ∪ ⋃ k, S k, ENNReal.ofReal (g x) ^ (-γ) ∂μ := lintegral_mono_set hcov
    _ ≤ ∫⁻ x in Z, ENNReal.ofReal (g x) ^ (-γ) ∂μ +
        ∫⁻ x in ⋃ k, S k, ENNReal.ofReal (g x) ^ (-γ) ∂μ := lintegral_union_le _ _ _
    _ ≤ 0 + ∑' k, ∫⁻ x in S k, ENNReal.ofReal (g x) ^ (-γ) ∂μ := by
        rw [setLIntegral_measure_zero _ _ hZ]
        exact add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ ≤ 0 + ∑' k, C * ENNReal.ofReal (r ^ ((n : ℝ) - γ) * 2 ^ γ) * ENNReal.ofReal q ^ k := by
        gcongr with k; exact hpiece k
    _ = C * ENNReal.ofReal ((2 : ℝ) ^ γ) * (1 - ENNReal.ofReal q)⁻¹ *
        ENNReal.ofReal (r ^ ((n : ℝ) - γ)) := by
        rw [zero_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.ofReal_mul (by positivity)]
        ring

end Weighted

section Consequences

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **CKL-JS Lemma 2.5** (weighted form, `0 ≤ γ < n`): under the hypotheses of `uniform_sublevel`,
`∫_{K ∩ {|G(s,·)| < r}} |G(s,·)|^{−γ} ≤ C r^{n−γ}` for `|s| < δ`, `0 < r < r₀`. -/
theorem uniform_sublevel_rpow (μ : Measure E) [μ.IsAddHaarMeasure] {G : P × E → F}
    {K : Set E} (hK : IsCompact K) (hG : ∀ x ∈ K, ContDiffAt ℝ 1 G (0, x)) {n : ℕ}
    (hrank : ∀ x ∈ K, G (0, x) = 0 →
      n ≤ finrank ℝ (LinearMap.range (fderivSnd G (0, x) : E →ₗ[ℝ] F)))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < n) :
    ∃ δ > 0, ∃ r₀ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : P, ‖s‖ < δ → ∀ r : ℝ, 0 < r → r < r₀ →
      ∫⁻ x in K ∩ {x | ‖G (s, x)‖ < r}, ENNReal.ofReal ‖G (s, x)‖ ^ (-γ) ∂μ ≤
        C * ENNReal.ofReal (r ^ ((n : ℝ) - γ)) := by
  obtain ⟨δ, hδ, r₀, hr₀, C, hC, hb⟩ := uniform_sublevel μ hK hG hrank
  obtain ⟨C', hC', hw⟩ := lintegral_rpow_neg_le_of_sublevel (α := E) hC hγ0 hγ
  exact ⟨δ, hδ, r₀, hr₀, C', hC', fun s hs r hr hrr =>
    hw μ (g := fun x => ‖G (s, x)‖) (fun _ => norm_nonneg _) (hb s hs) r hr hrr⟩

/-- CKL-JS Lemma 2.5, "in particular the zero set of `G(s,·)` in `K` is null" (`n ≥ 1`). -/
theorem uniform_sublevel_null (μ : Measure E) [μ.IsAddHaarMeasure] {G : P × E → F}
    {K : Set E} (hK : IsCompact K) (hG : ∀ x ∈ K, ContDiffAt ℝ 1 G (0, x)) {n : ℕ} (hn : 1 ≤ n)
    (hrank : ∀ x ∈ K, G (0, x) = 0 →
      n ≤ finrank ℝ (LinearMap.range (fderivSnd G (0, x) : E →ₗ[ℝ] F))) :
    ∃ δ > 0, ∀ s : P, ‖s‖ < δ → μ (K ∩ {x | G (s, x) = 0}) = 0 := by
  obtain ⟨δ, hδ, r₀, hr₀, C, hC, hb⟩ := uniform_sublevel μ hK hG hrank
  refine ⟨δ, hδ, fun s hs => le_antisymm ?_ bot_le⟩
  have hle : ∀ r, 0 < r → r < r₀ → μ (K ∩ {x | G (s, x) = 0}) ≤ C * ENNReal.ofReal (r ^ n) :=
    fun r hr hrr => (measure_mono (show K ∩ {x | G (s, x) = 0} ⊆ K ∩ {x | ‖G (s, x)‖ < r} from
      fun x hx => ⟨hx.1, by simp only [mem_ofPred_eq, hx.2.out, norm_zero]; exact hr⟩)).trans
        (hb s hs r hr hrr)
  have htend : Tendsto (fun r : ℝ => C * ENNReal.ofReal (r ^ n)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ n) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_pow n).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [zero_pow (by omega : n ≠ 0)] using this
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (Or.inr hC)
    simpa using h2
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  exact hle r hr.1 hr.2

end Consequences

end PansuC2
