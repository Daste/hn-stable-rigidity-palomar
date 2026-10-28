/-
CKL-JS Corollary 2.2 in a vertical graph chart, from the abstract sublevel bound (`Sublevel.lean`) and the
rank bound CKL-JS Corollary 2.2 (`graph_rank_DG`); the rank bound `rank DG_φ ≥ n` at the zeros of the
cofactor vector in an **arbitrary** chart (CKL-JS §2: "the same rank bound holds at the zeros of `G_ι`
in every chart"), proved intrinsically, and CKL-JS Corollary 2.2 in an arbitrary chart.
-/
module

public import PansuC2.GraphChart
public import PansuC2.Sublevel
public import PansuC2.CharNull
public import PansuC2.ChartVariation

@[expose] public section

open Complex Filter Topology Set MeasureTheory Module
open scoped ENNReal

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

variable {S : Set (V × ℝ)} {ch : C2Chart V S} {f : V → ℝ}

lemma IsGraphChart.contDiffAt_graphG (hg : IsGraphChart ch f) {z : V} (hz : z ∈ ch.U) :
    ContDiffAt ℝ 1 (graphG f) z := by
  have hf : ContDiffAt ℝ 2 f z := hg.contDiffOn.contDiffAt (ch.isOpen.mem_nhds hz)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right (m := 1) (by norm_num)
  unfold graphG gradE
  refine ContDiffAt.add ?_ (contDiffAt_id.const_smul I)
  exact ContDiffAt.sum fun a _ => (hD.clm_apply contDiffAt_const).smul contDiffAt_const

/-- **CKL-JS Corollary 2.2** in a vertical graph chart: for `K ⊆ U` compact and `0 ≤ γ < n` there are
`C, r₀ > 0` with `∫_{K ∩ {g < r}} g^{−γ} dz ≤ C r^{n−γ}` for `0 < r < r₀` (`g = |G|`, `G = ∇f + Jz`,
`dz` any Haar measure on `V ≅ ℝ^{2n}`; the integral is a lower Lebesgue integral, `0^{−γ} = ∞` for
`γ > 0`, so finiteness is part of the claim). -/
theorem graph_sublevel (hg : IsGraphChart ch f) {K : Set V} (hK : IsCompact K) (hKU : K ⊆ ch.U)
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < finrank ℂ V) :
    ∃ r₀ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∫⁻ z in K ∩ {z | ‖graphG f z‖ < r}, ENNReal.ofReal ‖graphG f z‖ ^ (-γ) ∂μ ≤
        C * ENNReal.ofReal (r ^ ((finrank ℂ V : ℝ) - γ)) := by
  set G : ℝ × V → V := fun p => graphG f p.2
  have hGc : ∀ z ∈ K, ContDiffAt ℝ 1 G (0, z) := fun z hz =>
    (hg.contDiffAt_graphG (hKU hz)).comp (0, z) contDiffAt_snd
  have hrank : ∀ z ∈ K, G (0, z) = 0 →
      finrank ℂ V ≤ finrank ℝ (LinearMap.range (fderivSnd G (0, z) : V →ₗ[ℝ] V)) := by
    intro z hz _
    have hd : fderivSnd G (0, z) = fderiv ℝ (graphG f) z := by
      have h0 : HasFDerivAt (graphG f) (fderiv ℝ (graphG f) z) ((0 : ℝ), z).2 :=
        ((hg.contDiffAt_graphG (hKU hz)).differentiableAt (by norm_num)).hasFDerivAt
      have h1 := h0.comp ((0 : ℝ), z) (hasFDerivAt_snd (p := ((0 : ℝ), z)))
      rw [fderivSnd, show G = graphG f ∘ Prod.snd from rfl, h1.fderiv]
      ext v; simp
    rw [hd]
    exact graph_rank_DG hg (hKU hz)
  obtain ⟨δ, hδ, r₀, hr₀, C, hC, hb⟩ := uniform_sublevel_rpow μ hK hGc hrank hγ0 hγ
  exact ⟨r₀, hr₀, C, hC, fun r hr hrr => hb 0 (by simpa using hδ) r hr hrr⟩

/-- Non-vacuity of `graph_sublevel`: the plane `t = 0` over `V = ℂ` (`G = Jz`, `n = 1`), `K` the closed
unit disc, `γ = 0`. -/
example : ∃ r₀ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
    ∫⁻ z in Metric.closedBall (0 : ℂ) 1 ∩ {z | ‖graphG (fun _ : ℂ => (0 : ℝ)) z‖ < r},
      ENNReal.ofReal ‖graphG (fun _ : ℂ => (0 : ℝ)) z‖ ^ (-(0 : ℝ)) ∂(volume : Measure ℂ) ≤
      C * ENNReal.ofReal (r ^ ((finrank ℂ ℂ : ℝ) - 0)) :=
  graph_sublevel isGraphChart_flatChart (isCompact_closedBall 0 1) (subset_univ _) volume
    le_rfl (by simp)

/-! ### The rank bound in an arbitrary chart -/

/-- Linear algebra of CKL-JS Corollary 2.2: if `A − A* = c J` with `c ≠ 0`, then `rank A ≥ n`. -/
theorem finrank_le_range_of_antisymm (A : V →ₗ[ℝ] V) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ a b, rip (A a) b - rip (A b) a = c * rip (I • a) b) :
    finrank ℂ V ≤ finrank ℝ (LinearMap.range A) := by
  have hAA : ∀ v, A v - LinearMap.adjoint A v = c • (I • v) := by
    intro v
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_sub_left, LinearMap.adjoint_inner_left, real_inner_smul_left, ← rip_eq_real_inner,
      ← rip_eq_real_inner, ← rip_eq_real_inner, rip_comm v]
    exact h v w
  have htop : (⊤ : Submodule ℝ V) ≤ LinearMap.range A ⊔ LinearMap.range (LinearMap.adjoint A) := by
    intro x _
    have hx : x = A ((-c⁻¹) • (I • x)) - LinearMap.adjoint A ((-c⁻¹) • (I • x)) := by
      rw [hAA, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
      have : ((c : ℝ) : ℂ) * I * ((-c⁻¹ : ℝ) : ℂ) * I = 1 := by
        have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
        push_cast
        field_simp
        rw [I_sq]; ring
      rw [this, one_smul]
    rw [hx]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right ⟨_, rfl⟩)
  have h1 := Submodule.finrank_mono htop
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range A)
    (LinearMap.range (LinearMap.adjoint A))
  rw [LinearMap.finrank_range_adjoint, finrank_top, finrank_real_of_complex] at *
  omega

section ChartRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Product rule at a zero of the vector factor: only continuity of the scalar factor is needed. -/
lemma hasFDerivAt_smul_of_eq_zero' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : E → ℝ} {a : E → F} {a' : E →L[ℝ] F} {y : E}
    (ha : HasFDerivAt a a' y) (h0 : a y = 0) (hk : ContinuousAt k y) :
    HasFDerivAt (fun x => k x • a x) (k y • a') y := by
  refine HasFDerivAt.of_isLittleO ?_
  have e : (fun x => k x • a x - k y • a y - (k y • a') (x - y)) =
      fun x => (k x - k y) • (a x - a y) + k y • (a x - a y - a' (x - y)) := by
    funext x
    simp only [smul_apply, h0, smul_zero, sub_zero, smul_sub, sub_smul]
    abel
  rw [e]
  refine Asymptotics.IsLittleO.add ?_ ?_
  · have h1 : (fun x => k x - k y) =o[𝓝 y] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using hk.tendsto.sub_const (k y)
    have := h1.smul_isBigO ha.isBigO_sub
    simpa using this
  · exact ha.isLittleO.const_smul_left (k y)

/-- **Rank bound in every chart** (CKL-JS §2, "the same rank bound holds at the zeros of `G_ι` in
every chart"; CKL-JS Corollary 2.2): at a characteristic point `y₀` of a `C²` chart with `C¹` unit normal,
`rank DG_φ(y₀) ≥ n` for the cofactor vector `G_φ`. Proved intrinsically: `G_φ = −c N_H ∘ φ`, and
differentiating `⟨N_H, ∂_vφ⟩ + N_T Θ(∂_vφ) = 0` at `y₀` gives `M − M* = −2N_T J` for
`M = D(N_H∘φ)(y₀) ∘ (dφ_z)⁻¹` (symmetric second derivatives). -/
theorem chart_rank_cofG {T : Set (V × ℝ)} {ch : C2Chart E T} {N : V × ℝ → V × ℝ}
    (hN : ChartNormal ch N) (b : Module.Basis (Fin (finrank ℝ V)) ℝ E) {y₀ : E}
    (hy₀ : y₀ ∈ ch.U) (hc : (N (ch.φ y₀)).1 = 0) :
    finrank ℂ V ≤ finrank ℝ (LinearMap.range (fderiv ℝ (cofG b ch.φ) y₀ : E →ₗ[ℝ] V)) := by
  have hE := finrank_E_of_basis (V := V) b
  have hU : ch.U ∈ 𝓝 y₀ := ch.isOpen.mem_nhds hy₀
  have hψ : ContDiffAt ℝ 2 ch.φ y₀ := ch.contDiff.contDiffAt hU
  have hNφ : ContDiffAt ℝ 1 (N ∘ ch.φ) y₀ := hN.contDiff.contDiffAt hU
  set M := fderiv ℝ (fun y => (N (ch.φ y)).1) y₀
  have hMd : HasFDerivAt (fun y => (N (ch.φ y)).1) M y₀ :=
    ((hNφ.fst).differentiableAt one_ne_zero).hasFDerivAt
  set M2 := fderiv ℝ (fun y => (N (ch.φ y)).2) y₀
  have hTd : HasFDerivAt (fun y => (N (ch.φ y)).2) M2 y₀ :=
    ((hNφ.snd).differentiableAt one_ne_zero).hasFDerivAt
  have hunit := hN.unit _ (ch.mapsTo hy₀)
  rw [hc, norm_zero] at hunit
  have hNT : (N (ch.φ y₀)).2 ≠ 0 := by rintro h; rw [h] at hunit; norm_num at hunit
  -- `θ_v(y₀) = 0`
  have hθ0 : ∀ v, Θc (ch.φ y₀) (fderiv ℝ ch.φ y₀ v) = 0 := by
    intro v
    have h1 := hN.normal y₀ hy₀ v
    rw [g1pair_eq, hc, rip_zero_left, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left hNT
  set D := fderiv ℝ ch.φ y₀
  set Aθ : E → E → ℝ := fun w v => (fderiv ℝ (fderiv ℝ ch.φ) y₀ w v).2 +
    (rip (I • (ch.φ y₀).1) (fderiv ℝ (fderiv ℝ ch.φ) y₀ w v).1 + rip (I • (D w).1) (D v).1)
  -- differentiating `⟨N_H, ∂_vφ⟩ + N_T θ_v ≡ 0` along `w`
  have hid : ∀ v w, rip (M w) (D v).1 + (N (ch.φ y₀)).2 * Aθ w v = 0 := by
    intro v w
    have hl : HasDerivAt (fun s : ℝ => y₀ + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y₀
    have hl0 : (fun s : ℝ => y₀ + s • w) 0 = y₀ := by simp
    have ha : HasDerivAt (fun s : ℝ => (N (ch.φ (y₀ + s • w))).1) (M w) 0 := by
      rw [← hl0] at hMd; exact hMd.comp_hasDerivAt (0 : ℝ) hl
    have hc' : HasDerivAt (fun s : ℝ => (N (ch.φ (y₀ + s • w))).2) (M2 w) 0 := by
      rw [← hl0] at hTd; exact hTd.comp_hasDerivAt (0 : ℝ) hl
    have hb : HasDerivAt (fun s : ℝ => (fderiv ℝ ch.φ (y₀ + s • w) v).1)
        (fderiv ℝ (fderiv ℝ ch.φ) y₀ w v).1 0 :=
      (ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_fderiv_line hψ v w)
    have hθ := hasDerivAt_theta_line hψ v w
    have hsum := (hasDerivAt_rip ha hb).add (hc'.mul hθ)
    have ht : Tendsto (fun s : ℝ => y₀ + s • w) (𝓝 0) (𝓝 y₀) := by
      have := hl.continuousAt.tendsto; simpa using this
    have hev : (fun s : ℝ => rip (N (ch.φ (y₀ + s • w))).1 (fderiv ℝ ch.φ (y₀ + s • w) v).1 +
        (N (ch.φ (y₀ + s • w))).2 * Θc (ch.φ (y₀ + s • w)) (fderiv ℝ ch.φ (y₀ + s • w) v)) =ᶠ[𝓝 0]
        fun _ => 0 := by
      filter_upwards [ht.eventually hU] with s hs
      have := hN.normal _ hs v
      rw [g1pair_eq] at this
      exact this
    have h0 := hsum.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
    simp only [zero_smul, add_zero, hc, rip_zero_left, zero_add] at h0
    rw [hθ0 v, mul_zero, zero_add] at h0
    exact h0
  have hsym := hψ.isSymmSndFDerivAt (by simp [minSmoothness])
  have hanti : ∀ v w, Aθ w v - Aθ v w = 2 * rip (I • (D w).1) (D v).1 := by
    intro v w
    have h3 : rip (I • (D v).1) (D w).1 = -rip (I • (D w).1) (D v).1 := by
      rw [rip_I_left, rip_comm]
    simp only [Aθ, hsym w v, h3]
    ring
  have hMM : ∀ v w, rip (M w) (D v).1 - rip (M v) (D w).1 =
      (-2 * (N (ch.φ y₀)).2) * rip (I • (D w).1) (D v).1 := by
    intro v w
    have h1 := hid v w
    have h2 := hid w v
    have h3 := hanti v w
    linear_combination h1 - h2 - (N (ch.φ y₀)).2 * h3
  -- `dφ_z` is an isomorphism `E ≅ V`
  let L : E →ₗ[ℝ] V := (LinearMap.fst ℝ V ℝ).comp (D : E →ₗ[ℝ] V × ℝ)
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv1 : (D v).1 = 0 := hv
    have hΘ := hθ0 v
    simp only [Θc, hv1, rip_zero_right, add_zero] at hΘ
    apply ch.immersion y₀ hy₀
    rw [map_zero]
    exact Prod.ext hv1 hΘ
  have hdim : finrank ℝ E = finrank ℝ V := by rw [hE, finrank_real_of_complex]
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hLinj
  let Le : E ≃ₗ[ℝ] V := LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩
  have hLe : ∀ a, (D (Le.symm a)).1 = a := fun a => Le.apply_symm_apply a
  let A' : V →ₗ[ℝ] V := (M : E →ₗ[ℝ] V) ∘ₗ (Le.symm : V →ₗ[ℝ] E)
  have hA' : ∀ a b, rip (A' a) b - rip (A' b) a = (-2 * (N (ch.φ y₀)).2) * rip (I • a) b := by
    intro a b
    have := hMM (Le.symm b) (Le.symm a)
    rw [hLe, hLe] at this
    exact this
  have hrank := finrank_le_range_of_antisymm A' (by
    intro h; apply hNT; linarith) hA'
  have hrange : LinearMap.range A' = LinearMap.range (M : E →ₗ[ℝ] V) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range Le.symm)
  rw [hrange] at hrank
  -- `DG_φ(y₀) = −c(y₀) M`
  have hcont : ContinuousAt (fun y => -chartDet ch N b y) y₀ :=
    ((continuousOn_chartDet hN b).continuousAt hU).neg
  have hG : HasFDerivAt (cofG b ch.φ) ((-chartDet ch N b y₀) • M) y₀ := by
    refine (hasFDerivAt_smul_of_eq_zero' hMd hc hcont).congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    rw [cofG_chart hN b hy]
  rw [hG.fderiv, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.range_smul _ _ (neg_ne_zero.mpr (chartDet_ne_zero hN b hy₀))]
  exact hrank

end ChartRank

/-! ### CKL-JS Corollary 2.2 / CKL-JS Lemma 2.5 for the perimeter densities in any chart -/

section ChartSublevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma contDiffAt_coordMat_entry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → Fin (finrank ℝ V + 1) → V × ℝ} {x : X}
    (hu : ∀ c, ContDiffAt ℝ 1 (fun y => u y c) x) :
    ContDiffAt ℝ 1 (fun y => fun r c => coordMat (u y) r c) x := by
  refine contDiffAt_pi.mpr fun r => contDiffAt_pi.mpr fun c => ?_
  cases r using Fin.cases with
  | zero => simpa [coordMat] using (hu c).snd
  | succ k =>
    have : (fun y => coordMat (u y) k.succ c) = fun y => inner ℝ (eV k) (u y c).1 := by
      funext y; simp [coordMat, rip_eq_real_inner]
    rw [this]
    exact contDiffAt_const.inner ℝ (hu c).fst

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma contDiffAt_gA {T : Set (V × ℝ)} (ch : C2Chart E T) (b : Module.Basis (Fin (finrank ℝ V)) ℝ E)
    (a : Fin (finrank ℝ V)) {y : E} (hy : y ∈ ch.U) : ContDiffAt ℝ 1 (gA ch b a) y := by
  have hψ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ ch.φ) y := hψ.fderiv_right (m := 1) (by norm_num)
  refine contDiffAt_coordMat_entry fun c => ?_
  cases c using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero, hor]
    have : (fun y => -rip (I • (ch.φ y).1) (eV a)) = fun y => -inner ℝ (I • (ch.φ y).1) (eV a) := by
      funext y; rw [rip_eq_real_inner]
    refine contDiffAt_const.prodMk ?_
    rw [this]
    exact ((contDiffAt_const.smul (hψ.of_le (by norm_num)).fst).inner ℝ contDiffAt_const).neg
  | succ j =>
    simp only [Matrix.cons_val_succ]
    exact hD.clm_apply contDiffAt_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma contDiffAt_gB {T : Set (V × ℝ)} (ch : C2Chart E T) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 2 W)
    (b : Module.Basis (Fin (finrank ℝ V)) ℝ E) (a : Fin (finrank ℝ V)) {y : E} (hy : y ∈ ch.U) :
    ContDiffAt ℝ 1 (gB ch W b a) y := by
  have hψ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hWψ : ContDiffAt ℝ 2 (W ∘ ch.φ) y := hW.contDiffAt.comp y hψ
  have hD : ContDiffAt ℝ 1 (fderiv ℝ (W ∘ ch.φ)) y := hWψ.fderiv_right (m := 1) (by norm_num)
  refine contDiffAt_coordMat_entry fun c => ?_
  cases c using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero]
    have : (fun y => -rip (I • (W (ch.φ y)).1) (eV a)) =
        fun y => -inner ℝ (I • (W (ch.φ y)).1) (eV a) := by
      funext y; rw [rip_eq_real_inner]
    refine contDiffAt_const.prodMk ?_
    rw [this]
    exact ((contDiffAt_const.smul (hWψ.of_le (by norm_num)).fst).inner ℝ contDiffAt_const).neg
  | succ j =>
    simp only [Matrix.cons_val_succ]
    exact hD.clm_apply contDiffAt_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cofactor vector `G(s, y) = G_{(Id+sW)∘φ}(y)` is jointly `C¹` for a `C²` field `W`. -/
lemma contDiffAt_gdens {T : Set (V × ℝ)} (ch : C2Chart E T) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 2 W) (b : Module.Basis (Fin (finrank ℝ V)) ℝ E) (s : ℝ) {y : E}
    (hy : y ∈ ch.U) :
    ContDiffAt ℝ 1 (fun p : ℝ × E => gdens ch W b p.1 p.2) (s, y) := by
  unfold gdens
  refine ContDiffAt.sum fun a _ => ?_
  have hM : ContDiffAt ℝ 1 (fun p : ℝ × E => gA ch b a p.2 + p.1 • gB ch W b a p.2) (s, y) :=
    ((contDiffAt_gA ch b a hy).comp (s, y) contDiffAt_snd).add
      (contDiffAt_fst.smul ((contDiffAt_gB ch hW b a hy).comp (s, y) contDiffAt_snd))
  have hdet : ContDiffAt ℝ 1 (fun p : ℝ × E => -detP (gA ch b a p.2 + p.1 • gB ch W b a p.2))
      (s, y) := ((contDiff_detP (n := 1)).contDiffAt.comp (s, y) hM).neg
  exact hdet.smul contDiffAt_const

omit [MeasurableSpace E] [BorelSpace E] in
/-- The hypotheses of the abstract sublevel bound for `G(s, y) = G_{(Id+sW)∘φ}(y)` on `K ⊆ U`:
joint `C¹` regularity and the rank bound at the zeros of `G(0,·) = G_φ` (`chart_rank_cofG`). -/
lemma chart_sublevel_hyps {T : Set (V × ℝ)} {ch : C2Chart E T} {N : V × ℝ → V × ℝ}
    (hN : ChartNormal ch N) (b : Module.Basis (Fin (finrank ℝ V)) ℝ E) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 2 W) {K : Set E} (hKU : K ⊆ ch.U) :
    (∀ y ∈ K, ContDiffAt ℝ 1 (fun p : ℝ × E => gdens ch W b p.1 p.2) (0, y)) ∧
    (∀ y ∈ K, gdens ch W b 0 y = 0 → finrank ℂ V ≤ finrank ℝ (LinearMap.range
      (fderivSnd (fun p : ℝ × E => gdens ch W b p.1 p.2) (0, y) : E →ₗ[ℝ] V))) := by
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  set G : ℝ × E → V := fun p => gdens ch W b p.1 p.2
  have hGc : ∀ y ∈ K, ContDiffAt ℝ 1 G (0, y) := fun y hy => contDiffAt_gdens ch hW b 0 (hKU hy)
  -- at `s = 0`, `G(0,·) = G_φ` near every point of `U`
  have hG0 : ∀ y ∈ ch.U, (fun y' => G (0, y')) =ᶠ[𝓝 y] cofG b ch.φ := by
    intro y hy
    filter_upwards [ch.isOpen.mem_nhds hy] with y' hy'
    show gdens ch W b 0 y' = cofG b ch.φ y'
    rw [← cofG_affFam b hWd hy' 0, affFam_zero, Function.id_comp]
  refine ⟨hGc, ?_⟩
  intro y hy h0
  have hyU := hKU hy
  have hd : fderivSnd G (0, y) = fderiv ℝ (cofG b ch.φ) y := by
    have h0' : HasFDerivAt G (fderiv ℝ G (0, y)) ((0 : ℝ), y) :=
      ((hGc y hy).differentiableAt (by norm_num)).hasFDerivAt
    have h1 : HasFDerivAt (fun y' => G (0, y')) (fderivSnd G (0, y)) y := by
      have := h0'.comp y ((hasFDerivAt_const (0 : ℝ) y).prodMk (hasFDerivAt_id y))
      convert this using 1
      · ext v; simp [fderivSnd]
      · ext v; simp [fderivSnd]
    exact (h1.congr_of_eventuallyEq (hG0 y hyU).symm).fderiv.symm
  rw [hd]
  have hc : (N (ch.φ y)).1 = 0 := by
    have h0'' : cofG b ch.φ y = 0 := by rw [← (hG0 y hyU).self_of_nhds]; exact h0
    rw [cofG_chart hN b hyU, neg_smul, neg_eq_zero] at h0''
    exact (smul_eq_zero.mp h0'').resolve_left (chartDet_ne_zero hN b hyU)
  exact chart_rank_cofG hN b hyU hc

/-- **CKL-JS Lemma 2.5 for the perimeter densities** (with CKL-JS Corollary 2.2 at `s = 0`, in an
arbitrary chart): for a `C²` chart with `C¹` unit normal, a `C²` field `W`, `K ⊆ U` compact and
`0 ≤ γ < n`, there are `δ, r₀ > 0`, `C < ∞` with
`∫_{K ∩ {|G_s| < r}} |G_s|^{−γ} dy ≤ C r^{n−γ}` for `|s| < δ`, `0 < r < r₀`, where
`G_s = G_{(Id+sW)∘φ}` (`gdens`). -/
theorem chart_uniform_sublevel {T : Set (V × ℝ)} {ch : C2Chart E T} {N : V × ℝ → V × ℝ}
    (hN : ChartNormal ch N) (b : Module.Basis (Fin (finrank ℝ V)) ℝ E) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 2 W) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U)
    (μ : Measure E) [μ.IsAddHaarMeasure] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < finrank ℂ V) :
    ∃ δ > 0, ∃ r₀ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : ℝ, |s| < δ → ∀ r : ℝ, 0 < r → r < r₀ →
      ∫⁻ y in K ∩ {y | ‖gdens ch W b s y‖ < r}, ENNReal.ofReal ‖gdens ch W b s y‖ ^ (-γ) ∂μ ≤
        C * ENNReal.ofReal (r ^ ((finrank ℂ V : ℝ) - γ)) := by
  obtain ⟨hGc, hrank⟩ := chart_sublevel_hyps hN b hW hKU
  obtain ⟨δ, hδ, r₀, hr₀, C, hC, hb⟩ := uniform_sublevel_rpow μ hK hGc hrank hγ0 hγ
  exact ⟨δ, hδ, r₀, hr₀, C, hC, fun s hs r hr hrr => hb s (by rwa [Real.norm_eq_abs]) r hr hrr⟩

/-- The `γ = 0` form of `chart_uniform_sublevel` (measure of the sublevel sets). -/
theorem chart_uniform_sublevel_measure {T : Set (V × ℝ)} {ch : C2Chart E T} {N : V × ℝ → V × ℝ}
    (hN : ChartNormal ch N) (b : Module.Basis (Fin (finrank ℝ V)) ℝ E) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 2 W) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ δ > 0, ∃ r₀ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : ℝ, |s| < δ → ∀ r : ℝ, 0 < r → r < r₀ →
      μ (K ∩ {y | ‖gdens ch W b s y‖ < r}) ≤ C * ENNReal.ofReal (r ^ finrank ℂ V) := by
  obtain ⟨hGc, hrank⟩ := chart_sublevel_hyps hN b hW hKU
  obtain ⟨δ, hδ, r₀, hr₀, C, hC, hb⟩ := uniform_sublevel μ hK hGc hrank
  exact ⟨δ, hδ, r₀, hr₀, C, hC, fun s hs r hr hrr => hb s (by rwa [Real.norm_eq_abs]) r hr hrr⟩

/-- For small `|s|`, the characteristic set of the deformed chart `(Id+sW)∘φ` meets `K` in a null set. -/
theorem chart_uniform_null (hV : 0 < finrank ℂ V) {T : Set (V × ℝ)} {ch : C2Chart E T}
    {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N) (b : Module.Basis (Fin (finrank ℝ V)) ℝ E)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 2 W) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ δ > 0, ∀ s : ℝ, |s| < δ → μ (K ∩ {y | gdens ch W b s y = 0}) = 0 := by
  obtain ⟨hGc, hrank⟩ := chart_sublevel_hyps hN b hW hKU
  obtain ⟨δ, hδ, hb⟩ := uniform_sublevel_null μ hK hGc hV hrank
  exact ⟨δ, hδ, fun s hs => hb s (by rwa [Real.norm_eq_abs])⟩

end ChartSublevel

end PansuC2
