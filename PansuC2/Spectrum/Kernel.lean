/-
T7 of `PLAN.md`: **the kernel of the Jacobi operator of the unit Pansu sphere** (CKL-JS
Theorem 1.3, last sentence): the Jacobi fields (`JacobiSpectrum.IsJacobiField`) are exactly the
normal speeds `c tan u + ⟨v, ζ⟩` of the infinitesimal Heisenberg translations.

Proof, with the eigenbasis `b_i = prodBasis` of `X` and `w_i = µ_i + 2n ≥ 1`:

* `⇒`: the `X`-limit `x` of the test functions `ψ_k` satisfies `⟪x, A χ⟫ = 0` for every test
  function `χ` (`jacobiPair_eq_inner`); the energy bound gives `Σ w_i ⟪b_i, j ψ_k⟫² ≤ M`
  (`wsq_le_energy`), and the approximants `χ_m → b_i` converge in the weighted sense
  (`exists_wdist_comb`); hence `µ_i ⟪b_i, x⟫ = 0` (`mu_mul_inner_eq_zero`), so `x` lies in the span
  of the `b_i` with `µ_i = 0` (`exists_kerIdx_of_prodEig_eq_zero`), which are `c₁ tan u · κ` and
  `c₀ Re⟨u_ℓ, ζ⟩` (`KernelBasis`);
* `⇐`: `c tan u + Re⟨v, ζ⟩ = Σ a_r b_{kerIdx r}` a.e. (`exists_angY_q11_comb`), and the
  combinations `Σ a_r φ_m^{kerIdx r}` of the approximants are Cauchy in the energy norm
  (`energy_le_wsq`, `exists_wdist_comb`, `tendsto_H_comb`), converge in `X`, and
  `Q(ψ_m, χ) = ⟪j ψ_m, A χ⟫ → Σ a_r µ_r ⟪b_r, j χ⟫ = 0`.
-/
module

public import PansuC2.Spectrum.Jacobi
public import PansuC2.Spectrum.JacobiEigen
public import PansuC2.Spectrum.KernelAbstract
public import PansuC2.Spectrum.KernelBasis
public import PansuC2.Spectrum.KernelEnergy
public import PansuC2.Spectrum.KernelSurface
public import PansuC2.Spectrum.MainSanity

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace PansuC2.Spectrum

variable {n : ℕ}

/-! ### `X`-distances as lower integrals -/

lemma measurable_density (n : ℕ) :
    Measurable fun p : ℝ × JacobiSpectrum.Sph n => ENNReal.ofReal (cos p.1 ^ (2 * n)) :=
  ((measurable_cos.comp measurable_fst).pow_const _).ennreal_ofReal

lemma lintegral_μ_eq (G : ℝ × JacobiSpectrum.Sph n → ℝ) :
    ∫⁻ p, ENNReal.ofReal (cos p.1 ^ (2 * n) * G p ^ 2) ∂JacobiSpectrum.μ n =
      ∫⁻ p, ENNReal.ofReal (G p ^ 2) ∂Xmeas n := by
  rw [Xmeas_eq, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_density n)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun p => ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul (cos_pow_two_mul_nonneg n p.1)]

lemma lintegral_eq_norm_sq (y : X n) (G : ℝ × JacobiSpectrum.Sph n → ℝ) (hG : y =ᵐ[Xmeas n] G) :
    ∫⁻ p, ENNReal.ofReal (cos p.1 ^ (2 * n) * G p ^ 2) ∂JacobiSpectrum.μ n =
      ENNReal.ofReal (‖y‖ ^ 2) := by
  rw [lintegral_μ_eq]
  have hint : Integrable (fun p => (y : ℝ × JacobiSpectrum.Sph n → ℝ) p ^ 2) (Xmeas n) :=
    (Lp.memLp y).integrable_sq
  have hn : ‖y‖ ^ 2 = ∫ p, (y : ℝ × JacobiSpectrum.Sph n → ℝ) p ^ 2 ∂Xmeas n := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [real_inner_self_eq_norm_sq, sq]
  rw [hn, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hG] with p hp
  rw [hp]

lemma ac_Xmeas (n : ℕ) : Xmeas n ≪ JacobiSpectrum.μ n := by
  rw [Xmeas_eq]; exact withDensity_absolutelyContinuous _ _

lemma ae_μ_of_ae_Xmeas {P : ℝ × JacobiSpectrum.Sph n → Prop} (h : ∀ᵐ p ∂Xmeas n, P p) :
    ∀ᵐ p ∂JacobiSpectrum.μ n, P p := by
  rw [Xmeas_eq, ae_withDensity_iff (measurable_density n)] at h
  filter_upwards [h, ae_μ_mem n] with p h1 h2
  refine h1 ?_
  have hc := cos_pos_of_mem_Ioo h2
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  positivity

lemma memLp_of_lintegral {G : ℝ × JacobiSpectrum.Sph n → ℝ} (hG : AEMeasurable G (JacobiSpectrum.μ n))
    (ψ : Tst n) (hfin : ∫⁻ p, ENNReal.ofReal (cos p.1 ^ (2 * n) *
      ((ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) - G p) ^ 2) ∂JacobiSpectrum.μ n < ⊤) :
    MemLp G 2 (Xmeas n) := by
  have hψ := memLp_X_of_continuous ψ.2.1.continuous
  set H : ℝ × JacobiSpectrum.Sph n → ℝ := fun p => (ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) - G p
  have hHm : AEStronglyMeasurable H (Xmeas n) :=
    (hψ.aestronglyMeasurable.aemeasurable.sub (hG.mono_ac (ac_Xmeas n))).aestronglyMeasurable
  have hH : MemLp H 2 (Xmeas n) := by
    rw [memLp_two_iff_integrable_sq hHm]
    refine ⟨(hHm.aemeasurable.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _), ← lintegral_μ_eq]
    exact hfin
  have : G = fun p => (ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) - H p := by
    funext p; simp [H]
  rw [this]
  exact hψ.sub hH

/-- `Σ_{r ∈ s} c_r f_r =ᵐ Σ_{r ∈ s} c_r g_r` in `X`. -/
lemma ae_sum_smul {κ : Type*} (s : Finset κ) (c : κ → ℝ) (f : κ → X n)
    (g : κ → ℝ × JacobiSpectrum.Sph n → ℝ) (h : ∀ r, f r =ᵐ[Xmeas n] g r) :
    (∑ r ∈ s, c r • f r : X n) =ᵐ[Xmeas n] fun p => ∑ r ∈ s, c r * g r p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (Xmeas n)] with p hp
    rw [Finset.sum_empty, hp]; simp
  | insert r s hr ih =>
    rw [Finset.sum_insert hr]
    filter_upwards [Lp.coeFn_add (c r • f r) (∑ r ∈ s, c r • f r), Lp.coeFn_smul (c r) (f r), h r,
      ih] with p h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hr, smul_eq_mul]

/-! ### The kernel combination -/

/-- The representative of `Σ_r a_r b_{kerIdx r}`. -/
lemma kerComb_eq (hn : 2 ≤ n) {κ0 : ℝ} (hκ : ∀ x, angY (q000 n) x = κ0)
    (u : Fin (2 * n) → JacobiSpectrum.V n) (hu : ∀ ℓ x, angY (q11 ℓ) x = (inner ℂ (u ℓ) x).re)
    (a : Option (Fin (2 * n)) → ℝ) (p : ℝ × JacobiSpectrum.Sph n) :
    ∑ r, a r * (radFun n (ϱq (kerIdx r).1) (kerIdx r).2 p.1 * angY (kerIdx r).1 p.2) =
      a none * gegConst ((n : ℝ) - 1) 1 * κ0 * tan p.1 +
        ∑ ℓ, a (some ℓ) * gegConst (n : ℝ) 0 * (inner ℂ (u ℓ) (p.2 : JacobiSpectrum.V n)).re := by
  rw [Fintype.sum_option]
  simp only [kerIdx, radFun_tan hn, radFun_const hn, hκ, hu]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun ℓ _ => by ring

lemma inner_kerComb (hn : 2 ≤ n) (a : Option (Fin (2 * n)) → ℝ) (χ : Tst n) :
    ⟪∑ r, a r • prodBasis hn (kerIdx r), AT n χ⟫_ℝ = 0 := by
  rw [sum_inner]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [real_inner_smul_left, inner_prodBasis_AT hn, prodEig_kerIdx hn, zero_mul, mul_zero]

lemma hw_prodEig (hn : 2 ≤ n) (i : AngIndex n × ℕ) : 1 ≤ prodEig i + 2 * n := by
  have := one_sub_two_mul_le_eig hn i.1.2.1 i.2
  simp only [prodEig]
  linarith

lemma wsq_sub_le {u v : Tst n} (hn : 2 ≤ n) (x₀ : X n) (ru rv : ℝ)
    (hu : HasSum (fun i => (prodEig i + 2 * n) *
      (⟪prodBasis hn i, jT n u⟫_ℝ - ⟪prodBasis hn i, x₀⟫_ℝ) ^ 2) ru)
    (hv : HasSum (fun i => (prodEig i + 2 * n) *
      (⟪prodBasis hn i, jT n v⟫_ℝ - ⟪prodBasis hn i, x₀⟫_ℝ) ^ 2) rv) :
    ⟪jT n (u - v), AT n (u - v)⟫_ℝ + 2 * n * ‖jT n (u - v)‖ ^ 2 ≤ 2 * ru + 2 * rv := by
  refine hasSum_le (fun i => ?_) (hasSum_wsq (jT n) (AT n) (prodBasis hn) prodEig
    (inner_prodBasis_AT hn) (2 * n) (u - v)) ((hu.mul_left 2).add (hv.mul_left 2))
  have hw := hw_prodEig hn i
  rw [map_sub, inner_sub_right]
  set A := ⟪prodBasis hn i, jT n u⟫_ℝ - ⟪prodBasis hn i, x₀⟫_ℝ
  set B := ⟪prodBasis hn i, jT n v⟫_ℝ - ⟪prodBasis hn i, x₀⟫_ℝ
  have e : ⟪prodBasis hn i, jT n u⟫_ℝ - ⟪prodBasis hn i, jT n v⟫_ℝ = A - B := by simp only [A, B]; ring
  rw [e]
  have : (A - B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A + B)]
  nlinarith

/-! ### The theorem -/

/-- **The kernel of the Jacobi operator** (CKL-JS Theorem 1.3): for `n ≥ 2`, `φ` is a Jacobi field
iff `φ = c tan u + ⟨v, ζ⟩` a.e. on `I × S^{2n−1}` for some `c ∈ ℝ`, `v ∈ ℂⁿ`. -/
theorem isJacobiField_iff (hn : 2 ≤ n) (φ : ℝ × JacobiSpectrum.V n → ℝ) :
    JacobiSpectrum.IsJacobiField n φ ↔ ∃ (c : ℝ) (v : JacobiSpectrum.V n),
      ∀ᵐ p ∂JacobiSpectrum.μ n, φ (p.1, p.2) = JacobiSpectrum.transSpeed n c v (p.1, p.2) := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : (1 : ℝ) ≤ 2 * n := by linarith
  set b := prodBasis hn
  obtain ⟨κ0, hκ⟩ := angY_q000 (n := n)
  have hκ0 := angY_q000_ne hn hκ
  choose u hu using fun ℓ : Fin (2 * n) => angY_q11 (n := n) ℓ
  have hg1 : 0 < gegConst ((n : ℝ) - 1) 1 := gegConst_pos (by linarith) 1
  have hg0 : 0 < gegConst (n : ℝ) 0 := gegConst_pos (by linarith) 0
  set φ' : ℝ × JacobiSpectrum.Sph n → ℝ := fun p => φ (p.1, p.2)
  constructor
  · ------------------------------------------------------------------ `⇒`
    rintro ⟨hmeas, ψ, hT, hCauchy, hconv, hpair⟩
    set Ψ : ℕ → Tst n := fun k => ⟨ψ k, hT k⟩
    -- `φ ∈ X`
    obtain ⟨K0, hK0⟩ := (hconv.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
    have hmem : MemLp φ' 2 (Xmeas n) := memLp_of_lintegral hmeas (Ψ K0) (hK0.trans ENNReal.one_lt_top)
    set x : X n := hmem.toLp φ'
    have hrep : ∀ k, (jT n (Ψ k) - x : X n) =ᵐ[Xmeas n]
        fun p => (ψ k) (p.1, p.2) - φ' p := by
      intro k
      filter_upwards [Lp.coeFn_sub (jT n (Ψ k)) x, coeFn_jX _ (Ψ k).2.1.continuous,
        hmem.coeFn_toLp] with p h1 h2 h3
      rw [h1, Pi.sub_apply, jT_apply, h2, h3]
    have hjx : Tendsto (fun k => jT n (Ψ k)) atTop (𝓝 x) := by
      have h1 : Tendsto (fun k => ENNReal.ofReal (‖jT n (Ψ k) - x‖ ^ 2)) atTop (𝓝 0) := by
        refine hconv.congr fun k => ?_
        exact lintegral_eq_norm_sq _ _ (hrep k)
      have h2 : Tendsto (fun k => ‖jT n (Ψ k) - x‖ ^ 2) atTop (𝓝 0) := by
        have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
        simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
      have h3 : Tendsto (fun k => ‖jT n (Ψ k) - x‖) atTop (𝓝 0) := by
        have := h2.sqrt
        simpa [Real.sqrt_sq (norm_nonneg _)] using this
      exact tendsto_iff_norm_sub_tendsto_zero.2 h3
    -- `⟪x, A χ⟫ = 0`
    have hAx : ∀ χ : Tst n, ⟪x, AT n χ⟫_ℝ = 0 := by
      intro χ
      have h1 := hpair χ χ.2
      have h2 : Tendsto (fun k => JacobiSpectrum.jacobiPair n (ψ k) χ) atTop (𝓝 ⟪x, AT n χ⟫_ℝ) := by
        refine (hjx.inner tendsto_const_nhds).congr fun k => ?_
        exact (jacobiPair_eq_inner hn1 (Ψ k) χ).symm
      exact tendsto_nhds_unique h2 h1
    -- the weighted bound
    obtain ⟨N, hN⟩ := hCauchy 1 one_pos
    set W : Tst n → ℝ := fun φ => ⟪jT n φ, AT n φ⟫_ℝ + 2 * n * ‖jT n φ‖ ^ 2
    have hM : ∀ᶠ k in atTop, W (Ψ k) ≤ 2 * (2 * n + 1) + 2 * W (Ψ N) := by
      filter_upwards [eventually_ge_atTop N] with k hk
      have hE : W (Ψ k - Ψ N) ≤ 2 * n + 1 := by
        have := wsq_le_energy hn1 (Ψ k - Ψ N)
        have hlt := hN k hk N le_rfl
        have : JacobiSpectrum.energyNormSq n ((Ψ k - Ψ N : Tst n) : ℝ × JacobiSpectrum.V n → ℝ) =
            JacobiSpectrum.energyNormSq n (ψ k - ψ N) := rfl
        nlinarith
      have hsplit : W (Ψ k) ≤ 2 * W (Ψ k - Ψ N) + 2 * W (Ψ N) := by
        refine hasSum_le (fun i => ?_) (hasSum_wsq (jT n) (AT n) b prodEig (inner_prodBasis_AT hn)
          (2 * n) (Ψ k)) (((hasSum_wsq (jT n) (AT n) b prodEig (inner_prodBasis_AT hn) (2 * n)
            (Ψ k - Ψ N)).mul_left 2).add ((hasSum_wsq (jT n) (AT n) b prodEig
              (inner_prodBasis_AT hn) (2 * n) (Ψ N)).mul_left 2))
        have hw := hw_prodEig hn i
        rw [map_sub, inner_sub_right]
        set A := ⟪b i, jT n (Ψ k)⟫_ℝ
        set B := ⟪b i, jT n (Ψ N)⟫_ℝ
        have : A ^ 2 ≤ 2 * (A - B) ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - 2 * B)]
        nlinarith
      linarith
    -- the coefficients outside the kernel vanish
    have hcoef : ∀ i, prodEig i ≠ 0 → ⟪b i, x⟫_ℝ = 0 := by
      intro i hi
      obtain ⟨r, hr, hr0⟩ := exists_wdist_comb hn (κ := Unit) (e := fun _ => i)
        (fun _ _ _ => rfl) (fun _ => 1)
      simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hr
      have h := mu_mul_inner_eq_zero (jT n) (AT n) b prodEig (inner_prodBasis_AT hn) hc1
        (hw_prodEig hn) x Ψ hjx _ hM i (combM (fun _ : Unit => i) fun _ => 1) r hr hr0
        (fun m => hAx _)
      exact (mul_eq_zero.1 h).resolve_left hi
    -- `x` is a kernel combination
    set F := (Finset.univ : Finset (Option (Fin (2 * n)))).image kerIdx
    have hxsum : x = ∑ r, ⟪b (kerIdx r), x⟫_ℝ • b (kerIdx r) := by
      have h1 := b.hasSum_repr x
      have h2 : HasSum (fun i => b.repr x i • b i) (∑ i ∈ F, b.repr x i • b i) := by
        refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
        rw [HilbertBasis.repr_apply_apply, hcoef i fun h0 => ?_, zero_smul]
        obtain ⟨r, rfl⟩ := exists_kerIdx_of_prodEig_eq_zero hn h0
        exact hi (Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩)
      have e : ∑ i ∈ F, b.repr x i • b i = ∑ r, ⟪b (kerIdx r), x⟫_ℝ • b (kerIdx r) := by
        rw [Finset.sum_image fun r _ s _ h => kerIdx_injective h]
        simp only [HilbertBasis.repr_apply_apply]
      exact (h1.unique h2).trans e
    set a : Option (Fin (2 * n)) → ℝ := fun r => ⟪b (kerIdx r), x⟫_ℝ
    refine ⟨a none * gegConst ((n : ℝ) - 1) 1 * κ0,
      ∑ ℓ, (a (some ℓ) * gegConst (n : ℝ) 0) • u ℓ, ?_⟩
    have hxrep : x =ᵐ[Xmeas n] fun p => ∑ r ∈ Finset.univ, a r *
        (radFun n (ϱq (kerIdx r).1) (kerIdx r).2 p.1 * angY (kerIdx r).1 p.2) := by
      rw [hxsum]
      exact ae_sum_smul _ a _ _ fun r => coeFn_prodBasis hn (kerIdx r)
    have hX : ∀ᵐ p ∂Xmeas n, φ' p = ∑ r ∈ Finset.univ, a r *
        (radFun n (ϱq (kerIdx r).1) (kerIdx r).2 p.1 * angY (kerIdx r).1 p.2) := by
      filter_upwards [hmem.coeFn_toLp, hxrep] with p h1 h2
      rw [← h1, h2]
    filter_upwards [ae_μ_of_ae_Xmeas hX] with p hp
    simp only [φ'] at hp
    rw [hp, kerComb_eq hn hκ u hu a p, JacobiSpectrum.transSpeed, sum_inner, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
    simp
  · ------------------------------------------------------------------ `⇐`
    rintro ⟨c, v, hφ⟩
    obtain ⟨α, hα⟩ := exists_angY_q11_comb hn v
    set a : Option (Fin (2 * n)) → ℝ := fun r => match r with
      | none => c / (gegConst ((n : ℝ) - 1) 1 * κ0)
      | some ℓ => α ℓ / gegConst (n : ℝ) 0
    set ψc : ℕ → Tst n := combM kerIdx a
    set x₀ : X n := ∑ r, a r • b (kerIdx r)
    -- `x₀` represents `φ`
    have hT : ∀ p : ℝ × JacobiSpectrum.Sph n, ∑ r, a r *
        (radFun n (ϱq (kerIdx r).1) (kerIdx r).2 p.1 * angY (kerIdx r).1 p.2) =
          JacobiSpectrum.transSpeed n c v (p.1, p.2) := by
      intro p
      rw [kerComb_eq hn hκ u hu a p, JacobiSpectrum.transSpeed, ← hα p.2]
      simp only [a, ← hu]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun ℓ _ => ?_
        field_simp
    have hx₀ : x₀ =ᵐ[Xmeas n] φ' := by
      filter_upwards [ae_sum_smul Finset.univ a _ _ fun r => coeFn_prodBasis hn (kerIdx r),
        (ac_Xmeas n).ae_le hφ] with p h1 h2
      rw [h1, hT p, ← h2]
    have hmeasT : Measurable fun p : ℝ × JacobiSpectrum.Sph n =>
        JacobiSpectrum.transSpeed n c v (p.1, p.2) := by
      have htan : Measurable fun p : ℝ × JacobiSpectrum.Sph n => tan p.1 := by
        have : (fun p : ℝ × JacobiSpectrum.Sph n => tan p.1) =
            fun p => sin p.1 / cos p.1 := by funext p; rw [tan_eq_sin_div_cos]
        rw [this]
        exact (measurable_sin.comp measurable_fst).div (measurable_cos.comp measurable_fst)
      exact (measurable_const.mul htan).add (Complex.measurable_re.comp
        ((continuous_const.inner (continuous_subtype_val.comp continuous_snd)).measurable))
    refine ⟨hmeasT.aemeasurable.congr (hφ.mono fun p hp => hp.symm), fun m => ψc m,
      fun m => (ψc m).2, ?_, ?_, ?_⟩
    · -- Cauchy in the energy norm
      intro ε hε
      obtain ⟨r, hr, hr0⟩ := exists_wdist_comb hn kerIdx_injective a
      obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 hr0) (ε / 8) (by positivity)
      obtain ⟨N2, hN2⟩ := tendsto_H_comb hn kerIdx a (ε / (4 * n)) (by positivity)
      refine ⟨max N1 N2, fun m hm l hl => ?_⟩
      have h1 := energy_le_wsq hn1 (ψc m - ψc l)
      have h2 := wsq_sub_le hn x₀ (r m) (r l) (hr m) (hr l)
      have h3 := hN2 m (le_of_max_le_right hm) l (le_of_max_le_right hl)
      have a1 := hN1 m (le_of_max_le_left hm)
      have a2 := hN1 l (le_of_max_le_left hl)
      rw [Real.dist_eq, sub_zero] at a1 a2
      have e : JacobiSpectrum.energyNormSq n ((ψc m - ψc l : Tst n) : ℝ × JacobiSpectrum.V n → ℝ) =
          JacobiSpectrum.energyNormSq n ((ψc m : ℝ × JacobiSpectrum.V n → ℝ) - ψc l) := rfl
      rw [← e]
      have b1 := le_abs_self (r m)
      have b2 := le_abs_self (r l)
      have hH0 := Hsq_nonneg (n := n) ((ψc m - ψc l : Tst n) : ℝ × JacobiSpectrum.V n → ℝ)
      have h4 : (2 * n - 1) * Hsq n ((ψc m - ψc l : Tst n) : ℝ × JacobiSpectrum.V n → ℝ) <
          ε / 2 := by
        have hpos : (0 : ℝ) < 2 * n := by positivity
        calc (2 * n - 1) * Hsq n ((ψc m - ψc l : Tst n) : ℝ × JacobiSpectrum.V n → ℝ)
            ≤ (2 * n) * Hsq n ((ψc m - ψc l : Tst n) : ℝ × JacobiSpectrum.V n → ℝ) := by
              gcongr; linarith
          _ < (2 * n) * (ε / (4 * n)) := by gcongr
          _ = ε / 2 := by field_simp; ring
      linarith
    · -- convergence in `X`
      have hj := tendsto_jT_comb hn kerIdx a
      have h1 : Tendsto (fun m => ENNReal.ofReal (‖jT n (ψc m) - x₀‖ ^ 2)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal ((tendsto_iff_norm_sub_tendsto_zero.1 hj).pow 2)
        rwa [show ((0 : ℝ) ^ 2) = 0 by norm_num, ENNReal.ofReal_zero] at this
      refine h1.congr fun m => ?_
      refine (lintegral_eq_norm_sq _ _ ?_).symm
      filter_upwards [Lp.coeFn_sub (jT n (ψc m)) x₀, coeFn_jX _ (ψc m).2.1.continuous, hx₀]
        with p h1 h2 h3
      rw [h1, Pi.sub_apply, jT_apply, h2, h3]
    · -- the weak equation
      intro χ hχ
      have h := (tendsto_jT_comb hn kerIdx a).inner (𝕜 := ℝ) (tendsto_const_nhds (x := AT n ⟨χ, hχ⟩))
      rw [inner_kerComb hn a] at h
      refine h.congr fun m => ?_
      exact (jacobiPair_eq_inner hn1 (ψc m) ⟨χ, hχ⟩).symm

end PansuC2.Spectrum
