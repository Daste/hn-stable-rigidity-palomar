/-
T6 step S1 of `PLAN.md`, part 1: **the Gegenbauer polynomials and their Hilbert basis** (CKL-JS §6
and Appendix B).

For `ϱ > −1/2` let `D v = (1 − x²) v'' − (2ϱ+1) x v'` (`gegOp`, a linear map on `ℝ[X]`).
In coefficients, `(D p)_m = (m+2)(m+1) p_{m+2} − m(m+2ϱ) p_m` (`coeff_gegOp`), so `D` preserves
degrees and is triangular with strictly increasing diagonal `−λ_m`, `λ_m = m(m+2ϱ)` (`gegEig`).
Hence (`exists_gegPoly`, a kernel/rank argument on `ℝ[X]_{<k+1} → ℝ[X]_{<k}`) there is a monic
`P_k` of degree `k` with `D P_k = −λ_k P_k`; `gegPoly ϱ k` is such a choice (`gegPoly_spec`).

For `ϱ ≥ 1/2`, with `w(x) = (1 − x²)^(ϱ−1/2)` (`gegWeight`) and the finite measure
`ν = w(x) dx` on `(−1, 1)` (`gegMeasure`):
* `integral_gegOp_symm`: `D` is symmetric for `w`, since
  `w (D p · q − p · D q) = ((1 − x²)^(ϱ+1/2) (p' q − p q'))'` and `(1 − x²)^(ϱ+1/2)` vanishes at `±1`;
* `integral_gegPoly_mul_gegPoly`: the `P_k` are pairwise orthogonal (`λ_j ≠ λ_k`);
* `gegBasis`: the normalized polynomials `c_k P_k` (`gegConst`) form a Hilbert basis of `L²(ν)`
  (completeness: bounded continuous functions are dense in `L²(ν)` and Weierstrass on `[−1, 1]`).

Sanity checks: `gegPoly_zero`, `gegPoly_one`, `gegPoly_two` (`P_2 = X² − 1/(2ϱ+2)`).
-/
module

public import Mathlib

@[expose] public section

open Polynomial

noncomputable section

namespace PansuC2.Spectrum

/-- The Gegenbauer operator `D v = (1 − x²) v'' − (2ϱ+1) x v'` on polynomials. -/
def gegOp (ϱ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  LinearMap.mulLeft ℝ (1 - X ^ 2) ∘ₗ derivative ∘ₗ derivative -
    LinearMap.mulLeft ℝ (C (2 * ϱ + 1) * X) ∘ₗ derivative

theorem gegOp_apply (ϱ : ℝ) (p : ℝ[X]) :
    gegOp ϱ p = (1 - X ^ 2) * derivative (derivative p) - C (2 * ϱ + 1) * X * derivative p := rfl

/-- Coefficients of `D p`: `(D p)_m = (m+2)(m+1) p_{m+2} − m(m+2ϱ) p_m`. -/
theorem coeff_gegOp (ϱ : ℝ) (p : ℝ[X]) (m : ℕ) :
    (gegOp ϱ p).coeff m =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * p.coeff (m + 2) - (m : ℝ) * ((m : ℝ) + 2 * ϱ) * p.coeff m := by
  rw [gegOp_apply, coeff_sub, mul_assoc (C _), coeff_C_mul, sub_mul, one_mul, coeff_sub]
  rcases m with _ | _ | m
  · simp [coeff_derivative]
    ring
  · simp [coeff_derivative, coeff_X_pow_mul', coeff_X_mul]
    ring
  · simp [coeff_derivative, coeff_X_pow_mul', coeff_X_mul]
    ring

/-- `λ_k = k(k + 2ϱ)`: `D P_k = −λ_k P_k`. -/
def gegEig (ϱ : ℝ) (k : ℕ) : ℝ := k * (k + 2 * ϱ)

/-- `λ_m = m(m+2ϱ)` is strictly increasing in `m` for `ϱ > −1/2`. -/
theorem gegEig_lt {ϱ : ℝ} (hϱ : -1 / 2 < ϱ) {d k : ℕ} (h : d < k) : gegEig ϱ d < gegEig ϱ k := by
  have h' : (d : ℝ) + 1 ≤ k := by exact_mod_cast h
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold gegEig
  nlinarith

/-- `D + λ_k` maps polynomials of degree `≤ k` to polynomials of degree `< k`. -/
theorem gegOp_mem_degreeLT {ϱ : ℝ} {k : ℕ} {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (k + 1)) :
    gegOp ϱ p + gegEig ϱ k • p ∈ degreeLT ℝ k := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp ⊢
  intro m hm
  rw [coeff_add, coeff_smul, coeff_gegOp, hp (m + 2) (by omega), smul_eq_mul]
  rcases hm.lt_or_eq with hm | rfl
  · rw [hp m hm]; ring
  · unfold gegEig; ring

instance (n : ℕ) : FiniteDimensional ℝ (degreeLT ℝ n) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv ℝ n).symm

theorem finrank_degreeLT (n : ℕ) : Module.finrank ℝ (degreeLT ℝ n) = n := by
  rw [(degreeLTEquiv ℝ n).finrank_eq, Module.finrank_fin_fun]

/-- Existence of the Gegenbauer polynomials: for `ϱ > −1/2` there is a monic polynomial `P` of
degree `k` with `D P = −k(k+2ϱ) P`. -/
theorem exists_gegPoly {ϱ : ℝ} (hϱ : -1 / 2 < ϱ) (k : ℕ) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree = k ∧ gegOp ϱ P = -gegEig ϱ k • P := by
  let E : degreeLT ℝ (k + 1) →ₗ[ℝ] degreeLT ℝ k :=
    LinearMap.codRestrict (degreeLT ℝ k)
      ((gegOp ϱ + gegEig ϱ k • LinearMap.id) ∘ₗ (degreeLT ℝ (k + 1)).subtype)
      (fun q => by
        have := gegOp_mem_degreeLT (ϱ := ϱ) q.2
        simpa using this)
  have hrank : Module.finrank ℝ (degreeLT ℝ k) < Module.finrank ℝ (degreeLT ℝ (k + 1)) := by
    rw [finrank_degreeLT, finrank_degreeLT]; omega
  obtain ⟨Q, hQ, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := E) hrank)
  have hEQ : gegOp ϱ (Q : ℝ[X]) + gegEig ϱ k • (Q : ℝ[X]) = 0 := by
    have := congrArg Subtype.val (LinearMap.mem_ker.mp hQ)
    simpa [E] using this
  have hQ0' : (Q : ℝ[X]) ≠ 0 := fun h => hQ0 (Subtype.ext h)
  set q : ℝ[X] := (Q : ℝ[X]) with hq
  have hdeg : q.natDegree ≤ k := by
    have := Q.2
    rw [mem_degreeLT] at this
    have h2 := (degree_eq_natDegree hQ0').symm ▸ this
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h2)
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ0'
  have hdk : q.natDegree = k := by
    by_contra hne
    have hlt : q.natDegree < k := lt_of_le_of_ne hdeg hne
    have hc := congrArg (fun r => r.coeff q.natDegree) hEQ
    simp only [coeff_add, coeff_smul, coeff_gegOp, coeff_zero, smul_eq_mul] at hc
    rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < q.natDegree + 2)] at hc
    have hl := gegEig_lt hϱ hlt
    have : (gegEig ϱ k - gegEig ϱ q.natDegree) * q.leadingCoeff = 0 := by
      rw [leadingCoeff]; unfold gegEig at *; linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact hlc h
  refine ⟨C q.leadingCoeff⁻¹ * q, monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc), ?_, ?_⟩
  · rw [natDegree_C_mul (inv_ne_zero hlc), hdk]
  · rw [← smul_eq_C_mul, map_smul, smul_comm, ← sub_eq_zero, ← smul_sub, neg_smul, sub_neg_eq_add, hEQ,
      smul_zero]

/-- The Gegenbauer polynomial `P_k` (for `ϱ > −1/2`: monic, of degree `k`, `D P_k = −λ_k P_k`;
`exists_gegPoly`); a junk value otherwise. -/
def gegPoly (ϱ : ℝ) (k : ℕ) : ℝ[X] :=
  Classical.epsilon fun P : ℝ[X] => P.Monic ∧ P.natDegree = k ∧ gegOp ϱ P = -gegEig ϱ k • P

theorem gegPoly_spec {ϱ : ℝ} (hϱ : -1 / 2 < ϱ) (k : ℕ) :
    (gegPoly ϱ k).Monic ∧ (gegPoly ϱ k).natDegree = k ∧
      gegOp ϱ (gegPoly ϱ k) = -gegEig ϱ k • gegPoly ϱ k :=
  Classical.epsilon_spec (exists_gegPoly hϱ k)

/-! ### The weight and the symmetry of `D` -/

open MeasureTheory Set
open scoped InnerProductSpace

/-- The Gegenbauer weight `w(x) = (1 − x²)^(ϱ − 1/2)`. -/
def gegWeight (ϱ x : ℝ) : ℝ := (1 - x ^ 2) ^ (ϱ - 1 / 2)

theorem one_sub_sq_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by
  obtain ⟨h1, h2⟩ := hx
  nlinarith

theorem gegWeight_pos (ϱ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < gegWeight ϱ x :=
  Real.rpow_pos_of_pos (one_sub_sq_pos hx) _

theorem gegWeight_le_one {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    gegWeight ϱ x ≤ 1 :=
  Real.rpow_le_one (one_sub_sq_pos hx).le (by nlinarith) (by linarith)

theorem continuous_gegWeight {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) : Continuous (gegWeight ϱ) :=
  (Real.continuous_rpow_const (by linarith)).comp (by fun_prop)

theorem measurable_gegWeight (ϱ : ℝ) : Measurable (gegWeight ϱ) := by
  unfold gegWeight; fun_prop

/-- **Symmetry of `D`** for the weight `w`: `∫_{−1}^{1} (D p) q w = ∫_{−1}^{1} p (D q) w`, since
`w (D p · q − p · D q) = ((1 − x²)^(ϱ+1/2) (p' q − p q'))'` and `(1 − x²)^(ϱ+1/2)` vanishes at `±1`. -/
theorem integral_gegOp_symm {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (p q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, gegWeight ϱ x * ((gegOp ϱ p).eval x * q.eval x) =
      ∫ x in (-1 : ℝ)..1, gegWeight ϱ x * (p.eval x * (gegOp ϱ q).eval x) := by
  have hw := continuous_gegWeight hϱ
  have hf : IntervalIntegrable (fun x => gegWeight ϱ x * ((gegOp ϱ p).eval x * q.eval x))
      volume (-1) 1 := (hw.mul (by fun_prop)).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun x => gegWeight ϱ x * (p.eval x * (gegOp ϱ q).eval x))
      volume (-1) 1 := (hw.mul (by fun_prop)).intervalIntegrable _ _
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub hf hg]
  let h : ℝ → ℝ := fun x => (1 - x ^ 2) ^ (ϱ + 1 / 2) *
    ((derivative p).eval x * q.eval x - p.eval x * (derivative q).eval x)
  have hcont : Continuous h :=
    ((Real.continuous_rpow_const (by linarith)).comp (by fun_prop)).mul (by fun_prop)
  have hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt h
      (gegWeight ϱ x * ((gegOp ϱ p).eval x * q.eval x) -
        gegWeight ϱ x * (p.eval x * (gegOp ϱ q).eval x)) x := by
    intro x hx
    have hpos := one_sub_sq_pos hx
    have h1 : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_sub 1)
    have h2 := h1.rpow_const (p := ϱ + 1 / 2) (Or.inl hpos.ne')
    have h3 := ((derivative p).hasDerivAt x).mul (q.hasDerivAt x)
    have h4 := (p.hasDerivAt x).mul ((derivative q).hasDerivAt x)
    have h5 := h2.mul (h3.sub h4)
    convert h5 using 1
    have e1 : (1 - x ^ 2) ^ (ϱ + 1 / 2 - 1) = gegWeight ϱ x := by
      unfold gegWeight; congr 1; ring
    have e2 : (1 - x ^ 2) ^ (ϱ + 1 / 2) = (1 - x ^ 2) * gegWeight ϱ x := by
      unfold gegWeight
      rw [show ϱ + 1 / 2 = (ϱ - 1 / 2) + 1 by ring, Real.rpow_add_one hpos.ne']
      ring
    rw [e1, e2]
    simp only [gegOp_apply, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, Pi.mul_apply,
      Pi.sub_apply]
    ring
  have hint : IntervalIntegrable (fun x => gegWeight ϱ x * ((gegOp ϱ p).eval x * q.eval x) -
      gegWeight ϱ x * (p.eval x * (gegOp ϱ q).eval x)) volume (-1) 1 :=
    ((hw.mul (by fun_prop)).sub (hw.mul (by fun_prop))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont.continuousOn hderiv
    hint]
  have h0 : ((0 : ℝ)) ^ (ϱ + 2⁻¹) = 0 := Real.zero_rpow (by linarith)
  simp [h, h0]

/-- Orthogonality of the Gegenbauer polynomials: `∫_{−1}^{1} w P_j P_k = 0` for `j ≠ k`. -/
theorem integral_gegPoly_mul_gegPoly {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) {j k : ℕ} (hjk : j ≠ k) :
    ∫ x in (-1 : ℝ)..1, gegWeight ϱ x * ((gegPoly ϱ j).eval x * (gegPoly ϱ k).eval x) = 0 := by
  have hϱ' : -1 / 2 < ϱ := by linarith
  have h := integral_gegOp_symm hϱ (gegPoly ϱ j) (gegPoly ϱ k)
  rw [(gegPoly_spec hϱ' j).2.2, (gegPoly_spec hϱ' k).2.2] at h
  simp only [eval_smul, smul_eq_mul] at h
  have e : ∀ c : ℝ, (∫ x in (-1 : ℝ)..1,
      gegWeight ϱ x * (-c * (gegPoly ϱ j).eval x * (gegPoly ϱ k).eval x)) =
      -c * ∫ x in (-1 : ℝ)..1, gegWeight ϱ x * ((gegPoly ϱ j).eval x * (gegPoly ϱ k).eval x) := by
    intro c
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  have e2 : (∫ x in (-1 : ℝ)..1,
      gegWeight ϱ x * ((gegPoly ϱ j).eval x * (-gegEig ϱ k * (gegPoly ϱ k).eval x))) =
      -gegEig ϱ k * ∫ x in (-1 : ℝ)..1,
        gegWeight ϱ x * ((gegPoly ϱ j).eval x * (gegPoly ϱ k).eval x) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  rw [e, e2] at h
  have hne : gegEig ϱ j ≠ gegEig ϱ k := by
    rcases lt_or_gt_of_ne hjk with hl | hl
    · exact (gegEig_lt hϱ' hl).ne
    · exact (gegEig_lt hϱ' hl).ne'
  have : (gegEig ϱ k - gegEig ϱ j) * ∫ x in (-1 : ℝ)..1,
      gegWeight ϱ x * ((gegPoly ϱ j).eval x * (gegPoly ϱ k).eval x) = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd (sub_eq_zero.mp h').symm hne
  · exact h'

/-- Positivity: `∫_{−1}^{1} w p² > 0` for a nonzero polynomial `p`. -/
theorem integral_gegWeight_sq_pos {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < ∫ x in (-1 : ℝ)..1, gegWeight ϱ x * (p.eval x * p.eval x) := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  have hcont : Continuous fun x => gegWeight ϱ x * (p.eval x * p.eval x) :=
    (continuous_gegWeight hϱ).mul (by fun_prop)
  have hint : IntegrableOn (fun x => gegWeight ϱ x * (p.eval x * p.eval x)) (Ioo (-1) 1) :=
    (hcont.integrableOn_Icc (a := -1) (b := 1)).mono_set Ioo_subset_Icc_self
  rw [integral_pos_iff_support_of_nonneg_ae _ hint]
  · have hfin : (p.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    have hsub : Ioo (-1 : ℝ) 1 \ (p.roots.toFinset : Set ℝ) ⊆
        Function.support fun x => gegWeight ϱ x * (p.eval x * p.eval x) := by
      intro x ⟨hx, hr⟩
      have hpx : p.eval x ≠ 0 := by
        intro h0
        exact hr (by simp [Multiset.mem_toFinset, mem_roots hp, h0])
      exact mul_ne_zero (gegWeight_pos ϱ hx).ne' (mul_ne_zero hpx hpx)
    rw [Measure.restrict_apply' measurableSet_Ioo]
    calc (0 : ENNReal) < volume (Ioo (-1 : ℝ) 1 \ (p.roots.toFinset : Set ℝ)) := by
          rw [measure_sdiff_null (hfin.measure_zero volume)]; simp
      _ ≤ _ := measure_mono (subset_inter hsub sdiff_subset)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (gegWeight_pos ϱ hx).le (mul_self_nonneg _)

/-! ### The space `L²(ν)` and the Hilbert basis -/

/-- The finite measure `ν = (1 − x²)^(ϱ − 1/2) dx` on `(−1, 1)`. -/
def gegMeasure (ϱ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (-1) 1)).withDensity fun x => ENNReal.ofReal (gegWeight ϱ x)

theorem isFiniteMeasure_gegMeasure {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) : IsFiniteMeasure (gegMeasure ϱ) :=
  isFiniteMeasure_withDensity_ofReal
    (((continuous_gegWeight hϱ).integrableOn_Icc (a := -1) (b := 1)).mono_set
      Ioo_subset_Icc_self).hasFiniteIntegral

theorem ae_gegMeasure_mem (ϱ : ℝ) : ∀ᵐ x ∂gegMeasure ϱ, x ∈ Ioo (-1 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

/-- `∫ g dν = ∫_{−1}^{1} w g`. -/
theorem integral_gegMeasure (ϱ : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂gegMeasure ϱ = ∫ x in (-1 : ℝ)..1, gegWeight ϱ x * g x := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, gegMeasure,
    show (fun x => ENNReal.ofReal (gegWeight ϱ x)) =
      fun x => (((gegWeight ϱ x).toNNReal : NNReal) : ENNReal) from rfl,
    integral_withDensity_eq_integral_smul (measurable_gegWeight ϱ).real_toNNReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp [NNReal.smul_def, Real.coe_toNNReal _ (gegWeight_pos ϱ hx).le]

theorem memLp_gegMeasure_of_continuous {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (gegMeasure ϱ) := by
  have := isFiniteMeasure_gegMeasure hϱ
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_gegMeasure_mem ϱ] with x hx using hC x (Ioo_subset_Icc_self hx)

/-- Polynomials as elements of `L²(ν)`. -/
def polyL {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) : ℝ[X] →ₗ[ℝ] Lp ℝ 2 (gegMeasure ϱ) where
  toFun p := (memLp_gegMeasure_of_continuous hϱ p.continuous).toLp fun x => p.eval x
  map_add' p q := by
    rw [← MemLp.toLp_add (memLp_gegMeasure_of_continuous hϱ p.continuous)
      (memLp_gegMeasure_of_continuous hϱ q.continuous)]
    congr 1
    funext x
    simp
  map_smul' c p := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_gegMeasure_of_continuous hϱ p.continuous)]
    congr 1
    funext x
    simp

theorem coeFn_polyL {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (p : ℝ[X]) :
    polyL hϱ p =ᵐ[gegMeasure ϱ] fun x => p.eval x :=
  MemLp.coeFn_toLp (memLp_gegMeasure_of_continuous hϱ p.continuous)

theorem inner_polyL {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (p q : ℝ[X]) :
    ⟪polyL hϱ p, polyL hϱ q⟫_ℝ = ∫ x in (-1 : ℝ)..1, gegWeight ϱ x * (p.eval x * q.eval x) := by
  rw [MeasureTheory.L2.inner_def, ← integral_gegMeasure]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polyL hϱ p, coeFn_polyL hϱ q] with x hp hq
  simp [hp, hq, mul_comm]

/-- The normalizing constant `c_k = (∫_{−1}^{1} w P_k²)^(−1/2)`. -/
def gegConst (ϱ : ℝ) (k : ℕ) : ℝ :=
  (√(∫ x in (-1 : ℝ)..1, gegWeight ϱ x * ((gegPoly ϱ k).eval x * (gegPoly ϱ k).eval x)))⁻¹

theorem gegConst_pos {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (k : ℕ) : 0 < gegConst ϱ k :=
  inv_pos.mpr (Real.sqrt_pos.mpr
    (integral_gegWeight_sq_pos hϱ (gegPoly_spec (ϱ := ϱ) (by linarith) k).1.ne_zero))

/-- The normalized Gegenbauer polynomials `c_k P_k` in `L²(ν)`. -/
def gegVec {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (k : ℕ) : Lp ℝ 2 (gegMeasure ϱ) :=
  polyL hϱ (C (gegConst ϱ k) * gegPoly ϱ k)

theorem orthonormal_gegVec {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) : Orthonormal ℝ (gegVec hϱ) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [gegVec, gegVec, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, real_inner_smul_left,
    real_inner_smul_right, inner_polyL]
  split_ifs with h
  · subst h
    have hI := integral_gegWeight_sq_pos hϱ (gegPoly_spec (ϱ := ϱ) (by linarith) j).1.ne_zero
    rw [gegConst, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hI.le, inv_mul_cancel₀ hI.ne']
  · rw [integral_gegPoly_mul_gegPoly hϱ h, mul_zero, mul_zero]

/-- The polynomials `P_k` span all polynomials (each `P_k` is monic of degree `k`). -/
theorem mem_span_gegPoly {ϱ : ℝ} (hϱ : -1 / 2 < ϱ) :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree = n → p ∈ Submodule.span ℝ (range (gegPoly ϱ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hpn
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨hmon, hdeg, -⟩ := gegPoly_spec hϱ n
  have hq : C p.leadingCoeff * gegPoly ϱ n ∈ Submodule.span ℝ (range (gegPoly ϱ)) := by
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  by_cases hpq : p - C p.leadingCoeff * gegPoly ϱ n = 0
  · rw [sub_eq_zero.mp hpq]; exact hq
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hd : (p - C p.leadingCoeff * gegPoly ϱ n).degree < p.degree := by
    refine degree_sub_lt_left ?_ hp ?_
    · rw [degree_C_mul hlc, degree_eq_natDegree hp, degree_eq_natDegree hmon.ne_zero, hdeg, hpn]
    · rw [leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]
  have hlt := natDegree_lt_natDegree hpq hd
  have hmem := ih _ (hpn ▸ hlt) _ rfl
  have : p = (p - C p.leadingCoeff * gegPoly ϱ n) + C p.leadingCoeff * gegPoly ϱ n := by ring
  rw [this]
  exact add_mem hmem hq

/-- **Completeness**: the normalized Gegenbauer polynomials span a dense subspace of `L²(ν)`
(bounded continuous functions are dense, and are uniformly approximated by polynomials on
`[−1, 1]`, Weierstrass). -/
theorem span_gegVec_dense {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) :
    ⊤ ≤ (Submodule.span ℝ (range (gegVec hϱ))).topologicalClosure := by
  have := isFiniteMeasure_gegMeasure hϱ
  have hpoly : ∀ p : ℝ[X], polyL hϱ p ∈ Submodule.span ℝ (range (gegVec hϱ)) := by
    intro p
    have hp := mem_span_gegPoly (ϱ := ϱ) (by linarith) _ p rfl
    have hmap : polyL hϱ p ∈ (Submodule.span ℝ (range (gegPoly ϱ))).map (polyL hϱ) :=
      Submodule.mem_map_of_mem hp
    rw [Submodule.map_span] at hmap
    refine (Submodule.span_le.mpr ?_) hmap
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hc := (gegConst_pos hϱ k).ne'
    have e : polyL hϱ (gegPoly ϱ k) = (gegConst ϱ k)⁻¹ • gegVec hϱ k := by
      rw [gegVec, ← smul_eq_C_mul, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  intro f _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg1, hg2⟩ := (Lp.memLp f).exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (ε / 3)) (by simp [hε])
  set M : ℝ := ((measureUnivNNReal (gegMeasure ϱ) : ℝ) ^ ((2 : ENNReal).toReal⁻¹)) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g g.continuous.continuousOn
    (ε / 3 / (M + 1)) (by positivity)
  refine ⟨polyL hϱ p, hpoly p, ?_⟩
  set G := hg2.toLp g
  have h1 : dist f G ≤ ε / 3 := by
    rw [Lp.dist_def]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [eLpNorm_congr_ae (g := ⇑f - ⇑g)
      (by filter_upwards [hg2.coeFn_toLp] with x hx; simp [G, hx])]
    exact hg1
  have h2 : dist G (polyL hϱ p) ≤ M * (ε / 3 / (M + 1)) := by
    rw [dist_eq_norm]
    apply Lp.norm_le_of_ae_bound (by positivity)
    filter_upwards [Lp.coeFn_sub G (polyL hϱ p), hg2.coeFn_toLp, coeFn_polyL hϱ p,
      ae_gegMeasure_mem ϱ] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs, abs_sub_comm]
    exact (hp x (Ioo_subset_Icc_self h4)).le
  have h3 : M * (ε / 3 / (M + 1)) ≤ ε / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc dist f (polyL hϱ p) ≤ dist f G + dist G (polyL hϱ p) := dist_triangle _ _ _
    _ < ε := by linarith

/-- **The Gegenbauer Hilbert basis** of `L²(ν)`: `k ↦ c_k P_k`. -/
def gegBasis {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) : HilbertBasis ℕ ℝ (Lp ℝ 2 (gegMeasure ϱ)) :=
  HilbertBasis.mk (orthonormal_gegVec hϱ) (span_gegVec_dense hϱ)

theorem gegBasis_apply {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (k : ℕ) : gegBasis hϱ k = gegVec hϱ k := by
  simp [gegBasis]

theorem coeFn_gegBasis {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (k : ℕ) :
    gegBasis hϱ k =ᵐ[gegMeasure ϱ] fun x => gegConst ϱ k * (gegPoly ϱ k).eval x := by
  rw [gegBasis_apply]
  filter_upwards [coeFn_polyL hϱ (C (gegConst ϱ k) * gegPoly ϱ k)] with x hx
  rw [gegVec, hx]
  simp

/-! ### Sanity checks -/

/-- `P_0 = 1`. -/
theorem gegPoly_zero {ϱ : ℝ} (hϱ : -1 / 2 < ϱ) : gegPoly ϱ 0 = 1 :=
  eq_one_of_monic_natDegree_zero (gegPoly_spec hϱ 0).1 (gegPoly_spec hϱ 0).2.1

/-- `P_1 = X`. -/
theorem gegPoly_one {ϱ : ℝ} (hϱ : -1 / 2 < ϱ) : gegPoly ϱ 1 = X := by
  obtain ⟨hm, hd, he⟩ := gegPoly_spec hϱ 1
  have h0 := congrArg (fun r => r.coeff 0) he
  simp only [coeff_gegOp, coeff_smul, smul_eq_mul,
    coeff_eq_zero_of_natDegree_lt (by omega : (gegPoly ϱ 1).natDegree < 0 + 2)] at h0
  have hc0 : (gegPoly ϱ 1).coeff 0 = 0 := by
    unfold gegEig at h0
    push_cast at h0
    have : (1 + 2 * ϱ) * (gegPoly ϱ 1).coeff 0 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hc1 : (gegPoly ϱ 1).coeff 1 = 1 := by
    have := hm.leadingCoeff
    rwa [leadingCoeff, hd] at this
  rw [eq_X_add_C_of_natDegree_le_one hd.le, hc0, hc1]
  simp

/-- `D P_2 = −λ_2 P_2` pins down `P_2 = X² − 1/(2ϱ + 2)`. -/
theorem gegPoly_two {ϱ : ℝ} (hϱ : -1 / 2 < ϱ) : gegPoly ϱ 2 = X ^ 2 - C (1 / (2 * ϱ + 2)) := by
  obtain ⟨hm, hd, he⟩ := gegPoly_spec hϱ 2
  have hc : ∀ m, 2 < m → (gegPoly ϱ 2).coeff m = 0 :=
    fun m hm' => coeff_eq_zero_of_natDegree_lt (by omega)
  have hc2 : (gegPoly ϱ 2).coeff 2 = 1 := by
    have := hm.leadingCoeff
    rwa [leadingCoeff, hd] at this
  have e0 := congrArg (fun r => r.coeff 0) he
  have e1 := congrArg (fun r => r.coeff 1) he
  simp only [coeff_gegOp, coeff_smul, smul_eq_mul, hc 3 (by norm_num), hc2] at e0 e1
  unfold gegEig at e0 e1
  push_cast at e0 e1
  have h1 : (gegPoly ϱ 2).coeff 1 = 0 := by
    have : (2 + 2 * ϱ + 1) * (gegPoly ϱ 2).coeff 1 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hpos : 0 < 2 * ϱ + 2 := by linarith
  have h0' : (gegPoly ϱ 2).coeff 0 * (2 * ϱ + 2) = -1 := by linear_combination (1 / 2) * e0
  have h0 : (gegPoly ϱ 2).coeff 0 = -(1 / (2 * ϱ + 2)) := by
    calc (gegPoly ϱ 2).coeff 0 = (gegPoly ϱ 2).coeff 0 * (2 * ϱ + 2) / (2 * ϱ + 2) := by
          rw [mul_div_assoc, div_self hpos.ne', mul_one]
      _ = _ := by rw [h0']; ring
  ext m
  rcases m with _ | _ | _ | m
  · simp [h0]
  · simp [h1]
  · simp [hc2]
  · rw [hc _ (by omega)]
    simp [coeff_X_pow]

end PansuC2.Spectrum
