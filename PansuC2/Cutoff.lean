/-
Cut-off functions near the characteristic set (`cutψ`, `cutoff`), the cut-off flux field `cutVec`
and the density `Hdens` (setting of the first variation formula, CKL-JS Proposition 2.6).
-/
module

public import PansuC2.MeanCurvatureChart

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

/-! ### The cut-off -/

/-- `ψ(t) = 0` for `t ≤ 1`, `ψ(t) = 1` for `t ≥ 2`, smooth. -/
def cutψ (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

lemma cutψ_eq_zero {t : ℝ} (h : t ≤ 1) : cutψ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutψ_eq_one {t : ℝ} (h : 2 ≤ t) : cutψ t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cutψ_nonneg (t : ℝ) : 0 ≤ cutψ t := Real.smoothTransition.nonneg _

lemma cutψ_le_one (t : ℝ) : cutψ t ≤ 1 := Real.smoothTransition.le_one _

lemma contDiff_cutψ : ContDiff ℝ 1 cutψ :=
  (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)

lemma exists_fderiv_cutψ_bound : ∃ L, 0 ≤ L ∧ ∀ t, ‖fderiv ℝ cutψ t‖ ≤ L := by
  have hc : Continuous (fderiv ℝ cutψ) := contDiff_cutψ.continuous_fderiv one_ne_zero
  have hs : HasCompactSupport (fderiv ℝ cutψ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2)) fun t ht => ?_
    rcases not_and_or.mp ht with h | h
    · have hev : cutψ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.mp h)] with s hs
        exact cutψ_eq_zero (le_of_lt hs)
      rw [hev.fderiv_eq, fderiv_const_apply]
    · have hev : cutψ =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.mp h)] with s hs
        exact cutψ_eq_one (le_of_lt hs)
      rw [hev.fderiv_eq, fderiv_const_apply]
  obtain ⟨L, hL⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max L 0, le_max_right _ _, fun t => (hL t).trans (le_max_left _ _)⟩

/-- The cut-off `ψ_τ(p) = ψ(|N_H(p)|/τ)`, a function of the point (chart independent). -/
def cutoff (N : V × ℝ → V × ℝ) (τ : ℝ) (p : V × ℝ) : ℝ := cutψ (‖(N p).1‖ / τ)

variable {S : Set (V × ℝ)} {ch : C2Chart E S} {N : V × ℝ → V × ℝ} {τ : ℝ}

omit [FiniteDimensional ℂ V] in
lemma cutoff_eq_zero (hτ : 0 < τ) {p : V × ℝ} (h : ‖(N p).1‖ ≤ τ) : cutoff N τ p = 0 :=
  cutψ_eq_zero ((div_le_one hτ).mpr h)

omit [FiniteDimensional ℂ V] in
lemma cutoff_eq_one (hτ : 0 < τ) {p : V × ℝ} (h : 2 * τ ≤ ‖(N p).1‖) : cutoff N τ p = 1 :=
  cutψ_eq_one ((le_div_iff₀ hτ).mpr (by linarith))

omit [FiniteDimensional ℂ V] in
lemma cutoff_mem (p : V × ℝ) : 0 ≤ cutoff N τ p ∧ cutoff N τ p ≤ 1 :=
  ⟨cutψ_nonneg _, cutψ_le_one _⟩

omit [FiniteDimensional ℂ V] in
lemma continuousAt_normN (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    ContinuousAt (fun z => ‖(N (ch.φ z)).1‖) y :=
  ((hN.contDiff.continuousOn.continuousAt (ch.isOpen.mem_nhds hy)).fst).norm

omit [FiniteDimensional ℂ V] in
/-- Near a point with `|N_H| < τ` the cut-off vanishes. -/
lemma eventually_cutoff_zero (hN : ChartNormal ch N) (hτ : 0 < τ) {y : E} (hy : y ∈ ch.U)
    (h : ‖(N (ch.φ y)).1‖ < τ) : ∀ᶠ z in 𝓝 y, cutoff N τ (ch.φ z) = 0 := by
  filter_upwards [(continuousAt_normN hN hy).eventually (Iio_mem_nhds h)] with z hz
  exact cutoff_eq_zero hτ (le_of_lt hz)

omit [FiniteDimensional ℂ V] in
lemma eventually_cutoff_one (hN : ChartNormal ch N) (hτ : 0 < τ) {y : E} (hy : y ∈ ch.U)
    (h : 2 * τ < ‖(N (ch.φ y)).1‖) : ∀ᶠ z in 𝓝 y, cutoff N τ (ch.φ z) = 1 := by
  filter_upwards [(continuousAt_normN hN hy).eventually (Ioi_mem_nhds h)] with z hz
  exact cutoff_eq_one hτ (le_of_lt hz)

omit [FiniteDimensional ℂ V] in
lemma contDiffAt_cutoff (hN : ChartNormal ch N) (hτ : 0 < τ) {y : E} (hy : y ∈ ch.U) :
    ContDiffAt ℝ 1 (fun z => cutoff N τ (ch.φ z)) y := by
  by_cases h0 : (N (ch.φ y)).1 = 0
  · refine contDiffAt_const.congr_of_eventuallyEq (eventually_cutoff_zero hN hτ hy ?_)
    rw [h0, norm_zero]; exact hτ
  · have hNφ : ContDiffAt ℝ 1 (fun z => (N (ch.φ z)).1) y :=
      (hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).fst
    have hn : ContDiffAt ℝ 1 (fun z => ‖(N (ch.φ z)).1‖) y := (contDiffAt_norm ℝ h0).comp y hNφ
    exact contDiff_cutψ.contDiffAt.comp y (hn.div_const τ)

omit [FiniteDimensional ℂ V] in
lemma fderiv_cutoff_eq_zero (hN : ChartNormal ch N) (hτ : 0 < τ) {y : E} (hy : y ∈ ch.U)
    (h : ‖(N (ch.φ y)).1‖ < τ ∨ 2 * τ < ‖(N (ch.φ y)).1‖) :
    fderiv ℝ (fun z => cutoff N τ (ch.φ z)) y = 0 := by
  rcases h with h | h
  · have hev : (fun z => cutoff N τ (ch.φ z)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      eventually_cutoff_zero hN hτ hy h
    rw [hev.fderiv_eq, fderiv_const_apply]
  · have hev : (fun z => cutoff N τ (ch.φ z)) =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
      eventually_cutoff_one hN hτ hy h
    rw [hev.fderiv_eq, fderiv_const_apply]

omit [FiniteDimensional ℂ V] in
/-- `‖Dψ_τ‖ ≤ L ‖D(N∘φ)‖ / τ`. -/
lemma norm_fderiv_cutoff_le (hN : ChartNormal ch N) (hτ : 0 < τ) {L : ℝ}
    (hL : ∀ t, ‖fderiv ℝ cutψ t‖ ≤ L) {y : E} (hy : y ∈ ch.U) :
    ‖fderiv ℝ (fun z => cutoff N τ (ch.φ z)) y‖ ≤ L / τ * ‖fderiv ℝ (N ∘ ch.φ) y‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  by_cases h0 : (N (ch.φ y)).1 = 0
  · rw [fderiv_cutoff_eq_zero hN hτ hy (Or.inl (by rw [h0, norm_zero]; exact hτ)), norm_zero]
    positivity
  · have hNφd : DifferentiableAt ℝ (N ∘ ch.φ) y :=
      (hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
    have hfst : DifferentiableAt ℝ (fun z => (N (ch.φ z)).1) y := hNφd.fst
    have hnd : DifferentiableAt ℝ (norm : V → ℝ) (N (ch.φ y)).1 :=
      (contDiffAt_norm ℝ h0 (n := 1)).differentiableAt one_ne_zero
    have hnorm : ‖fderiv ℝ (fun z => ‖(N (ch.φ z)).1‖) y‖ ≤ ‖fderiv ℝ (N ∘ ch.φ) y‖ := by
      have hc : fderiv ℝ (fun z => ‖(N (ch.φ z)).1‖) y =
          (fderiv ℝ (norm : V → ℝ) (N (ch.φ y)).1).comp (fderiv ℝ (fun z => (N (ch.φ z)).1) y) :=
        fderiv_comp (g := (norm : V → ℝ)) y hnd hfst
      rw [hc]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := norm_fderiv_le_of_lipschitz ℝ (x₀ := (N (ch.φ y)).1) (lipschitzWith_one_norm (E := V))
      simp only [NNReal.coe_one] at h1
      have h2 : ‖fderiv ℝ (fun z => (N (ch.φ z)).1) y‖ ≤ ‖fderiv ℝ (N ∘ ch.φ) y‖ := by
        have : fderiv ℝ (fun z => (N (ch.φ z)).1) y =
            (ContinuousLinearMap.fst ℝ V ℝ).comp (fderiv ℝ (N ∘ ch.φ) y) :=
          (hNφd.hasFDerivAt.fst).fderiv
        rw [this]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ V ℝ)
      nlinarith [norm_nonneg (fderiv ℝ (fun z => (N (ch.φ z)).1) y)]
    have hnd2 : DifferentiableAt ℝ (fun z => ‖(N (ch.φ z)).1‖ / τ) y := by
      simp only [div_eq_mul_inv]
      exact (hnd.comp y hfst).mul_const τ⁻¹
    have hcomp : fderiv ℝ (fun z => cutoff N τ (ch.φ z)) y =
        (fderiv ℝ cutψ (‖(N (ch.φ y)).1‖ / τ)).comp
          (fderiv ℝ (fun z => ‖(N (ch.φ z)).1‖ / τ) y) :=
      fderiv_comp (g := cutψ) y (contDiff_cutψ.differentiable one_ne_zero _) hnd2
    rw [hcomp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hdiv : fderiv ℝ (fun z => ‖(N (ch.φ z)).1‖ / τ) y =
        τ⁻¹ • fderiv ℝ (fun z => ‖(N (ch.φ z)).1‖) y := by
      simp only [div_eq_mul_inv]
      have hh : HasFDerivAt (fun z => ‖(N (ch.φ z)).1‖)
          (fderiv ℝ (fun z => ‖(N (ch.φ z)).1‖) y) y := (hnd.comp y hfst).hasFDerivAt
      rw [(hh.mul_const τ⁻¹).fderiv]
    rw [hdiv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτ]
    calc ‖fderiv ℝ cutψ (‖(N (ch.φ y)).1‖ / τ)‖ * (τ⁻¹ * ‖fderiv ℝ (fun z => ‖(N (ch.φ z)).1‖) y‖)
        ≤ L * (τ⁻¹ * ‖fderiv ℝ (N ∘ ch.φ) y‖) :=
          mul_le_mul (hL _) (mul_le_mul_of_nonneg_left hnorm (by positivity)) (by positivity) hL0
      _ = L / τ * ‖fderiv ℝ (N ∘ ch.φ) y‖ := by ring

/-! ### The cut-off identity in a chart -/

section ChartCut

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- The tangent vector of the perimeter flux: `Z(p) = |N_H| W − g₁(N, W) hor(p, ν_H)`. -/
def fluxZ (N W : V × ℝ → V × ℝ) (p : V × ℝ) : V × ℝ :=
  ‖(N p).1‖ • W p - g1pair (ofProd p) (N p) (W p) • hor p (nuOf (N p))

lemma fderiv_pVec (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    (W : V × ℝ → V × ℝ) :
    fderiv ℝ ch.φ y (pVec b ch W y) = |chartDet ch N b y| • fluxZ N W (ch.φ y) := by
  have hMν : (N (ch.φ y)).1 = ‖(N (ch.φ y)).1‖ • nuOf (N (ch.φ y)) := by
    rw [nuOf_eq_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
  have hrν : rip (N (ch.φ y)).1 (nuOf (N (ch.φ y))) = ‖(N (ch.φ y)).1‖ := by
    conv_lhs => rw [hMν]
    rw [rip_rsmul_left, rip_self, norm_nuOf hreg]; ring
  have hdc : ∀ x, detCol (colsD b ch.φ y) x = g1Lin (ch.φ y) (N (ch.φ y)) x * chartDet ch N b y :=
    fun x => detCol_chart hN b hy x
  rw [pVec, map_neg, fderiv_colVec, hdc, hdc, aFun, ghat_eq b hN hy hreg, g1Lin_apply, g1pair_hor,
    g1Lin_apply, hor_smul, rip_rsmul_right]
  simp only [nuC, Function.comp_apply, hrν, fluxZ]
  rw [← sign_mul_self (chartDet ch N b y), orientC]
  module

lemma contDiffAt_aFun (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    ContDiffAt ℝ 1 (aFun b ch) y :=
  ((contDiffAt_nuHor hN hy hreg).const_smul (-(orientC ch N b y))).congr_of_eventuallyEq
    (aFun_eventually b hN hy hreg)

lemma contDiffAt_pVec (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) : ContDiffAt ℝ 1 (pVec b ch W) y := by
  set O := {z | z ∈ ch.U ∧ (N (ch.φ z)).1 ≠ 0}
  have hO : IsOpen O := isOpen_reg hN
  have hOU : O ⊆ ch.U := fun z hz => hz.1
  have ha : ContDiffOn ℝ 1 (aFun b ch) O := fun z hz =>
    (contDiffAt_aFun b hN hz.1 hz.2).contDiffWithinAt
  have hcv := contDiffOn_colVec (b := b) hO (ch.contDiff.mono hOU) ha
    (hW.comp_contDiffOn ((ch.contDiff.of_le (by norm_num)).mono hOU))
  exact (hcv.contDiffAt (hO.mem_nhds ⟨hy, hreg⟩)).neg

/-- The cut-off flux field `ψ_τ A`. -/
def cutVec (ch' : C2Chart E S) (N' : V × ℝ → V × ℝ) (τ' : ℝ) (W : V × ℝ → V × ℝ) (z : E) : E :=
  cutoff N' τ' (ch'.φ z) • pVec b ch' W z

lemma contDiffOn_cutVec (hN : ChartNormal ch N) (hτ : 0 < τ) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) : ContDiffOn ℝ 1 (cutVec b ch N τ W) ch.U := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hreg : (N (ch.φ y)).1 = 0
  · refine contDiffAt_const (c := (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_cutoff_zero hN hτ hy (by rw [hreg, norm_zero]; exact hτ)] with z hz
    simp [cutVec, hz]
  · exact (contDiffAt_cutoff hN hτ hy).smul (contDiffAt_pVec b hN hy hreg hW)

lemma fderiv_cutVec (hN : ChartNormal ch N) (hτ : 0 < τ) {y : E} (hy : y ∈ ch.U)
    (W : V × ℝ → V × ℝ) :
    fderiv ℝ ch.φ y (cutVec b ch N τ W y) =
      |chartDet ch N b y| • (cutoff N τ (ch.φ y) • fluxZ N W (ch.φ y)) := by
  by_cases hreg : (N (ch.φ y)).1 = 0
  · have : cutoff N τ (ch.φ y) = 0 := cutoff_eq_zero hτ (by rw [hreg, norm_zero]; exact hτ.le)
    simp [cutVec, this]
  · rw [cutVec, map_smul, fderiv_pVec b hN hy hreg, smul_comm]

/-- The density `|G| H₀ φ_W` of `∫ H₀ φ_W dσ_H` in the chart. -/
def Hdens (ch' : C2Chart E S) (N' : V × ℝ → V × ℝ) (W : V × ℝ → V × ℝ) (y : E) : ℝ :=
  ‖gdens0 ch' b y‖ * (H0C ch' N' y * speedC ch' N' W y)

lemma Hdens_reg (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    (W : V × ℝ → V × ℝ) :
    Hdens b ch N W y =
      |chartDet ch N b y| * H0C ch N y * g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (W (ch.φ y)) := by
  have h := fluxDens_eq b hN W hy hreg
  rw [fluxDens, ← gdens0_eq_cofG b hy] at h
  rw [Hdens]
  linear_combination (H0C ch N y) * h.symm

lemma gdens0_eq_zero_iff (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    gdens0 ch b y = 0 ↔ (N (ch.φ y)).1 = 0 := by
  rw [gdens0_chart b hN hy, neg_smul, neg_eq_zero, smul_eq_zero]
  exact ⟨fun h => h.resolve_left (chartDet_ne_zero hN b hy), fun h => Or.inr h⟩

lemma Hdens_char (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hc : (N (ch.φ y)).1 = 0)
    (W : V × ℝ → V × ℝ) : Hdens b ch N W y = 0 := by
  rw [Hdens, (gdens0_eq_zero_iff b hN hy).mpr hc, norm_zero, zero_mul]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
/-- Product rule for the divergence. -/
lemma divB_smul {f : E → ℝ} {A : E → E} {y : E} (hf : DifferentiableAt ℝ f y)
    (hA : DifferentiableAt ℝ A y) :
    divB b (fun z => f z • A z) y = f y * divB b A y + fderiv ℝ f y (A y) := by
  have hd : HasFDerivAt (fun z => f z • A z) (f y • fderiv ℝ A y + (fderiv ℝ f y).smulRight (A y)) y :=
    hf.hasFDerivAt.smul hA.hasFDerivAt
  simp only [divB, hd.fderiv, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  congr 1
  conv_rhs => rw [← b.sum_repr (A y), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, Module.Basis.coord_apply]
  ring
