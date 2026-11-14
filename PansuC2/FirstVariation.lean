/-
**CKL-JS Proposition 2.7**: `δ𝓕_h[W] = ∫_Σ (H₀ − h) φ_W dσ_H` for every `C¹` field `W`, with absolute
convergence (CKL-JS §2).

Proof (in chart form, close to the source's): with the cut-off `ψ_τ = ψ(|N_H|/τ)` (`ψ = 0` on
`(−∞, 1]`, `ψ = 1` on `[2, ∞)`), in every chart and on all of the chart domain,
`ψ_τ δp[W] = ψ_τ |G| H₀ φ_W + div(ψ_τ A) − Dψ_τ[A]` (`A = pVec W`, `pdot_sub_divB_pVec`). The divergence
terms integrate to zero (Stokes in chart form, `sum_integral_fderiv_partition_eq_zero`; the field
`ψ_τ A` is `C¹` because `ψ_τ` vanishes near `Σ_char`). The error term is `O(τ⁻¹ |{|G| < Cτ}|) = O(τ^{n−1})`
by CKL-JS Corollary 2.2 (`γ = 0`), and `n ≥ 2`. Letting `τ → 0` (dominated convergence; `|H₀| ≤ C(1 + 1/|G|)`,
`1/|G| ∈ L¹` by CKL-JS Corollary 2.2 with `γ = 1 < n`) gives `δP₀[W] = ∫ H₀ φ_W dσ_H`; with the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)
(`deltaV_eq_integral_speed`) this is CKL-JS Proposition 2.7.
-/
module

public import PansuC2.CharNull
public import PansuC2.ChartPartition
public import PansuC2.ChartTransition
public import PansuC2.MeanCurvatureChart
public import PansuC2.RigidityStable
public import PansuC2.SublevelChart
public import PansuC2.VolumeVariation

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

/-- **The cut-off identity** on the whole chart domain:
`ψ_τ δp[W] = ψ_τ |G| H₀ φ_W + div(ψ_τ A) − Dψ_τ[A]`. -/
theorem cut_identity (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hτ : 0 < τ) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {y : E} (hy : y ∈ ch.U) :
    cutoff N τ (ch.φ y) * pdot ch b W y =
      cutoff N τ (ch.φ y) * Hdens b ch N W y + divB b (cutVec b ch N τ W) y -
        fderiv ℝ (fun z => cutoff N τ (ch.φ z)) y (pVec b ch W y) := by
  by_cases hreg : (N (ch.φ y)).1 = 0
  · have hlt : ‖(N (ch.φ y)).1‖ < τ := by rw [hreg, norm_zero]; exact hτ
    have h0 : cutoff N τ (ch.φ y) = 0 := cutoff_eq_zero hτ hlt.le
    have hev : cutVec b ch N τ W =ᶠ[𝓝 y] fun _ => (0 : E) := by
      filter_upwards [eventually_cutoff_zero hN hτ hy hlt] with z hz
      simp [cutVec, hz]
    have hdiv : divB b (cutVec b ch N τ W) y = 0 := by
      simp [divB, hev.fderiv_eq]
    rw [h0, hdiv, fderiv_cutoff_eq_zero hN hτ hy (Or.inl hlt)]
    simp
  · have hφd : DifferentiableAt ℝ ch.φ y :=
      (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
    have hWφ : DifferentiableAt ℝ (W ∘ ch.φ) y := (hW.differentiable one_ne_zero _).comp y hφd
    have h1 := pdot_sub_divB_pVec b hE hN hy hreg hWφ
    rw [← Hdens_reg b hN hy hreg] at h1
    have h2 := divB_smul b ((contDiffAt_cutoff hN hτ hy).differentiableAt one_ne_zero)
      ((contDiffAt_pVec b hN hy hreg hW).differentiableAt one_ne_zero)
    have : cutVec b ch N τ W = fun z => cutoff N τ (ch.φ z) • pVec b ch W z := rfl
    rw [this, h2]
    have : pdot ch b W y = Hdens b ch N W y + divB b (pVec b ch W) y := by linarith
    rw [this]; ring

/-! ### Continuity, measurability and bounds in a chart -/

lemma continuousAt_pdot {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) (hN : ChartNormal ch N) {y : E}
    (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) : ContinuousAt (pdot ch b W) y := by
  have hG := (continuousOn_gdens0 (ch := ch) b).continuousAt (ch.isOpen.mem_nhds hy)
  have hD := (continuousOn_gdot (ch := ch) b hW).continuousAt (ch.isOpen.mem_nhds hy)
  have hG0 : gdens0 ch b y ≠ 0 := fun h => hreg ((gdens0_eq_zero_iff b hN hy).mp h)
  unfold pdot
  refine ContinuousAt.div ?_ hG.norm (norm_ne_zero_iff.mpr hG0)
  exact Complex.continuous_re.continuousAt.comp (hG.inner hD)

omit [FiniteDimensional ℂ V] in
lemma continuousAt_g1pair_comp {f g : E → V × ℝ} {y : E} (hf : ContinuousAt f y)
    (hg : ContinuousAt g y) (h : E → V × ℝ) (hh : ContinuousAt h y) :
    ContinuousAt (fun z => g1pair (ofProd (f z)) (g z) (h z)) y := by
  simp only [g1pair_eq]
  have hr : ∀ {u v : E → V}, ContinuousAt u y → ContinuousAt v y →
      ContinuousAt (fun z => rip (u z) (v z)) y := fun hu hv =>
    Complex.continuous_re.continuousAt.comp (hu.inner hv)
  exact (hr hg.fst hh.fst).add (hg.snd.mul (hh.snd.add (hr (hf.fst.const_smul I) hh.fst)))

lemma continuousAt_speedC {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) : ContinuousAt (speedC ch N W) y := by
  have hφ : ContinuousAt ch.φ y := ch.continuousAt hy
  have hNφ : ContinuousAt (fun z => N (ch.φ z)) y :=
    hN.contDiff.continuousOn.continuousAt (ch.isOpen.mem_nhds hy)
  unfold speedC
  exact (continuousAt_g1pair_comp hφ hNφ _ (hW.continuous.continuousAt.comp hφ)).div hNφ.fst.norm
    (norm_ne_zero_iff.mpr hreg)

lemma continuousAt_Hdens (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ContinuousAt (Hdens b ch N W) y := by
  have hG := (continuousOn_gdens0 (ch := ch) b).continuousAt (ch.isOpen.mem_nhds hy)
  have hH := (continuousOn_H0C hE hN).continuousAt ((isOpen_reg hN).mem_nhds ⟨hy, hreg⟩)
  exact hG.norm.mul (hH.mul (continuousAt_speedC hW hN hy hreg))

lemma continuousOn_of_char_zero (hN : ChartNormal ch N) {f : E → ℝ}
    (hreg : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0 → ContinuousAt f y)
    (hchar : ∀ y ∈ ch.U, (N (ch.φ y)).1 = 0 → f =ᶠ[𝓝 y] fun _ => 0) : ContinuousOn f ch.U := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : (N (ch.φ y)).1 = 0
  · exact continuousAt_const.congr (hchar y hy h).symm
  · exact hreg y hy h

lemma continuousOn_cut_pdot (hN : ChartNormal ch N) (hτ : 0 < τ) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) :
    ContinuousOn (fun z => cutoff N τ (ch.φ z) * pdot ch b W z) ch.U := by
  refine continuousOn_of_char_zero hN (fun y hy hreg => ?_) fun y hy hc => ?_
  · exact (contDiffAt_cutoff hN hτ hy).continuousAt.mul (continuousAt_pdot b hW hN hy hreg)
  · filter_upwards [eventually_cutoff_zero hN hτ hy (by rw [hc, norm_zero]; exact hτ)] with z hz
    rw [hz, zero_mul]

lemma continuousOn_cut_Hdens (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) (hτ : 0 < τ) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    ContinuousOn (fun z => cutoff N τ (ch.φ z) * Hdens b ch N W z) ch.U := by
  refine continuousOn_of_char_zero hN (fun y hy hreg => ?_) fun y hy hc => ?_
  · exact (contDiffAt_cutoff hN hτ hy).continuousAt.mul (continuousAt_Hdens b hE hW hN hy hreg)
  · filter_upwards [eventually_cutoff_zero hN hτ hy (by rw [hc, norm_zero]; exact hτ)] with z hz
    rw [hz, zero_mul]

lemma continuousOn_dcut_pVec (hN : ChartNormal ch N) (hτ : 0 < τ) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) :
    ContinuousOn (fun z => fderiv ℝ (fun z => cutoff N τ (ch.φ z)) z (pVec b ch W z)) ch.U := by
  refine continuousOn_of_char_zero hN (fun y hy hreg => ?_) fun y hy hc => ?_
  · have h1 : ContinuousAt (fderiv ℝ (fun z => cutoff N τ (ch.φ z))) y :=
      ((contDiffAt_cutoff hN hτ hy).fderiv_right (m := 0) le_rfl).continuousAt
    exact h1.clm_apply (contDiffAt_pVec b hN hy hreg hW).continuousAt
  · have hlt : ‖(N (ch.φ y)).1‖ < τ := by rw [hc, norm_zero]; exact hτ
    filter_upwards [(continuousAt_normN hN hy).eventually (Iio_mem_nhds hlt),
      ch.isOpen.mem_nhds hy] with z hz hzU
    rw [fderiv_cutoff_eq_zero hN hτ hzU (Or.inl hz), zero_apply]

lemma continuousOn_divB_cutVec (hN : ChartNormal ch N) (hτ : 0 < τ) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) : ContinuousOn (divB b (cutVec b ch N τ W)) ch.U := by
  have hD : ContinuousOn (fderiv ℝ (cutVec b ch N τ W)) ch.U :=
    (contDiffOn_cutVec b hN hτ hW).continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  unfold divB
  exact continuousOn_finsetSum _ fun k _ =>
    (b.coord k).toContinuousLinearMap.continuous.comp_continuousOn
      (hD.clm_apply continuousOn_const)

/-- `|G| H₀ φ_W` is `O(1 + 1/|G|)` on compact parts of charts. -/
lemma exists_Hdens_bound (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ K, |Hdens b ch N W y| ≤ C * (1 + ‖gdens0 ch b y‖⁻¹) := by
  obtain ⟨C, hC0, hC⟩ := exists_H0C_bound b hE hN hK hKU
  obtain ⟨B1, hB10, hB1⟩ := exists_nonneg_bound hK ((continuousOn_chartDet hN b).mono hKU)
  have hφ : ContinuousOn ch.φ K := ch.contDiff.continuousOn.mono hKU
  have hg : ContinuousOn (fun z => g1pair (ofProd (ch.φ z)) (N (ch.φ z)) (W (ch.φ z))) K :=
    fun z hz => (continuousAt_g1pair_comp (ch.continuousAt (hKU hz))
      (hN.contDiff.continuousOn.continuousAt (ch.isOpen.mem_nhds (hKU hz))) _
      (hW.continuous.continuousAt.comp (ch.continuousAt (hKU hz)))).continuousWithinAt
  obtain ⟨B2, hB20, hB2⟩ := exists_nonneg_bound hK hg
  refine ⟨B1 * C * B2, by positivity, fun y hy => ?_⟩
  by_cases hreg : (N (ch.φ y)).1 = 0
  · rw [Hdens_char b hN (hKU hy) hreg, abs_zero]
    have : 0 ≤ 1 + ‖gdens0 ch b y‖⁻¹ := by positivity
    positivity
  · rw [Hdens_reg b hN (hKU hy) hreg, abs_mul, abs_mul, abs_abs]
    have h1 := hB1 y hy
    have h2 := hB2 y hy
    have h3 := hC y hy hreg
    rw [Real.norm_eq_abs] at h1 h2
    have h4 : 0 ≤ C * (1 + ‖gdens0 ch b y‖⁻¹) := by positivity
    calc |chartDet ch N b y| * |H0C ch N y| * |g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (W (ch.φ y))|
        ≤ B1 * (C * (1 + ‖gdens0 ch b y‖⁻¹)) * B2 := by gcongr
      _ = B1 * C * B2 * (1 + ‖gdens0 ch b y‖⁻¹) := by ring

lemma exists_pVec_bound (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U) :
    ∃ B, 0 ≤ B ∧ ∀ z ∈ K, ‖pVec b ch W z‖ ≤ B := by
  obtain ⟨Bφ, hBφ0, hBφ⟩ := exists_nonneg_bound hK (ch.contDiff.continuousOn.mono hKU)
  obtain ⟨BD, hBD0, hBD⟩ := exists_nonneg_bound hK
    ((ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)).mono hKU)
  obtain ⟨BW, hBW0, hBW⟩ := exists_nonneg_bound hK
    (hW.continuous.comp_continuousOn (ch.contDiff.continuousOn.mono hKU))
  set Bb : ℝ := ∑ j, ‖b j‖
  have hBb : ∀ j, ‖b j‖ ≤ Bb := fun j =>
    Finset.single_le_sum (f := fun j => ‖b j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hBb0 : 0 ≤ Bb := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set B1 : ℝ := BW + BD * Bb
  have hB10 : 0 ≤ B1 := by positivity
  set Ω := ‖detΩc (V := V)‖
  have hΩ0 : 0 ≤ Ω := ContinuousMultilinearMap.opNorm_nonneg _
  refine ⟨𝔪 * (Ω * ((1 + Bφ) * B1 ^ 𝔪) * Bb), by positivity, fun z hz => ?_⟩
  rw [pVec, norm_neg, colVec]
  refine (norm_sum_le _ _).trans ?_
  have hk : ∀ k, ‖detCol (Function.update (colsD b ch.φ z) k ((W ∘ ch.φ) z)) (aFun b ch z) • b k‖ ≤
      Ω * ((1 + Bφ) * B1 ^ 𝔪) * Bb := by
    intro k
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ((abs_detCol_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hΩ0)) (hBb k)
      (norm_nonneg _) (by positivity)
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    · refine (norm_hor_le _ _).trans ?_
      have := norm_ghat_le b (ch := ch) z
      have h2 := hBφ z hz
      nlinarith [norm_nonneg (ghat b ch z), norm_nonneg (ch.φ z)]
    · have hp : ∏ j, ‖Function.update (colsD b ch.φ z) k ((W ∘ ch.φ) z) j‖ ≤
          ∏ _j : Fin 𝔪, B1 := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        by_cases hj : j = k
        · subst hj; rw [Function.update_self]
          have := hBW z hz; linarith [mul_nonneg hBD0 hBb0]
        · rw [Function.update_of_ne hj]
          have : ‖colsD b ch.φ z j‖ ≤ BD * Bb :=
            ((fderiv ℝ ch.φ z).le_opNorm _).trans
              (mul_le_mul (hBD z hz) (hBb j) (norm_nonneg _) hBD0)
          linarith
      simpa using hp
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  simp

variable [MeasurableSpace E] [BorelSpace E]

/-- **The cut-off error is `O(τ^{n−1})`** (CKL-JS Corollary 2.2 with `γ = 0`): for a weight `|w| ≤ 1`
supported in a compact `K ⊆ U`, `|∫_U w Dψ_τ[A]| ≤ C τ^{n−1}` for small `τ > 0`. -/
lemma cut_error_bound (hn : 2 ≤ Module.finrank ℂ V) (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U) {w : E → ℝ} {Bw : ℝ} (hBw : 0 ≤ Bw)
    (hw1 : ∀ z ∈ K, |w z| ≤ Bw) (hw0 : ∀ z ∈ ch.U, z ∉ K → w z = 0) :
    ∃ C τ₀, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ < τ₀ →
      |∫ z in ch.U, w z * fderiv ℝ (fun z => cutoff N τ (ch.φ z)) z (pVec b ch W z) ∂b.addHaar| ≤
        C * τ ^ (Module.finrank ℂ V - 1) := by
  set μ := b.addHaar
  set n := Module.finrank ℂ V
  obtain ⟨L, hL0, hL⟩ := exists_fderiv_cutψ_bound
  obtain ⟨BA, hBA0, hBA⟩ := exists_pVec_bound b hN hW hK hKU
  have hNφc : ContinuousOn (fderiv ℝ (N ∘ ch.φ)) ch.U :=
    hN.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  obtain ⟨BN, hBN0, hBN⟩ := exists_nonneg_bound (F := E →L[ℝ] V × ℝ) hK (hNφc.mono hKU)
  obtain ⟨Bc, hBc0, hBc⟩ := exists_nonneg_bound hK ((continuousOn_chartDet hN b).mono hKU)
  set Bc' := Bc + 1
  have hBc' : 0 < Bc' := by positivity
  obtain ⟨δ, hδ, r₀, hr₀, Cs, hCs, hsub⟩ :=
    chart_uniform_sublevel_measure hN b (W := 0) contDiff_const hK hKU μ
  refine ⟨Bw * L * BN * BA * Cs.toReal * (3 * Bc') ^ n, r₀ / (3 * Bc'), by positivity,
    fun τ hτ hτ₀ => ?_⟩
  set r := 3 * Bc' * τ
  have hr : 0 < r := by positivity
  have hrr : r < r₀ := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * Bc')).mp hτ₀
    simp only [r]; linarith
  set B := K ∩ {y | ‖gdens0 ch b y‖ < r}
  have hBm : MeasurableSet B := by
    have ho : IsOpen (ch.U ∩ gdens0 ch b ⁻¹' {v : V | ‖v‖ < r}) :=
      (continuousOn_gdens0 (ch := ch) b).isOpen_inter_preimage ch.isOpen
        (isOpen_lt continuous_norm continuous_const)
    have : B = K ∩ (ch.U ∩ gdens0 ch b ⁻¹' {v : V | ‖v‖ < r}) := by
      ext z; constructor
      · rintro ⟨hz, hz'⟩; exact ⟨hz, hKU hz, hz'⟩
      · rintro ⟨hz, -, hz'⟩; exact ⟨hz, hz'⟩
    rw [this]; exact hK.isClosed.measurableSet.inter ho.measurableSet
  have hμB : μ B ≤ Cs * ENNReal.ofReal (r ^ n) := by
    have := hsub 0 (by simpa using hδ) r hr hrr
    simpa [B] using this
  set M := Bw * (L / τ * BN * BA)
  have hM0 : 0 ≤ M := by positivity
  have hbound : ∀ z ∈ ch.U, ‖w z * fderiv ℝ (fun z => cutoff N τ (ch.φ z)) z (pVec b ch W z)‖ ≤
      B.indicator (fun _ => M) z := by
    intro z hzU
    by_cases hzK : z ∈ K
    · by_cases hd : fderiv ℝ (fun z => cutoff N τ (ch.φ z)) z = 0
      · rw [hd, zero_apply, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hM0) z
      · have hle : ‖(N (ch.φ z)).1‖ ≤ 2 * τ := by
          by_contra h
          exact hd (fderiv_cutoff_eq_zero hN hτ hzU (Or.inr (not_le.mp h)))
        have hzB : z ∈ B := by
          refine ⟨hzK, ?_⟩
          show ‖gdens0 ch b z‖ < r
          rw [gdens0_chart b hN hzU, norm_smul, norm_neg]
          have h1 := hBc z hzK
          calc ‖chartDet ch N b z‖ * ‖(N (ch.φ z)).1‖ ≤ Bc * (2 * τ) :=
                mul_le_mul h1 hle (norm_nonneg _) hBc0
            _ < r := by simp only [r, Bc']; nlinarith
        rw [Set.indicator_of_mem hzB, norm_mul, Real.norm_eq_abs]
        calc |w z| * ‖fderiv ℝ (fun z => cutoff N τ (ch.φ z)) z (pVec b ch W z)‖
            ≤ Bw * (L / τ * BN * BA) := by
              refine mul_le_mul (hw1 z hzK) ?_ (norm_nonneg _) hBw
              refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
              refine mul_le_mul ((norm_fderiv_cutoff_le hN hτ hL hzU).trans ?_) (hBA z hzK)
                (norm_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left (hBN z hzK) (by positivity)
          _ = M := rfl
    · rw [hw0 z hzU hzK, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hM0) z
  have hint : Integrable (B.indicator fun _ => M) (μ.restrict ch.U) := by
    have hBfin : μ B < ⊤ := (measure_mono inter_subset_left).trans_lt hK.measure_lt_top
    exact ((integrableOn_const hBfin.ne).integrable_indicator hBm).restrict
  have := norm_integral_le_of_norm_le hint ((ae_restrict_mem ch.isOpen.measurableSet).mono hbound)
  rw [integral_indicator_const M hBm, Real.norm_eq_abs, smul_eq_mul] at this
  refine this.trans ?_
  have hB2 : (μ.restrict ch.U).real B ≤ Cs.toReal * r ^ n := by
    rw [measureReal_def, Measure.restrict_apply hBm]
    have hBU : B ∩ ch.U = B := Set.inter_eq_left.mpr fun z hz => hKU hz.1
    rw [hBU]
    calc (μ B).toReal ≤ (Cs * ENNReal.ofReal (r ^ n)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hCs ENNReal.ofReal_ne_top) hμB
      _ = Cs.toReal * r ^ n := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hpow : τ ^ n = τ * τ ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc (μ.restrict ch.U).real B * M ≤ (Cs.toReal * r ^ n) * M :=
        mul_le_mul_of_nonneg_right hB2 hM0
    _ = Bw * L * BN * BA * Cs.toReal * (3 * Bc') ^ n * τ ^ (n - 1) := by
        simp only [M, r]
        rw [mul_pow, hpow]
        field_simp

lemma aestronglyMeasurable_Hdens (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) (μ : Measure E) :
    AEStronglyMeasurable (Hdens b ch N W) (μ.restrict ch.U) := by
  set R := {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0}
  have hR : IsOpen R := isOpen_reg hN
  have hc : ContinuousOn (Hdens b ch N W) R := fun y hy =>
    (continuousAt_Hdens b hE hW hN hy.1 hy.2).continuousWithinAt
  have h1 : AEStronglyMeasurable (R.indicator (Hdens b ch N W)) μ :=
    (aestronglyMeasurable_indicator_iff hR.measurableSet).mpr (hc.aestronglyMeasurable
      hR.measurableSet)
  refine h1.restrict.congr ?_
  filter_upwards [ae_restrict_mem ch.isOpen.measurableSet] with y hy
  by_cases h : (N (ch.φ y)).1 = 0
  · rw [Set.indicator_of_notMem (fun h' => h'.2 h), Hdens_char b hN hy h]
  · rw [Set.indicator_of_mem (show y ∈ R from ⟨hy, h⟩)]

lemma integrableOn_Hdens (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U) :
    IntegrableOn (Hdens b ch N W) K b.addHaar := by
  obtain ⟨C, hC0, hC⟩ := exists_Hdens_bound b hE hN hW hK hKU
  have hg : IntegrableOn (fun y => C * (1 + ‖gdens0 ch b y‖⁻¹)) K b.addHaar := by
    have h1 := integrableOn_inv_norm_gdens hn hN b (W := 0) contDiff_const hK hKU
    simp only [gdens_zero_eq] at h1
    exact ((integrableOn_const hK.measure_lt_top.ne).add h1).const_mul C
  refine hg.mono' ((aestronglyMeasurable_Hdens b hE hN hW _).mono_set hKU) ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
  rw [Real.norm_eq_abs]
  exact hC y hy

lemma integrableOn_pdot_compact {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ ch.U) : IntegrableOn (pdot ch b W) K b.addHaar := by
  obtain ⟨B, hB0, hB⟩ := exists_nonneg_bound hK ((continuousOn_gdot (ch := ch) b hW).mono hKU)
  refine (integrableOn_const (C := B) hK.measure_lt_top.ne).mono'
    (aestronglyMeasurable_pdot b hK.isClosed.measurableSet hKU _ hW) ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
  rw [Real.norm_eq_abs]
  exact (abs_pdot_le b W y).trans (hB y hy)

lemma Hdens_trans {ch' : C2Chart E S} (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E}
    (hy : y ∈ overlap ch ch') (W : V × ℝ → V × ℝ) :
    Hdens b ch N W y = |LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)| *
      Hdens b ch' N W (trans ch ch' y) := by
  have hx := trans_mem hy
  have hφx := φ_trans hy
  have hG := (gdot_trans b hE hinj' hy (W := (0 : V × ℝ → V × ℝ))
    (by simpa using differentiableAt_const (0 : V × ℝ))
    (by simpa using differentiableAt_const (0 : V × ℝ))).1
  by_cases hreg : (N (ch.φ y)).1 = 0
  · have hreg' : (N (ch'.φ (trans ch ch' y))).1 = 0 := by rw [hφx]; exact hreg
    rw [Hdens_char b hN hy.1 hreg, Hdens_char b hN' hx hreg', mul_zero]
  · have hs : speedC ch N W y = speedC ch' N W (trans ch ch' y) := by
      simp only [speedC, hφx]
    rw [Hdens, Hdens, hG, norm_smul, Real.norm_eq_abs, H0C_trans hE hN hN' hinj' hy hreg, hs]
    ring

/-- Removing the cut-off: dominated convergence as `τ → 0⁺` (the characteristic set is null). -/
lemma tendsto_cut_integral (hV : 0 < Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : IntegrableOn f ch.U μ)
    (hm : ∀ τ > 0, AEStronglyMeasurable (fun y => cutoff N τ (ch.φ y) * f y) (μ.restrict ch.U)) :
    Tendsto (fun τ => ∫ y in ch.U, cutoff N τ (ch.φ y) * f y ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y in ch.U, f y ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖) ?_ ?_ hf.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact hm τ hτ
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (cutoff_mem _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_mem _).2
  · have hnull := addHaar_charSet_eq_zero hV hE hN μ
    have h1 : ∀ᵐ y ∂μ, y ∉ {y | y ∈ ch.U ∧ (N (ch.φ y)).1 = 0} :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem ch.isOpen.measurableSet] with y hy hyU
    have hreg : (N (ch.φ y)).1 ≠ 0 := fun h0 => hy ⟨hyU, h0⟩
    have hpos : 0 < ‖(N (ch.φ y)).1‖ / 2 := by
      have := norm_pos_iff.mpr hreg; positivity
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with τ hτ
    rw [cutoff_eq_one hτ.1 (by linarith [hτ.2]), one_mul]

end ChartCut

/-! ### The first variation of the perimeter -/

namespace HPerimeterData

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c)

/-- **`δP₀[W] = ∫_Σ H₀ φ_W dσ_H`** in chart form (the perimeter part of CKL-JS Proposition 2.7),
`n ≥ 2`, `W ∈ C¹`. -/
theorem deltaP_eq_sum_Hdens (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    σ.deltaP (σ.cbasis h) W = ∑ i ∈ σ.s, ∫ y in (c i).U,
      σ.χ i ((c i).φ y) * Hdens (σ.cbasis h) (c i) N W y ∂(σ.cbasis h).addHaar := by
  classical
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  have hV : 0 < Module.finrank ℂ V := by omega
  set μ := b.addHaar
  obtain ⟨ρ, hρ⟩ := σ.exists_smoothChartPartition
  have hinj : ∀ i ∈ σ.s, InjOn (c i).φ (c i).U := σ.injOn
  have hWd : ∀ i, ∀ y ∈ (c i).U, DifferentiableAt ℝ (W ∘ (c i).φ) y := fun i y hy =>
    (hW.differentiable one_ne_zero _).comp y
      (((c i).contDiff.contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt (by norm_num))
  -- the partition can be changed for `δp` and for `|G| H₀ φ_W`
  have hPI1 : ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * pdot (c i) b W y ∂μ =
      ∑ k ∈ σ.s, ∫ y in (c k).U, ρ k ((c k).φ y) * pdot (c k) b W y ∂μ :=
    integral_partition_eq hE μ σ.isChartPartition hρ.toIsChartPartition hinj
      (fun i _ k hk y hy => pdot_trans b hE (hinj k hk) hy (hWd i y hy.1)
        (hWd k _ (trans_mem hy)))
      (fun i _ K hK hKU => integrableOn_pdot_compact b hW hK hKU)
  have hPI2 : ∑ k ∈ σ.s, ∫ y in (c k).U, ρ k ((c k).φ y) * Hdens b (c k) N W y ∂μ =
      ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * Hdens b (c i) N W y ∂μ :=
    (integral_partition_eq hE μ σ.isChartPartition hρ.toIsChartPartition hinj
      (fun i _ k hk y hy => Hdens_trans b hE (hN.chart i) (hN.chart k) (hinj k hk) hy W)
      (fun i _ K hK hKU => integrableOn_Hdens b hn hE (hN.chart i) hW hK hKU)).symm
  rw [σ.deltaP_eq' hV hN hW, hPI1, ← hPI2]
  -- the cut-off identity, integrated
  set P : ℝ → ℝ := fun τ => ∑ k ∈ σ.s, ∫ y in (c k).U,
    cutoff N τ ((c k).φ y) * (ρ k ((c k).φ y) * pdot (c k) b W y) ∂μ
  set H : ℝ → ℝ := fun τ => ∑ k ∈ σ.s, ∫ y in (c k).U,
    cutoff N τ ((c k).φ y) * (ρ k ((c k).φ y) * Hdens b (c k) N W y) ∂μ
  set Er : ℝ → ℝ := fun τ => ∑ k ∈ σ.s, ∫ y in (c k).U, ρ k ((c k).φ y) *
    fderiv ℝ (fun z => cutoff N τ ((c k).φ z)) y (pVec b (c k) W y) ∂μ
  have hloc : ∀ k ∈ σ.s, ∀ {f : E → ℝ}, ContinuousOn f (c k).U →
      IntegrableOn (fun y => ρ k ((c k).φ y) * f y) (c k).U μ := by
    intro k hk f hf
    have := hρ.integrableOn (μ := μ) hk (F := f)
      (fun K hK hKU => (hf.mono hKU).integrableOn_compact hK) (fun _ => 1) continuous_const
    simpa using this
  have hkey : ∀ τ, 0 < τ → P τ = H τ - Er τ := by
    intro τ hτ
    have hdiv : ∑ k ∈ σ.s, ∫ y in (c k).U,
        ρ k ((c k).φ y) * divB b (cutVec b (c k) N τ W) y ∂μ = 0 := by
      have h1 : ∀ k ∈ σ.s, ∫ y in (c k).U, ρ k ((c k).φ y) * divB b (cutVec b (c k) N τ W) y ∂μ =
          -∫ y in (c k).U, fderiv ℝ (fun y => ρ k ((c k).φ y)) y (cutVec b (c k) N τ W y) ∂μ := by
        intro k hk
        obtain ⟨K, hK, hKU, hK0⟩ := hρ.compact k hk
        exact integral_mul_divB b μ (c k).isOpen hK hKU
          ((hρ.smooth k).comp_contDiffOn ((c k).contDiff.of_le (by norm_num))) hK0
          (contDiffOn_cutVec b (hN.chart k) hτ hW)
      rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, neg_eq_zero]
      exact sum_integral_fderiv_partition_eq_zero hE μ b N hρ hinj
        (fun i _ => (contDiffOn_cutVec b (hN.chart i) hτ hW).continuousOn)
        (fun p => cutoff N τ p • fluxZ N W p)
        fun i _ y hy => fderiv_cutVec b (hN.chart i) hτ hy W
    have hk : ∀ k ∈ σ.s, ∫ y in (c k).U, cutoff N τ ((c k).φ y) * (ρ k ((c k).φ y) *
        pdot (c k) b W y) ∂μ =
        ∫ y in (c k).U, cutoff N τ ((c k).φ y) * (ρ k ((c k).φ y) * Hdens b (c k) N W y) ∂μ +
          ∫ y in (c k).U, ρ k ((c k).φ y) * divB b (cutVec b (c k) N τ W) y ∂μ -
          ∫ y in (c k).U, ρ k ((c k).φ y) *
            fderiv ℝ (fun z => cutoff N τ ((c k).φ z)) y (pVec b (c k) W y) ∂μ := by
      intro k hk
      have hN' := hN.chart k
      have i1 := hloc k hk (continuousOn_cut_Hdens b hE hN' hτ hW)
      have i2 := hloc k hk (continuousOn_divB_cutVec b hN' hτ hW)
      have i3 := hloc k hk (continuousOn_dcut_pVec b hN' hτ hW)
      rw [← integral_add, ← integral_sub]
      · refine setIntegral_congr_fun (c k).isOpen.measurableSet fun y hy => ?_
        have := cut_identity b hE hN' hτ hW hy
        linear_combination ρ k ((c k).φ y) * this
      · exact (i1.congr_fun (fun y _ => by ring) (c k).isOpen.measurableSet).add i2
      · exact i3
      · exact i1.congr_fun (fun y _ => by ring) (c k).isOpen.measurableSet
      · exact i2
    simp only [P, H, Er]
    rw [Finset.sum_congr rfl hk, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiv, add_zero]
  -- the limits `τ → 0⁺`
  have hPlim : Tendsto P (𝓝[>] 0) (𝓝 (∑ k ∈ σ.s, ∫ y in (c k).U,
      ρ k ((c k).φ y) * pdot (c k) b W y ∂μ)) := by
    refine tendsto_finsetSum _ fun k hk => ?_
    obtain ⟨K, hK, hKU, hK0⟩ := hρ.compact k hk
    refine tendsto_cut_integral hV hE (hN.chart k) μ ?_ fun τ hτ => ?_
    · have := hρ.integrableOn hk (fun K hK hKU => integrableOn_pdot_compact b hW hK hKU)
        (fun _ => 1) continuous_const
      simpa using this
    · have hc := ((hρ.cont k).comp_continuousOn (c k).contDiff.continuousOn).mul
        (continuousOn_cut_pdot b (hN.chart k) hτ hW)
      refine (hc.aestronglyMeasurable (c k).isOpen.measurableSet).congr ?_
      exact Filter.Eventually.of_forall fun y => by
        simp only [Pi.mul_apply, Function.comp_apply]; ring
  have hHlim : Tendsto H (𝓝[>] 0) (𝓝 (∑ k ∈ σ.s, ∫ y in (c k).U,
      ρ k ((c k).φ y) * Hdens b (c k) N W y ∂μ)) := by
    refine tendsto_finsetSum _ fun k hk => ?_
    refine tendsto_cut_integral hV hE (hN.chart k) μ ?_ fun τ hτ => ?_
    · have := hρ.integrableOn hk (fun K hK hKU => integrableOn_Hdens b hn hE (hN.chart k) hW hK hKU)
        (fun _ => 1) continuous_const
      simpa using this
    · have hc := ((hρ.cont k).comp_continuousOn (c k).contDiff.continuousOn).mul
        (continuousOn_cut_Hdens b hE (hN.chart k) hτ hW)
      refine (hc.aestronglyMeasurable (c k).isOpen.measurableSet).congr ?_
      exact Filter.Eventually.of_forall fun y => by
        simp only [Pi.mul_apply, Function.comp_apply]; ring
  have hElim : Tendsto Er (𝓝[>] 0) (𝓝 0) := by
    suffices h : Tendsto Er (𝓝[>] 0) (𝓝 (∑ k ∈ σ.s, (0 : ℝ))) by simpa using h
    refine tendsto_finsetSum _ fun k hk => ?_
    obtain ⟨K, hK, hKU, hK0⟩ := hρ.compact k hk
    obtain ⟨Bw, hBw0, hBw⟩ := exists_nonneg_bound hK
      (((hρ.cont k).comp_continuousOn (c k).contDiff.continuousOn).mono hKU)
    obtain ⟨C, τ₀, hτ₀, hC⟩ := cut_error_bound b hn (hN.chart k) hW hK hKU hBw0
      (fun z hz => by simpa [Real.norm_eq_abs] using hBw z hz) hK0
    have hpow : Tendsto (fun τ : ℝ => C * τ ^ (Module.finrank ℂ V - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun τ : ℝ => C * τ ^ (Module.finrank ℂ V - 1)) :=
        continuous_const.mul (continuous_pow _)
      have h1 := (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have h0 : Module.finrank ℂ V - 1 ≠ 0 := by omega
      simpa [zero_pow h0] using h1
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [Ioo_mem_nhdsGT hτ₀] with τ hτ
    rw [Real.norm_eq_abs]
    exact hC τ hτ.1 hτ.2
  -- conclusion
  have hlim2 : Tendsto P (𝓝[>] 0) (𝓝 (∑ k ∈ σ.s, ∫ y in (c k).U,
      ρ k ((c k).φ y) * Hdens b (c k) N W y ∂μ - 0)) := by
    refine (hHlim.sub hElim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hkey τ hτ).symm
  rw [sub_zero] at hlim2
  exact tendsto_nhds_unique hPlim hlim2

/-- The density `|G| φ_W` is locally integrable (it is `|c| g₁(N, W)` off the null characteristic
set). -/
lemma integrableOn_norm_cofG_speed (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {i : ι} (hi : i ∈ σ.s) :
    IntegrableOn (fun y => σ.χ i ((c i).φ y) * (‖cofG (σ.cbasis h) (c i).φ y‖ *
      speedC (c i) N W y)) (c i).U (σ.cbasis h).addHaar := by
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  have h1 := σ.isChartPartition.integrableOn (μ := b.addHaar) hi (F := fluxDens b (c i) N W)
    (fun K hK hKU => ((continuousOn_fluxDens b (hN.chart i) hW).mono hKU).integrableOn_compact hK)
    (fun _ => 1) continuous_const
  refine (h1.congr_fun_ae ?_)
  have hnull := addHaar_charSet_eq_zero hV hE (hN.chart i) b.addHaar
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hnull),
    ae_restrict_mem (c i).isOpen.measurableSet] with y hy hyU
  have hreg : (N ((c i).φ y)).1 ≠ 0 := fun h0 => hy ⟨hyU, h0⟩
  rw [fluxDens_eq b (hN.chart i) W hyU hreg, one_mul]

/-- **CKL-JS Proposition 2.7**: for every `C¹` field `W` and every `h`,
`δ𝓕_h[W] = δP₀[W] − h δV[W] = ∫_Σ (H₀ − h) φ_W dσ_H`, the integral converging absolutely
(`n ≥ 2`; the chart functionals in the basis `σ.cbasis`, with the unit normal `N` of the atlas). -/
theorem firstVariation (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) : σ.FirstVariation (σ.cbasis h) N := by
  intro W hW hh
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  have hV : 0 < Module.finrank ℂ V := by omega
  have hμ : σ.basis.addHaar = b.addHaar := by
    simp only [b, HPerimeterData.cbasis, Module.Basis.addHaar_reindex]
  have hw : ∀ i, ∀ y ∈ (c i).U, σ.weight N i y = σ.χ i ((c i).φ y) * ‖gdens0 (c i) b y‖ := by
    intro i y hy
    rw [weight, ← sigmaHDensity_reindex (c i) N σ.basis (finCongr h), ← norm_cofG_chart (hN.chart i)
      _ hy, ← gdens0_eq_cofG _ hy]
    rfl
  have hHd : ∀ i ∈ σ.s, IntegrableOn (fun y => σ.χ i ((c i).φ y) * Hdens b (c i) N W y) (c i).U
      b.addHaar := fun i hi => by
    have := σ.isChartPartition.integrableOn (μ := b.addHaar) hi
      (fun K hK hKU => integrableOn_Hdens b hn hE (hN.chart i) hW hK hKU) (fun _ => 1)
      continuous_const
    simpa using this
  have hsp : ∀ i ∈ σ.s, IntegrableOn (fun y => σ.χ i ((c i).φ y) * (‖gdens0 (c i) b y‖ *
      speedC (c i) N W y)) (c i).U b.addHaar := fun i hi =>
    (σ.integrableOn_norm_cofG_speed hV h hN hW hi).congr_fun (fun y hy => by
      rw [gdens0_eq_cofG _ hy]) (c i).isOpen.measurableSet
  have hpt : ∀ i, ∀ y ∈ (c i).U, σ.weight N i y * ((H0C (c i) N y - hh) * speedC (c i) N W y) =
      σ.χ i ((c i).φ y) * Hdens b (c i) N W y -
        hh * (σ.χ i ((c i).φ y) * (‖gdens0 (c i) b y‖ * speedC (c i) N W y)) := by
    intro i y hy
    rw [hw i y hy, Hdens]; ring
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [hμ]
    exact ((hHd i hi).sub ((hsp i hi).const_mul hh)).congr_fun (fun y hy => (hpt i y hy).symm)
      (c i).isOpen.measurableSet
  · rw [σ.deltaV_eq_integral_speed hV h hN hW, σ.deltaP_eq_sum_Hdens hn h hN hW,
      σ.integral_eq_cbasis hV h hN, HPerimeterData.integral, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hμ, ← integral_const_mul, ← integral_sub (hHd i hi)]
    · refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
      rw [hpt i y hy, gdens0_eq_cofG _ hy]
    · exact ((σ.integrableOn_norm_cofG_speed hV h hN hW hi).const_mul hh)

end HPerimeterData

end PansuC2

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : Set (V × ℝ)}

attribute [local instance] InnerProductSpace.complexToReal

/-- **CKL-RIG Theorem 1.1 with genuine volume-preserving stability**: as
`C2_rigidity_of_VPStable`, with CKL-JS Proposition 2.7 now proved (`HPerimeterData.firstVariation`)
instead of assumed. Remaining inputs: the data `X_F`, `δV[X_F] = I_F`,
`Hess(X_F,X_F) = ∫F·LF`, Step 2, CKL-RIG Proposition 4.4 and the finiteness fields. -/
theorem C2_rigidity_of_VPStable' (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S) (c : ι → C2Chart E S)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq hE)) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq hE)) N id)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)))
    (XF : c1Fields V) (dV_XF : σ.deltaV (σ.cbasis (finrank_E_eq hE)) N XF.1 = σ.IF N)
    (IFLF : ℝ)
    (hess_XF : σ.hessF (σ.cbasis (finrank_E_eq hE)) N (2 * (Module.finrank ℂ V : ℝ)) XF.1 XF.1 = IFLF)
    (step2 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)) →
      IFLF = -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N)
    (flux : 2 * (Module.finrank ℂ V : ℝ) * σ.IF N =
      (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N - σ.beta N)
    (int_one : σ.Integrable N fun _ _ => 1)
    (int_F : σ.Integrable N fun i y => FC (c i) N y)
    (int_beta : σ.Integrable N fun i y => ZuC (c i) N y + 1)
    (int_energy : σ.Integrable N fun i y => centreEnergyC (c i) N y)
    (int_Eu : σ.Integrable N fun i y => EuSqC (c i) N y) :
    ∃ a : Heis V, S = modelSet a ∧ ∀ p ∈ S, IsOutwardNormalAt a p (N p) :=
  C2_rigidity_of_VPStable hn hE hS c hN σ hst h0 (σ.firstVariation hn (finrank_E_eq hE) hN) hH0 XF
    dV_XF IFLF hess_XF step2 flux int_one int_F int_beta int_energy int_Eu

end PansuC2
