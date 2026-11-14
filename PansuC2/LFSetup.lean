/-
The function `F(α)` (`FFn`), the chart function `LF` (`LFC`) and the regularity class of the test
functions used in CKL-RIG Proposition 4.6.
-/
module

public import PansuC2.WeakCalculus

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-- The test speed `F(α) = 1 + α arctan α` as a function on the ambient space (on `Σ_reg`,
`α = tan u` and `F = 1 + u tan u`). -/
def FFn (N : V × ℝ → V × ℝ) (p : V × ℝ) : ℝ := Fp (alphaFn N p)

/-- `F₁ = dF/dα` at `α`. -/
def dFFn (N : V × ℝ → V × ℝ) (p : V × ℝ) : ℝ := dFp (alphaFn N p)

/-- **The Jacobi operator applied to `F`**, `LF = −cos²u q − 2|∇^H_Σ u|²` (CKL-RIG Proposition 3.3), along a chart. -/
def LFC (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) : ℝ :=
  -(Real.cos (tiltC ch N y)) ^ 2 * qC ch N y - 2 * gradUSqC ch N y

lemma contDiff_Fp : ContDiff ℝ 1 Fp := by
  unfold Fp
  exact contDiff_const.add (contDiff_id.mul Real.contDiff_arctan)

lemma contDiff_dFp : ContDiff ℝ 1 dFp := by
  unfold dFp
  refine Real.contDiff_arctan.add (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2))
    fun x => by positivity)

lemma deriv_Fp (α : ℝ) : deriv Fp α = dFp α := (hasDerivAt_Fp α).deriv

lemma deriv_dFp (α : ℝ) : deriv dFp α = d2Fp α := (hasDerivAt_dFp α).deriv

section Pointwise

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma cos_tiltC_ne_zero (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : Real.cos (tiltC ch N y) ≠ 0 := by
  rw [cos_tiltC hN hy]; exact norm_ne_zero_iff.mpr hreg

lemma contDiffAt_alphaC (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ContDiffAt ℝ 1 (fun z => alphaFn N (ch.φ z)) y :=
  (Real.contDiffAt_tan.mpr (cos_tiltC_ne_zero hN hy hreg)).comp y (contDiffAt_tiltC hN hy hreg)

lemma FFn_comp (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    FFn N (ch.φ y) = FC ch N y := by
  rw [FFn, alphaFn, FC, Fp_tan (abs_tiltOf (hN.unit _ (ch.mapsTo hy)) hreg)]
  rfl

/-- `E α = sec²u · E u`. -/
lemma horDer_alphaFn (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    (X : V) : horDer ch (alphaFn N) y X =
      (1 / Real.cos (tiltC ch N y) ^ 2) * uDer ch N y (lift ch y X) := by
  have hc := cos_tiltC_ne_zero hN hy hreg
  have ht : HasFDerivAt (tiltC ch N) (fderiv ℝ (tiltC ch N) y) y :=
    ((contDiffAt_tiltC hN hy hreg).differentiableAt one_ne_zero).hasFDerivAt
  have h := (Real.hasDerivAt_tan hc).comp_hasFDerivAt y ht
  simp only [horDer]
  have e : (fun z => alphaFn N (ch.φ z)) = Real.tan ∘ tiltC ch N := rfl
  rw [e, h.fderiv]
  rfl

/-- `|∇α|² = sec⁴u |∇u|²`. -/
lemma gradPair_alphaFn_self (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    gradPair ch N (alphaFn N) (alphaFn N) y =
      (1 / Real.cos (tiltC ch N y) ^ 2) ^ 2 * gradUSqC ch N y := by
  simp only [gradPair, gradUSqC, frameSum, horDer_alphaFn hN hy hreg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- **The density identity behind CKL-RIG Proposition 3.3**: on `Σ_reg`,
`(⟨∇F,∇ψ⟩ − qFψ) − (⟨∇α,∇(F₁ψ)⟩ − qαF₁ψ) = LF ψ`. -/
theorem jacDens_F_sub {ι : Type*} {c : ι → C2Chart E S} (hN : IsUnitNormal S c N) {i : ι}
    {y : E} (hy : y ∈ (c i).U) (hreg : (N ((c i).φ y)).1 ≠ 0) {ψ : V × ℝ → ℝ}
    (hψ : DifferentiableAt ℝ (fun z => ψ ((c i).φ z)) y) :
    jacDens c N (FFn N) ψ i y - jacDens c N (alphaFn N) (fun p => dFFn N p * ψ p) i y =
      LFC (c i) N y * ψ ((c i).φ y) := by
  have hN' := hN.chart i
  have hα : DifferentiableAt ℝ (fun z => alphaFn N ((c i).φ z)) y :=
    (contDiffAt_alphaC hN' hy hreg).differentiableAt one_ne_zero
  have hdF : DifferentiableAt ℝ (fun z => dFFn N ((c i).φ z)) y :=
    ((contDiff_dFp.differentiable one_ne_zero) _).comp y hα
  have h1 : gradPair (c i) N (FFn N) ψ y =
      dFp (alphaFn N ((c i).φ y)) * gradPair (c i) N (alphaFn N) ψ y := by
    rw [show FFn N = fun p => Fp (alphaFn N p) from rfl,
      gradPair_comp_left ((contDiff_Fp.differentiable one_ne_zero) _) hα, deriv_Fp]
  have h2 : gradPair (c i) N (alphaFn N) (fun p => dFFn N p * ψ p) y =
      dFFn N ((c i).φ y) * gradPair (c i) N (alphaFn N) ψ y +
        ψ ((c i).φ y) * (d2Fp (alphaFn N ((c i).φ y)) *
          gradPair (c i) N (alphaFn N) (alphaFn N) y) := by
    rw [gradPair_comm, gradPair_mul_left hdF hψ, gradPair_comm (alphaFn N) ψ,
      show dFFn N = fun p => dFp (alphaFn N p) from rfl,
      gradPair_comp_left ((contDiff_dFp.differentiable one_ne_zero) _) hα, deriv_dFp]
  have hc := cos_tiltC_ne_zero hN' hy hreg
  have hαt : alphaFn N ((c i).φ y) = Real.tan (tiltC (c i) N y) := rfl
  have hsec : 1 + Real.tan (tiltC (c i) N y) ^ 2 = 1 / Real.cos (tiltC (c i) N y) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    rw [add_comm, Real.sin_sq_add_cos_sq]
  have hj1 : jacDens c N (FFn N) ψ i y = gradPair (c i) N (FFn N) ψ y -
      qC (c i) N y * FFn N ((c i).φ y) * ψ ((c i).φ y) := rfl
  have hj2 : jacDens c N (alphaFn N) (fun p => dFFn N p * ψ p) i y =
      gradPair (c i) N (alphaFn N) (fun p => dFFn N p * ψ p) y -
        qC (c i) N y * alphaFn N ((c i).φ y) * (dFFn N ((c i).φ y) * ψ ((c i).φ y)) := rfl
  rw [hj1, hj2, h1, h2, gradPair_alphaFn_self hN' hy hreg, ← hsec]
  have hcos : Real.cos (tiltC (c i) N y) ^ 2 = 1 / (1 + Real.tan (tiltC (c i) N y) ^ 2) := by
    rw [hsec]; field_simp
  simp only [LFC, FFn, dFFn, hαt, Fp, dFp, d2Fp, hcos]
  set t := Real.tan (tiltC (c i) N y)
  have ht : 0 < 1 + t ^ 2 := by positivity
  field_simp
  ring

end Pointwise

/-! ### Regularity of `F`, `F₁`, test functions -/

section Reg

variable [FiniteDimensional ℝ E] {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}

lemma isRegC1_alphaFn (hN : IsUnitNormal S c N) : IsRegC1 c N (alphaFn N) := fun i y hy =>
  (contDiffAt_alphaC (hN.chart i) hy.1 hy.2).contDiffWithinAt

lemma isRegC1_comp_alphaFn (hN : IsUnitNormal S c N) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    IsRegC1 c N (fun p => G (alphaFn N p)) := fun i y hy =>
  (hG.contDiffAt.comp y (contDiffAt_alphaC (hN.chart i) hy.1 hy.2)).contDiffWithinAt

lemma isRegC1_FFn (hN : IsUnitNormal S c N) : IsRegC1 c N (FFn N) :=
  isRegC1_comp_alphaFn hN contDiff_Fp

/-- `f ψ` is a test function if `f ∈ C¹(Σ_reg)` and `ψ ∈ C¹_c(Σ_reg)`. -/
lemma IsRegTest.mul_left (hN : IsUnitNormal S c N) {f ψ : V × ℝ → ℝ} (hf : IsRegC1 c N f)
    (hψ : IsRegTest c N ψ) : IsRegTest c N (fun p => f p * ψ p) := by
  obtain ⟨τ, hτ, hψ0⟩ := hψ.2
  obtain ⟨τ₀, hτ₀, hψz⟩ := hψ.eventually_zero hN
  refine ⟨fun i y hy => ?_, τ, hτ, fun p hp hle => by simp [hψ0 p hp hle]⟩
  by_cases hlt : ‖(N ((c i).φ y)).1‖ < τ₀
  · refine (contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hψz i y hy hlt] with z hz
    rw [show ψ ((c i).φ z) = 0 from hz, mul_zero]
  · have hreg : (N ((c i).φ y)).1 ≠ 0 := by
      intro h0; apply hlt; rw [h0, norm_zero]; exact hτ₀
    have h1 : ContDiffAt ℝ 1 (fun z => f ((c i).φ z)) y :=
      (hf i).contDiffAt ((isOpen_reg (hN.chart i)).mem_nhds ⟨hy, hreg⟩)
    have h2 : ContDiffAt ℝ 1 (fun z => ψ ((c i).φ z)) y :=
      (hψ.1 i).contDiffAt ((c i).isOpen.mem_nhds hy)
    exact (h1.mul h2).contDiffWithinAt
