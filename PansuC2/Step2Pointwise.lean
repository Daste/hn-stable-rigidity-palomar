/-
Pointwise chart identities for CKL-RIG Theorem 4.1 Step 2.

With `u` the tilt, `α = tan u`, `c = cos u`, `ω = dF/dα = u + sin u cos u` (`dFFn`), `G₁(α) = u cos²u`
(`G1`), `Y = (E_𝔖 − (H₀ − 2n)Id)Z` and `⟨Y, ∇f⟩ = codazziPair f`:

* `jacDens_alpha_G1` (the test of CKL-RIG Proposition 3.3 with `u cos²u ψ`):
  `⟨∇α, ∇(u cos²u ψ)⟩ − q α u cos²u ψ = u⟨∇u, ∇ψ⟩ + ψ((1 − 2uα)|∇u|² − q u α cos²u)`;
* `codazziPair_omega_mul` (the test of CKL-RIG Lemma 4.2 with `ωψ`):
  `⟨Y, ∇(ωψ)⟩ = ω⟨Y, ∇ψ⟩ + 2cos²u ψ ⟨Y, ∇u⟩`;
* `step2_density` (the Step-2 algebra, with `centreEnergyC_eq`): if `H₀ = 2n`,
  `F LF + 𝔢 + |∇u|² + 2n = (1 − 2uα)|∇u|² − q u α cos²u + 2cos²u ⟨Y, ∇u⟩`.

Together: `F LF + 𝔢 + |∇u|² + 2n = div^H_Σ(Y_ω + u∇u)` weakly (`Y_ω = ωY`), which is
CKL-RIG Proposition 3.3 + CKL-RIG Proposition 4.3 at `H₀ = 2n`.
-/
module

public import PansuC2.WeakCodazzi
public import PansuC2.CentreEnergyChart
public import PansuC2.WeakLF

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

/-- The tilt `u = arcsin N_T` as an ambient function. -/
def uFn (N : V × ℝ → V × ℝ) (p : V × ℝ) : ℝ := tiltOf (N p)

/-- `G₁(α) = arctan α/(1 + α²)` (`= u cos²u` for `α = tan u`). -/
def G1 (a : ℝ) : ℝ := Real.arctan a / (1 + a ^ 2)

/-- `G₁'(α) = (1 − 2α arctan α)/(1 + α²)²`. -/
def dG1 (a : ℝ) : ℝ := (1 - 2 * a * Real.arctan a) / (1 + a ^ 2) ^ 2

lemma hasDerivAt_G1 (a : ℝ) : HasDerivAt G1 (dG1 a) a := by
  have h1 := Real.hasDerivAt_arctan a
  have hd : HasDerivAt (fun a : ℝ => 1 + a ^ 2) (2 * a) a := by
    simpa using ((hasDerivAt_id a).pow 2).const_add 1
  have h := h1.div hd (by positivity)
  refine HasDerivAt.congr_deriv h ?_
  simp only [dG1]
  have : (0 : ℝ) < 1 + a ^ 2 := by positivity
  field_simp

lemma contDiff_G1 : ContDiff ℝ 1 G1 := by
  unfold G1
  exact Real.contDiff_arctan.div (contDiff_const.add (contDiff_id.pow 2)) fun x => by positivity

lemma deriv_G1 (a : ℝ) : deriv G1 a = dG1 a := (hasDerivAt_G1 a).deriv

section Pointwise

variable [FiniteDimensional ℝ E] {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}

lemma uFn_comp (ch : C2Chart E S) (y : E) : uFn N (ch.φ y) = tiltC ch N y := rfl

lemma horDer_uFn (ch : C2Chart E S) (y : E) (X : V) :
    horDer ch (uFn N) y X = uDer ch N y (lift ch y X) := rfl

/-- `⟨∇ψ, ∇α⟩ = sec²u ⟨∇ψ, ∇u⟩`. -/
lemma gradPair_alphaFn_right {ch : C2Chart E S} (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) (ψ : V × ℝ → ℝ) :
    gradPair ch N ψ (alphaFn N) y = (1 / Real.cos (tiltC ch N y) ^ 2) * gradPair ch N ψ (uFn N) y := by
  simp only [gradPair, frameSum, horDer_alphaFn hN hy hreg, horDer_uFn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The test of CKL-RIG Proposition 3.3 with `u cos²u ψ`.** -/
theorem jacDens_alpha_G1 (hN : IsUnitNormal S c N) {i : ι} {y : E} (hy : y ∈ (c i).U)
    (hreg : (N ((c i).φ y)).1 ≠ 0) {ψ : V × ℝ → ℝ}
    (hψ : DifferentiableAt ℝ (fun z => ψ ((c i).φ z)) y) :
    jacDens c N (alphaFn N) (fun p => G1 (alphaFn N p) * ψ p) i y =
      tiltC (c i) N y * gradPair (c i) N (uFn N) ψ y +
        ψ ((c i).φ y) * ((1 - 2 * tiltC (c i) N y * alphaC (c i) N y) * gradUSqC (c i) N y -
          qC (c i) N y * tiltC (c i) N y * alphaC (c i) N y * Real.cos (tiltC (c i) N y) ^ 2) := by
  have hN' := hN.chart i
  have hα : DifferentiableAt ℝ (fun z => alphaFn N ((c i).φ z)) y :=
    (contDiffAt_alphaC hN' hy hreg).differentiableAt one_ne_zero
  have hG : DifferentiableAt ℝ (fun z => G1 (alphaFn N ((c i).φ z))) y :=
    ((contDiff_G1.differentiable one_ne_zero) _).comp y hα
  have hu : |tiltC (c i) N y| < Real.pi / 2 := abs_tiltOf (hN.unit _ ((c i).mapsTo hy)) hreg
  have hc := cos_tiltC_ne_zero hN' hy hreg
  have h1 : gradPair (c i) N (alphaFn N) (fun p => G1 (alphaFn N p) * ψ p) y =
      G1 (alphaFn N ((c i).φ y)) * gradPair (c i) N ψ (alphaFn N) y +
        ψ ((c i).φ y) * (dG1 (alphaFn N ((c i).φ y)) * gradPair (c i) N (alphaFn N) (alphaFn N) y) := by
    rw [gradPair_comm, gradPair_mul_left hG hψ,
      gradPair_comp_left ((contDiff_G1.differentiable one_ne_zero) _) hα, deriv_G1]
  have hj : jacDens c N (alphaFn N) (fun p => G1 (alphaFn N p) * ψ p) i y =
      gradPair (c i) N (alphaFn N) (fun p => G1 (alphaFn N p) * ψ p) y -
        qC (c i) N y * alphaFn N ((c i).φ y) * (G1 (alphaFn N ((c i).φ y)) * ψ ((c i).φ y)) := rfl
  rw [hj, h1, gradPair_alphaFn_self hN' hy hreg, gradPair_alphaFn_right hN' hy hreg,
    gradPair_comm ψ (uFn N)]
  have hαt : alphaFn N ((c i).φ y) = Real.tan (tiltC (c i) N y) := rfl
  have hαC : alphaC (c i) N y = Real.tan (tiltC (c i) N y) := rfl
  have hsec : 1 + Real.tan (tiltC (c i) N y) ^ 2 = 1 / Real.cos (tiltC (c i) N y) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    rw [add_comm, Real.sin_sq_add_cos_sq]
  simp only [hαt, hαC, G1, dG1, arctan_tan' hu, hsec]
  field_simp
  ring

/-- **The test of CKL-RIG Lemma 4.2 with `ωψ`**: `⟨Y, ∇(ωψ)⟩ = ω⟨Y,∇ψ⟩ + 2cos²u ψ⟨Y,∇u⟩`. -/
theorem codazziPair_omega_mul (hN : IsUnitNormal S c N) {i : ι} {y : E} (hy : y ∈ (c i).U)
    (hreg : (N ((c i).φ y)).1 ≠ 0) {ψ : V × ℝ → ℝ}
    (hψ : DifferentiableAt ℝ (fun z => ψ ((c i).φ z)) y) :
    codazziPair (c i) N (fun p => dFFn N p * ψ p) y =
      dFFn N ((c i).φ y) * codazziPair (c i) N ψ y +
        2 * Real.cos (tiltC (c i) N y) ^ 2 * ψ ((c i).φ y) * codazziPair (c i) N (uFn N) y := by
  have hN' := hN.chart i
  have hα : DifferentiableAt ℝ (fun z => alphaFn N ((c i).φ z)) y :=
    (contDiffAt_alphaC hN' hy hreg).differentiableAt one_ne_zero
  have hω : DifferentiableAt ℝ (fun z => dFFn N ((c i).φ z)) y :=
    ((contDiff_dFp.differentiable one_ne_zero) _).comp y hα
  have hu : |tiltC (c i) N y| < Real.pi / 2 := abs_tiltOf (hN.unit _ ((c i).mapsTo hy)) hreg
  have hc := cos_tiltC_ne_zero hN' hy hreg
  have hX : ∀ X, horDer (c i) (fun p => dFFn N p * ψ p) y X =
      dFFn N ((c i).φ y) * horDer (c i) ψ y X +
        ψ ((c i).φ y) * (2 * Real.cos (tiltC (c i) N y) ^ 2 * horDer (c i) (uFn N) y X) := by
    intro X
    rw [horDer_mul hω hψ, show dFFn N = fun p => dFp (alphaFn N p) from rfl,
      horDer_comp ((contDiff_dFp.differentiable one_ne_zero) _) hα, deriv_dFp,
      horDer_alphaFn hN' hy hreg, horDer_uFn]
    have h4 : d2Fp (alphaFn N ((c i).φ y)) = 2 * Real.cos (tiltC (c i) N y) ^ 4 :=
      (F_derivatives hu).2.2.1
    rw [h4]
    field_simp
  simp only [codazziPair, frameSum, hX, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `⟨Y, ∇u⟩ = ⟨𝔖Z, ∇u⟩ − 2Zu` at `H₀ = 2n`. -/
lemma codazziPair_uFn {ch : C2Chart E S} (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    (hH : H0C ch N y = 2 * (Module.finrank ℂ V : ℝ)) :
    codazziPair ch N (uFn N) y =
      frameSum (N (ch.φ y)) (fun X => shapeForm ch N y (I • nuC ch N y) X *
        uDer ch N y (lift ch y X)) - 2 * ZuC ch N y := by
  have hZZ : rip (I • nuC ch N y) (I • nuC ch N y) = 1 := by rw [rip_I_I, rip_nuC_self hreg]
  have hZm : I • nuC ch N y ∈ horSpace (N (ch.φ y)) := mem_horSpace.mpr (I_nuC_mem hreg)
  have hZu : ZuC ch N y = frameSum (N (ch.φ y)) fun X =>
      rip X (I • nuC ch N y) * uDer ch N y (lift ch y X) := by
    rw [ZuC, clm_lift_frame hE hN hy (uDer ch N y) hZm]
    unfold frameSum
    exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul]
  rw [hZu]
  simp only [codazziPair, codazziY, frameSum, hH, hZZ, one_smul, sub_self, zero_mul, sub_zero,
    horDer_uFn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rip_add_left, rip_comm (I • nuC ch N y) (hframe (N (ch.φ y)) a : V)]
  ring

/-- **The Step-2 algebra**: at `H₀ = 2n`,
`F LF + 𝔢 + |∇u|² + 2n = (1 − 2uα)|∇u|² − q u α cos²u + 2cos²u⟨Y, ∇u⟩`. -/
theorem step2_density (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    {ch : C2Chart E S} (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    (hH : H0C ch N y = 2 * (Module.finrank ℂ V : ℝ)) :
    FC ch N y * LFC ch N y + centreEnergyC ch N y + gradUSqC ch N y +
        2 * (Module.finrank ℂ V : ℝ) =
      (1 - 2 * tiltC ch N y * alphaC ch N y) * gradUSqC ch N y -
        qC ch N y * tiltC ch N y * alphaC ch N y * Real.cos (tiltC ch N y) ^ 2 +
        2 * Real.cos (tiltC ch N y) ^ 2 * codazziPair ch N (uFn N) y := by
  rw [centreEnergyC_eq b hE hN hy hreg, codazziPair_uFn hE hN hy hreg hH, hH]
  have hc := cos_tiltC_ne_zero hN hy hreg
  simp only [FC, LFC, qC, ZalphaC, alphaC]
  rw [Real.tan_eq_sin_div_cos]
  have hs : Real.sin (tiltC ch N y) ^ 2 = 1 - Real.cos (tiltC ch N y) ^ 2 := by
    rw [← Real.sin_sq_add_cos_sq (tiltC ch N y)]; ring
  field_simp
  rw [hs]
  ring

end Pointwise

end PansuC2
