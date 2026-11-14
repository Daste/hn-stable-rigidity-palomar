/-
Non-vacuity of the hypotheses of `zero_energy` (CKL-RIG Proposition 2.2): the Euclidean unit sphere
`{|z|² + t² = 1} ⊆ V × ℝ` is a compact connected hypersurface with a `C²` atlas (modelled on `E = V`)
and a `C¹` unit normal in the sense of `IsUnitNormal`.
-/
module

public import PansuC2.ZeroEnergy

@[expose] public section

open Complex Filter Topology Set

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-! ### Charts from left inverses -/

/-- A map with a differentiable left inverse near `y` has injective derivative at `y`. -/
lemma injective_fderiv_of_leftInverse {φ : E → X} {ψ : X → E} {y : E}
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ (φ y))
    (h : ∀ᶠ y' in 𝓝 y, ψ (φ y') = y') : Function.Injective (fderiv ℝ φ y) := by
  have h1 : HasFDerivAt (ψ ∘ φ) ((fderiv ℝ ψ (φ y)).comp (fderiv ℝ φ y)) y :=
    hψ.hasFDerivAt.comp y hφ.hasFDerivAt
  have h2 : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).congr_of_eventuallyEq (by filter_upwards [h] with y' hy' using hy')
  have he := h1.unique h2
  intro a b hab
  have := congrArg (fderiv ℝ ψ (φ y)) hab
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, he] at this
  simpa using this

/-! ### The Euclidean unit sphere in `V × ℝ` -/

end PansuC2
