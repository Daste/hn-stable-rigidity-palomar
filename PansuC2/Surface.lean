/-
Copy of the definitions of `Challenge.lean` (the statement surface), so that the proof development
and `Solution.lean` can refer to them. Must be kept textually identical to `Challenge.lean`
(Comparator checks that the advertised definitions agree).
-/
module

public import Mathlib

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace StableRigidity

/-- The Heisenberg group `ℍⁿ = ℂⁿ × ℝ` as a space: points are pairs `p = (z, t)`. -/
abbrev Heis (n : ℕ) : Type := EuclideanSpace ℂ (Fin n) × ℝ

variable {n : ℕ}

/-- The Hermitian product `⟨z, w⟩ = Σ_j z_j \bar w_j`, linear in the first argument. -/
def herm (z w : EuclideanSpace ℂ (Fin n)) : ℂ := ∑ j, z j * star (w j)

/-- The group law `(z,t)(w,s) = (z + w, t + s + Im⟨z, w⟩)`. -/
def heisMul (p q : Heis n) : Heis n := (p.1 + q.1, p.2 + q.2 + (herm p.1 q.1).im)

/-- The Heisenberg dilation `δ_r(z,t) = (rz, r²t)`. -/
def heisDil (r : ℝ) (p : Heis n) : Heis n := ((r : ℂ) • p.1, r ^ 2 * p.2)

/-- The horizontal vector `Σ_j (a_j X_j + b_j Y_j)` at `p = (z,t)`, where `w = a + ib`,
`X_j = ∂_{x_j} + y_j ∂_t`, `Y_j = ∂_{y_j} − x_j ∂_t`; in coordinates it is `(w, Im⟨z, w⟩)`. -/
def horLift (p : Heis n) (w : EuclideanSpace ℂ (Fin n)) : Heis n := (w, (herm p.1 w).im)

/-- The Euclidean divergence of a vector field on `ℍⁿ ≅ ℝ^{2n+1}`, `div F = tr DF`. -/
noncomputable def divergence (F : Heis n → Heis n) (p : Heis n) : ℝ :=
  LinearMap.trace ℝ (Heis n) (fderiv ℝ F p : Heis n →ₗ[ℝ] Heis n)

/-- Admissible test fields for the horizontal perimeter: `C¹` compactly supported horizontal
fields of horizontal length at most one, encoded by their `ℂⁿ`-components. -/
def IsAdmissibleField (φ : Heis n → EuclideanSpace ℂ (Fin n)) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ p, ‖φ p‖ ≤ 1

/-- The horizontal perimeter (De Giorgi / total variation of `1_E` along `X_j, Y_j`):
`P_H(E) = sup {∫_E div φ dz dt : φ ∈ C¹_c(ℍⁿ; 𝒟), |φ| ≤ 1}`. -/
noncomputable def horizontalPerimeter (E : Set (Heis n)) : ℝ≥0∞ :=
  ⨆ (φ : Heis n → EuclideanSpace ℂ (Fin n)) (_ : IsAdmissibleField φ),
    ENNReal.ofReal (∫ p in E, divergence (fun q => horLift q (φ q)) p)

/-- `Ω` has `C²` boundary: near each boundary point `p`, `Ω = {f < 0}` for a `C²` function `f` with
nonvanishing differential (equivalently, `Ω` lies on one side of a `C²` graph which is its
boundary). -/
def HasC2Boundary (Ω : Set (Heis n)) : Prop :=
  ∀ p ∈ frontier Ω, ∃ W : Set (Heis n), IsOpen W ∧ p ∈ W ∧ ∃ f : Heis n → ℝ,
    ContDiffOn ℝ 2 f W ∧ (∀ q ∈ W, fderiv ℝ f q ≠ 0) ∧ Ω ∩ W = {q ∈ W | f q < 0}

/-- A smooth ambient variation `Ψ_τ` (`Ψ₀ = Id`) preserving the volume of `Ω` exactly for small `τ`. -/
def IsVolumePreservingVariation (Ω : Set (Heis n)) (Ψ : ℝ → Heis n → Heis n) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry Ψ) ∧ Ψ 0 = id ∧ ∀ᶠ τ in 𝓝 0, volume (Ψ τ '' Ω) = volume Ω

/-- `τ ↦ P_H(Ψ_τ(Ω))`. -/
noncomputable def perimeterAlong (Ω : Set (Heis n)) (Ψ : ℝ → Heis n → Heis n) (τ : ℝ) : ℝ :=
  (horizontalPerimeter (Ψ τ '' Ω)).toReal

/-- Volume-preserving stable (CKL-RIG §1, before CKL-RIG Theorem 1.1): along every
volume-preserving variation, `τ ↦ P_H(Ψ_τ Ω)` is twice differentiable at `0` (differentiable near
`0`, with derivative differentiable at `0`), its first derivative at `0` vanishes and its second
derivative at `0` is nonnegative.

The differentiability conjuncts prevent Mathlib's junk value `deriv f 0 = 0` (for a
non-differentiable `f`) from satisfying the condition vacuously. For the sets of the source they
are automatic, and this is proved in Lean: by `isVolumePreservingStable_iff` (proof
`PansuC2.MB.isVolumePreservingStable_iff`), for `n ≥ 2` and a
bounded open `Ω` with `C²` boundary, `IsVolumePreservingStable Ω` is equivalent to `P'(0) = 0` and
`P''(0) ≥ 0` along every volume-preserving variation (the regularity part of CKL-JS
CKL-JS Theorem 1.1 / CKL-JS Proposition 2.6 for smooth families). -/
def IsVolumePreservingStable (Ω : Set (Heis n)) : Prop :=
  ∀ Ψ, IsVolumePreservingVariation Ω Ψ →
    (∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ (perimeterAlong Ω Ψ) τ) ∧
      DifferentiableAt ℝ (deriv (perimeterAlong Ω Ψ)) 0 ∧
      deriv (perimeterAlong Ω Ψ) 0 = 0 ∧ 0 ≤ deriv (deriv (perimeterAlong Ω Ψ)) 0

/-- The cap height `h_P(r) = (arccos r + r √(1 − r²))/2`. -/
noncomputable def pansuProfile (r : ℝ) : ℝ := (Real.arccos r + r * Real.sqrt (1 - r ^ 2)) / 2

/-- The unit Pansu ball `{|z| < 1, |t| < h_P(|z|)}`. -/
def pansuBall (n : ℕ) : Set (Heis n) := {p | ‖p.1‖ < 1 ∧ |p.2| < pansuProfile ‖p.1‖}

/-- The unit Pansu sphere `𝒮 = ∂(unit Pansu ball)`. -/
def pansuSphere (n : ℕ) : Set (Heis n) := frontier (pansuBall n)

end StableRigidity
