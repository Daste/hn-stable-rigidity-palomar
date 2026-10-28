module

public import Mathlib

@[expose] public section

/-!
# Statement surface: stable rigidity in the Heisenberg groups (CKL-RIG)

Source: W.-C. Chen, W.-T. Kao, C.-K. Lien, *Stable rigidity in the Heisenberg groups*,
arXiv:2610.03900 (CKL-RIG), Theorem 1.1 ("Stability rigidity"), with the second-variation framework of
the companion paper arXiv:2610.03899 (CKL-JS, §2).

The definitions below use only Mathlib notions: `ℍⁿ = ℂⁿ × ℝ` with Lebesgue measure `dz dt`, the
De Giorgi horizontal perimeter, `C²` boundaries as local sublevel sets, and smooth exactly
volume-preserving variations.

**Advertised.** `pansuSphere_eq` (sanity check: the unit Pansu sphere as a set), `stable_rigidity`
(CKL-RIG Theorem 1.1, direction (ii) ⇒ (i): a stable `C²` boundary is a Pansu sphere up to left
translation and Heisenberg dilation), `stable_rigidity_radius` (the same with the radius
`2n(2n+2)|Ω|/((2n+1)P_H(Ω))`), `pansu_stable` (CKL-RIG Theorem 1.1, direction (i) ⇒ (ii), with CKL-JS
Cor. 1.4, stated for the bounded side: every left translate `a · δ_r(𝔅)` of a Heisenberg dilate of
the unit Pansu ball is open, bounded, nonempty, has `C²` boundary and is volume-preserving stable),
and `isVolumePreservingStable_iff` (the differentiability conjuncts of `IsVolumePreservingStable`
are automatic for bounded open sets with `C²` boundary), `eq_transDil_pansuBall_of_frontier`
(separation: a bounded nonempty open `Ω` with `∂Ω = a · δ_r(𝒮)` is `a · δ_r(𝔅)`), and
`stable_iff_pansu` (CKL-RIG Theorem 1.1, (i) ⇔ (ii): for `n ≥ 2` and a bounded nonempty open `Ω` with
`C²` boundary, `Ω` is volume-preserving stable iff `∂Ω = a · δ_r(𝒮)` for some `a`, `r > 0`).

Not formalized: the equivalence (ii) ⇔ (iii) (stationary with index one), and the mean-curvature
part `H_Σ = h` of the addendum.
-/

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
are automatic, and this is proved in Lean: by `isVolumePreservingStable_iff`, for `n ≥ 2` and a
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

/-- **Sanity check of the definition** `pansuSphere` (defined as a frontier): the unit Pansu sphere
`𝒮 = ∂{|z| < 1, |t| < h_P(|z|)}` (CKL-RIG §2.1) is the set `{(z,t) : |z| ≤ 1, |t| = h_P(|z|)}`, the
two caps `t = ±h_P(|z|)` meeting at the equator `|z| = 1`. Not a result of the source. -/
theorem pansuSphere_eq (n : ℕ) :
    pansuSphere n = {p : Heis n | ‖p.1‖ ≤ 1 ∧ |p.2| = pansuProfile ‖p.1‖} := by
  sorry

/-- **Stability rigidity** (CKL-RIG, Theorem 1.1, direction (ii) ⇒ (i)). Let `n ≥ 2` and let
`Ω ⊆ ℍⁿ` be a bounded nonempty open set with `C²` boundary `Σ = ∂Ω`. If `Σ` is volume-preserving
stable (for the horizontal perimeter, along smooth ambient variations preserving the enclosed
volume), then `Σ` is a left translate of a Heisenberg dilation of the unit Pansu sphere:
`∂Ω = a · δ_r(𝒮)` for some `a ∈ ℍⁿ` and `r > 0`.

Not formalized: the addendum of the theorem ("`H_Σ = h > 0` on `Σ*` and the sphere has radius
`2n/h`"), which involves the horizontal mean curvature, not defined here. The radius is stated without
mean curvature in `stable_rigidity_radius`, through `h = (2n+1) P_H(Σ)/((2n+2)|Ω|)` of CKL-RIG
CKL-RIG Lemma 3.1. -/
theorem stable_rigidity {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω)
    (hst : IsVolumePreservingStable Ω) :
    ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n := by
  sorry

/-- **Stability rigidity with the radius** (CKL-RIG, Theorem 1.1, (ii) ⇒ (i), with the radius of its
addendum). Under the hypotheses of `stable_rigidity`, `∂Ω = a · δ_r(𝒮)` with
`r = 2n(2n+2)|Ω| / ((2n+1) P_H(Ω))`. This is the source's radius `2n/h` with the multiplier
`h = (2n+1) P_H(Σ)/((2n+2)|Ω|)` of CKL-RIG Lemma 3.1 (`P_H(Σ)` is the horizontal
perimeter of `Ω`); the identification `h = H_Σ` of the addendum is not formalized. Consistency with
the unit sphere (`r = 1`): `P_H(𝔅)/|𝔅| = 2n(2n+2)/(2n+1)` for the unit Pansu ball `𝔅`, i.e.
`h = 2n`. -/
theorem stable_rigidity_radius {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω)
    (hst : IsVolumePreservingStable Ω) :
    ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n ∧
      r = 2 * n * (2 * n + 2) * (volume Ω).toReal /
        ((2 * n + 1) * (horizontalPerimeter Ω).toReal) := by
  sorry

/-- **Translate-dilates of the Pansu ball are stable** (CKL-RIG, Theorem 1.1, direction
(i) ⇒ (ii), for the bounded side; CKL-JS Cor. 1.4). Let `n ≥ 2`, `a ∈ ℍⁿ`, `r > 0`, and let
`B = a · δ_r(𝔅)` be the left translate of the Heisenberg dilate of the unit Pansu ball `𝔅`. Then `B`
is open, bounded, nonempty, has `C²` boundary, and is volume-preserving stable: along every smooth
variation preserving its volume, `τ ↦ P_H(Ψ_τ B)` is twice differentiable at `0` with vanishing
first and nonnegative second derivative. In particular all hypotheses of `stable_rigidity` are
jointly satisfiable.

This is stated for the open set `a · δ_r(𝔅)`; an arbitrary bounded nonempty open `Ω` with
`∂Ω = a · δ_r(𝒮)` is that set by `eq_transDil_pansuBall_of_frontier`, and the two directions are
combined in `stable_iff_pansu`. -/
theorem pansu_stable {n : ℕ} (hn : 2 ≤ n) (a : Heis n) {r : ℝ} (hr : 0 < r) :
    IsOpen ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      Bornology.IsBounded ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      ((fun q => heisMul a (heisDil r q)) '' pansuBall n).Nonempty ∧
      HasC2Boundary ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      IsVolumePreservingStable ((fun q => heisMul a (heisDil r q)) '' pansuBall n) := by
  sorry

/-- **The differentiability conjuncts of `IsVolumePreservingStable` are automatic** (regularity
part of CKL-JS Theorem 1.1 (i) and Proposition 2.6, for smooth families). For `n ≥ 2` and a bounded open `Ω` with `C²`
boundary, `Ω` is volume-preserving stable iff along every volume-preserving variation the first
derivative of `τ ↦ P_H(Ψ_τ Ω)` at `0` vanishes and the second is nonnegative. -/
theorem isVolumePreservingStable_iff {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC2 : HasC2Boundary Ω) :
    IsVolumePreservingStable Ω ↔ ∀ Ψ, IsVolumePreservingVariation Ω Ψ →
      deriv (perimeterAlong Ω Ψ) 0 = 0 ∧ 0 ≤ deriv (deriv (perimeterAlong Ω Ψ)) 0 := by
  sorry

/-- **Separation by the Pansu sphere** (used implicitly in CKL-RIG Theorem 1.1, where `Σ = ∂Ω` and
the Pansu sphere bounds the Pansu ball). Let `Ω ⊆ ℍⁿ` be a bounded nonempty open set, `a ∈ ℍⁿ`,
`r > 0`. If `∂Ω = a · δ_r(𝒮)`, then `Ω = a · δ_r(𝔅)`. Not a result of the source. -/
theorem eq_transDil_pansuBall_of_frontier {n : ℕ} {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (a : Heis n) {r : ℝ} (hr : 0 < r)
    (hfr : frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n) :
    Ω = (fun q => heisMul a (heisDil r q)) '' pansuBall n := by
  sorry

/-- **Stable rigidity, (i) ⇔ (ii)** (CKL-RIG, Theorem 1.1, equivalence of (i) and (ii)). Let `n ≥ 2`
and let `Ω ⊆ ℍⁿ` be a bounded nonempty open set with `C²` boundary. Then `Ω` is volume-preserving
stable iff `∂Ω` is a left translate of a Heisenberg dilate of the unit Pansu sphere:
`∂Ω = a · δ_r(𝒮)` for some `a ∈ ℍⁿ` and `r > 0`. -/
theorem stable_iff_pansu {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω) :
    IsVolumePreservingStable Ω ↔ ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n := by
  sorry

end StableRigidity
