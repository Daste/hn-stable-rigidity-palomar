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

**Jacobi spectrum** (namespace `JacobiSpectrum`; CKL-JS Theorem 1.3): `countBelow_eq` (spectrum of
the Friedrichs Jacobi operator of the unit Pansu sphere with multiplicities, through its counting
function, see `countBelow`), `countBelow_zero` (index one), `exists_countBelow_pos` (nullity
`2n + 1`). Not formalized: the kernel as normal speeds of translations, and CKL-JS Corollary 1.2.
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
`P''(0) ≥ 0` along every volume-preserving variation (the regularity part of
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
mean curvature in `stable_rigidity_radius`, through `h = (2n+1) P_H(Σ)/((2n+2)|Ω|)` of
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

namespace JacobiSpectrum
open Real

/-- `ℂⁿ`. -/
abbrev V (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- The meridian interval `I = (−π/2, π/2)`. -/
def I : Set ℝ := Ioo (-(π / 2)) (π / 2)

/-- The unit sphere `S^{2n−1} ⊂ ℂⁿ`. -/
abbrev Sph (n : ℕ) : Type := Metric.sphere (0 : V n) 1

/-- The round measure `dω` on `S^{2n−1}` (surface measure, `toSphere` of Lebesgue measure; the
counting function does not depend on the normalization). -/
noncomputable def sphereMeasure (n : ℕ) : Measure (Sph n) := (volume : Measure (V n)).toSphere

/-- `du dω` on `I × S^{2n−1}`. -/
noncomputable def μ (n : ℕ) : Measure (ℝ × Sph n) := (volume.restrict I).prod (sphereMeasure n)

variable {n : ℕ}

/-- Test functions: smooth on `ℝ × ℂⁿ` and vanishing for `|u| ≥ a`, some `a < π/2`. Their
restrictions to `I × S^{2n−1}` are exactly `C_c^∞(I × S^{2n−1})`. -/
def IsTest (φ : ℝ × V n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∃ a < π / 2, ∀ u ζ, a ≤ |u| → φ (u, ζ) = 0

/-- `∂_u φ`. -/
noncomputable def du (φ : ℝ × V n → ℝ) (p : ℝ × V n) : ℝ := fderiv ℝ φ p (1, 0)

/-- The contact distribution `ξ_ζ = {w : ⟨w, ζ⟩_ℂ = 0}` of `S^{2n−1}` at `ζ`, as a real subspace. -/
noncomputable def ξ (ζ : V n) : Submodule ℝ (V n) := ((ℂ ∙ ζ)ᗮ).restrictScalars ℝ

/-- `|∇_b φ|` at `(u, ζ)`: the norm of the derivative of `φ(u, ·)` on `ξ_ζ`. -/
noncomputable def gradbNorm (φ : ℝ × V n → ℝ) (p : ℝ × V n) : ℝ :=
  ‖(fderiv ℝ φ p).comp ((ContinuousLinearMap.inr ℝ ℝ (V n)).comp (ξ p.2).subtypeL)‖

/-- The Jacobi form CKL-JS (3.6), `Q[φ] = ∫∫ cos^{2n}u (∂_uφ)² + cos^{2n−2}u (|∇_bφ|² − (2n−2)φ²)`. -/
noncomputable def jacobiForm (n : ℕ) (φ : ℝ × V n → ℝ) : ℝ :=
  ∫ p, cos p.1 ^ (2 * n) * du φ (p.1, p.2) ^ 2 +
    cos p.1 ^ (2 * n - 2) * (gradbNorm φ (p.1, p.2) ^ 2 - (2 * n - 2) * φ (p.1, p.2) ^ 2) ∂μ n

/-- `‖φ‖²_X = ∫ φ² dσ_H`. -/
noncomputable def normSqX (n : ℕ) (φ : ℝ × V n → ℝ) : ℝ :=
  ∫ p, cos p.1 ^ (2 * n) * φ (p.1, p.2) ^ 2 ∂μ n

/-- The counting function: the supremum of the dimensions of finite-dimensional spaces of test
functions on which `Q − s‖·‖²_X` is negative definite (= number of eigenvalues `< s` of the
Friedrichs Jacobi operator, with multiplicity). -/
noncomputable def countBelow (n : ℕ) (s : ℝ) : ℕ∞ :=
  ⨆ (F : Submodule ℝ (ℝ × V n → ℝ)) (_ : FiniteDimensional ℝ F) (_ : ∀ φ ∈ F, IsTest φ)
    (_ : ∀ φ ∈ F, φ ≠ 0 → jacobiForm n φ < s * normSqX n φ), (Module.finrank ℝ F : ℕ∞)

/-- `Λ_{d,m} = d(d + 2n − 2) − m²`. -/
def bigΛ (n d m : ℕ) : ℝ := d * (d + 2 * n - 2) - m ^ 2

/-- `ϱ(Λ) = (1 + √(1 + 4((n − 1)(n − 2) + Λ)))/2`. -/
noncomputable def ϱ (n : ℕ) (L : ℝ) : ℝ := (1 + √(1 + 4 * ((n - 1) * (n - 2) + L))) / 2

/-- `µ_{d,m,k} = (ϱ_{d,m} + k)² − n²`. -/
noncomputable def eig (n d m k : ℕ) : ℝ := (ϱ n (bigΛ n d m) + k) ^ 2 - n ^ 2

/-- `M_{d,m} = dim_ℝ H_{d,m}` (CKL-JS Proposition 4.2), `a = (d+m)/2`, `b = (d−m)/2`. -/
def mult (n d m : ℕ) : ℕ :=
  let a := (d + m) / 2
  let b := (d - m) / 2
  (if m = 0 then 1 else 2) *
    (Nat.choose (n + a - 1) a * Nat.choose (n + b - 1) b -
      if a = 0 ∨ b = 0 then 0 else Nat.choose (n + a - 2) (a - 1) * Nat.choose (n + b - 2) (b - 1))

/-- The index set of the eigenbasis `φ_{d,m,k,ℓ}`: `0 ≤ m ≤ d`, `d − m` even, `ℓ < M_{d,m}`. -/
def IsIndex (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  q.2.1 ≤ q.1 ∧ Even (q.1 - q.2.1) ∧ q.2.2.2 < mult n q.1 q.2.1

/-- **Jacobi spectrum of the unit Pansu sphere** (CKL-JS Theorem 1.3, with the multiplicities (6.3)).
For `n ≥ 2` and `s ∈ ℝ`, the number of eigenvalues `< s` (with multiplicity) of the Friedrichs Jacobi
operator `L` is the number of `(d, m, k, ℓ)` with `m ≤ d`, `d − m` even, `ℓ < M_{d,m}`,
`(ϱ_{d,m} + k)² − n² < s`. Equivalently (Glazman lemma; `C_c^∞` is a form core, CKL-JS Prop. 4.3):
`L` has compact resolvent and `Spec(L) = {(ϱ_{d,m} + k)² − n²}`, the eigenvalue `µ` having
multiplicity `Σ_{µ_{d,m,k} = µ} M_{d,m}`. -/
theorem countBelow_eq {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    countBelow n s = {q : ℕ × ℕ × ℕ × ℕ | IsIndex n q ∧ eig n q.1 q.2.1 q.2.2.1 < s}.encard := by
  sorry

/-- **Morse index one** (CKL-JS Theorem 1.3): for `n ≥ 2` exactly one negative eigenvalue. -/
theorem countBelow_zero {n : ℕ} (hn : 2 ≤ n) : countBelow n 0 = 1 := by
  sorry

/-- **Nullity `2n + 1`** (CKL-JS Theorem 1.3): for `n ≥ 2`, `N(δ) = 1 + (2n + 1)` for all small `δ > 0`. -/
theorem exists_countBelow_pos {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε > 0, ∀ δ ∈ Set.Ioc 0 ε, countBelow n δ = 2 * n + 2 := by
  sorry

end JacobiSpectrum
