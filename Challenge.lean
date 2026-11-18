module

public import Mathlib

@[expose] public section

/-!
# Statement surface: stable rigidity and Jacobi spectrum of the Pansu spheres (CKL-RIG, CKL-JS)

Sources: W.-C. Chen, W.-T. Kao, C.-K. Lien, *Stable rigidity in the Heisenberg groups*,
arXiv:2610.03900 (CKL-RIG), Theorem 1.1; *The Jacobi spectrum and global second variation of Pansu
spheres*, arXiv:2610.03899 (CKL-JS), Theorem 1.3 and the second-variation framework of its §2.
Only Mathlib notions are used: `ℍⁿ = ℂⁿ × ℝ` with Lebesgue measure `dz dt`, the De Giorgi
horizontal perimeter, `C²` boundaries as local sublevel sets, smooth exactly volume-preserving
variations; for the spectrum, integrals of smooth compactly supported functions.

**Main results**, in order (`n ≥ 2`, `Ω ⊆ ℍⁿ` bounded nonempty open with `C²` boundary):
1. `stable_rigidity` (CKL-RIG Thm 1.1, (ii) ⇒ (i)): a volume-preserving stable `∂Ω` is a left
   translate of a dilate of the unit Pansu sphere, `∂Ω = a · δ_r(𝒮)`;
2. `pansu_stable` ((i) ⇒ (ii)) and `stable_iff_pansu` ((i) ⇔ (ii));
3. `countBelow_eq` (CKL-JS Thm 1.3): the Jacobi spectrum of `𝒮` with multiplicities, hence
   `countBelow_zero` (Morse index one) and `exists_countBelow_pos` (nullity `2n + 1`).

**Addenda and checks:** `stable_rigidity_radius` (the radius `2n/h`), `isVolumePreservingStable_iff`
(the differentiability conjuncts of stability are automatic), `eq_transDil_pansuBall_of_frontier`
(separation), `pansuSphere_eq` (sanity check of `pansuSphere`) and, last, the add-on
`isJacobiField_iff`: the kernel of the Jacobi operator consists exactly of the normal speeds of
the Heisenberg translations (CKL-JS Thm 1.3, last sentence).

Not formalized: CKL-RIG Thm 1.1 (iii) (stationary with index one) and `H_Σ = h` in its addendum.

Not on this surface, proved in the development (`PansuC2/Spectrum/Bridge.lean`, not checked by the
comparator): CKL-JS Corollary 1.2 (the Jacobi form is the second variation of `P_H − 2nV` on `𝒮`)
for smooth families whose velocity vanishes near the poles (`hasDerivAt_energyAlong`), and that
`transSpeed` is the normal speed of the left translations by `(τv, τc)` (`isNormalSpeed_transSpeed`).
These link the two halves of this file.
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

The differentiability conjuncts block Mathlib's junk value `deriv f 0 = 0`; for the sets of the
source they are automatic (`isVolumePreservingStable_iff`). -/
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

/-- **Stability rigidity** (CKL-RIG Theorem 1.1, (ii) ⇒ (i)). For `n ≥ 2` and a bounded nonempty
open `Ω ⊆ ℍⁿ` with `C²` boundary, if `Ω` is volume-preserving stable, then `∂Ω = a · δ_r(𝒮)` for some
`a ∈ ℍⁿ`, `r > 0`. -/
theorem stable_rigidity {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω)
    (hst : IsVolumePreservingStable Ω) :
    ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n := by
  sorry

/-- **Pansu balls are stable** (CKL-RIG Theorem 1.1, (i) ⇒ (ii); CKL-JS Cor. 1.4). For `n ≥ 2`,
`a ∈ ℍⁿ`, `r > 0`, the set `a · δ_r(𝔅)` is open, bounded, nonempty, has `C²` boundary (so the
hypotheses of `stable_rigidity` are satisfiable) and is volume-preserving stable. Any `Ω` with
`∂Ω = a · δ_r(𝒮)` is this set (`eq_transDil_pansuBall_of_frontier`). -/
theorem pansu_stable {n : ℕ} (hn : 2 ≤ n) (a : Heis n) {r : ℝ} (hr : 0 < r) :
    IsOpen ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      Bornology.IsBounded ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      ((fun q => heisMul a (heisDil r q)) '' pansuBall n).Nonempty ∧
      HasC2Boundary ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      IsVolumePreservingStable ((fun q => heisMul a (heisDil r q)) '' pansuBall n) := by
  sorry

/-- **Stable rigidity, (i) ⇔ (ii)** (CKL-RIG Theorem 1.1). For `n ≥ 2` and a bounded nonempty open
`Ω` with `C²` boundary: `Ω` is volume-preserving stable iff `∂Ω = a · δ_r(𝒮)` for some `a`, `r > 0`. -/
theorem stable_iff_pansu {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω) :
    IsVolumePreservingStable Ω ↔ ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n := by
  sorry

/-- **The radius** (CKL-RIG Theorem 1.1, addendum). Under the hypotheses of `stable_rigidity`,
`r = 2n(2n+2)|Ω| / ((2n+1) P_H(Ω))`, i.e. `2n/h` with `h = (2n+1)P_H(Σ)/((2n+2)|Ω|)` of
CKL-RIG Lemma 3.1 (`r = 1` for `𝔅`). Not formalized: `H_Σ = h` (no mean curvature here). -/
theorem stable_rigidity_radius {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω)
    (hst : IsVolumePreservingStable Ω) :
    ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n ∧
      r = 2 * n * (2 * n + 2) * (volume Ω).toReal /
        ((2 * n + 1) * (horizontalPerimeter Ω).toReal) := by
  sorry

/-- **The differentiability conjuncts of stability are automatic** (CKL-JS Theorem 1.1 (i),
Proposition 2.6, for smooth families): for `n ≥ 2` and bounded open `Ω` with `C²` boundary, stability
is `P'(0) = 0`, `P''(0) ≥ 0` along every volume-preserving variation. -/
theorem isVolumePreservingStable_iff {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC2 : HasC2Boundary Ω) :
    IsVolumePreservingStable Ω ↔ ∀ Ψ, IsVolumePreservingVariation Ω Ψ →
      deriv (perimeterAlong Ω Ψ) 0 = 0 ∧ 0 ≤ deriv (deriv (perimeterAlong Ω Ψ)) 0 := by
  sorry

/-- **Separation** (implicit in CKL-RIG Theorem 1.1): a bounded nonempty open `Ω` with
`∂Ω = a · δ_r(𝒮)`, `r > 0`, is `a · δ_r(𝔅)`. Not a result of the source. -/
theorem eq_transDil_pansuBall_of_frontier {n : ℕ} {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (a : Heis n) {r : ℝ} (hr : 0 < r)
    (hfr : frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n) :
    Ω = (fun q => heisMul a (heisDil r q)) '' pansuBall n := by
  sorry

/-- **Sanity check** of `pansuSphere` (a frontier): `𝒮 = {|z| ≤ 1, |t| = h_P(|z|)}`, the caps
`t = ±h_P(|z|)` meeting at `|z| = 1` (CKL-RIG §2.1). Not a result of the source. -/
theorem pansuSphere_eq (n : ℕ) :
    pansuSphere n = {p : Heis n | ‖p.1‖ ≤ 1 ∧ |p.2| = pansuProfile ‖p.1‖} := by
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

/-- The eigenvalue counting function `N(s)`: the supremum of `dim F` over finite-dimensional spaces
`F` of test functions with `Q[φ] < s‖φ‖²_X` for `φ ∈ F ∖ 0`. By the Glazman lemma (`C_c^∞` is a form
core of `Q`, CKL-JS Prop. 4.3), `N(s)` is the number of eigenvalues `< s` of the Friedrichs Jacobi
operator `L`, with multiplicity (`⊤` iff the spectrum below `s` is not finitely many eigenvalues of
finite multiplicity). So `N` gives `Spec L` (its jump points), the multiplicities (the jumps), the
Morse index `N(0)` and the nullity `N(0⁺) − N(0)`, without unbounded operators (not in Mathlib). -/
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
For `n ≥ 2` and `s ∈ ℝ`, the number of eigenvalues `< s` of the Friedrichs Jacobi operator `L` is
`#{(d, m, k, ℓ) : m ≤ d, d − m even, ℓ < M_{d,m}, (ϱ_{d,m} + k)² − n² < s}`. Equivalently (Glazman
lemma, CKL-JS Prop. 4.3): `L` has compact resolvent, `Spec(L) = {(ϱ_{d,m} + k)² − n²}`, and `µ` has
multiplicity `Σ_{µ_{d,m,k} = µ} M_{d,m}`. -/
theorem countBelow_eq {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    countBelow n s = {q : ℕ × ℕ × ℕ × ℕ | IsIndex n q ∧ eig n q.1 q.2.1 q.2.2.1 < s}.encard := by
  sorry

/-- **Morse index one** (CKL-JS Theorem 1.3): exactly one negative eigenvalue. -/
theorem countBelow_zero {n : ℕ} (hn : 2 ≤ n) : countBelow n 0 = 1 := by
  sorry

/-- **Nullity `2n + 1`** (CKL-JS Theorem 1.3): `N(δ) = 1 + (2n + 1)` for all small `δ > 0`. -/
theorem exists_countBelow_pos {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε > 0, ∀ δ ∈ Set.Ioc 0 ε, countBelow n δ = 2 * n + 2 := by
  sorry

/-! ### Add-on: the kernel is exactly the translation speeds (CKL-JS Theorem 1.3, last sentence)

`φ ∈ ker L` without operators: `φ` is the `X`-limit of test functions, Cauchy in the energy norm
of `E_n` and asymptotically `Q`-orthogonal to all test functions. By CKL-JS Prop. 4.3 (`E_n` is
complete and the energy closure of `C_c^∞`; `Dom L` as in its statement) this is `φ ∈ Dom L`,
`Lφ = 0`. Rotations about the `t`-axis are tangent to `𝒮` and have speed `0`. -/

/-- `‖φ‖²_{E_n} = ∫∫ cos^{2n}u (∂_uφ)² + cos^{2n−2}u (|∇_bφ|² + φ²) du dω`, CKL-JS (4.1). -/
noncomputable def energyNormSq (n : ℕ) (φ : ℝ × V n → ℝ) : ℝ :=
  ∫ p, cos p.1 ^ (2 * n) * du φ (p.1, p.2) ^ 2 +
    cos p.1 ^ (2 * n - 2) * (gradbNorm φ (p.1, p.2) ^ 2 + φ (p.1, p.2) ^ 2) ∂μ n

/-- `Q(φ, ψ)`, the polarization of the Jacobi form CKL-JS (3.6). -/
noncomputable def jacobiPair (n : ℕ) (φ ψ : ℝ × V n → ℝ) : ℝ :=
  (jacobiForm n (φ + ψ) - jacobiForm n (φ - ψ)) / 4

/-- `φ ∈ ker L` (a Jacobi field of the unit Pansu sphere): `φ` is a.e. measurable on
`I × S^{2n−1}` and is the `X`-limit of test functions `ψ_j`, Cauchy in the energy norm, with
`Q(ψ_j, χ) → 0` for every test function `χ`. -/
def IsJacobiField (n : ℕ) (φ : ℝ × V n → ℝ) : Prop :=
  AEMeasurable (fun p : ℝ × Sph n => φ (p.1, p.2)) (μ n) ∧
    ∃ ψ : ℕ → ℝ × V n → ℝ, (∀ j, IsTest (ψ j)) ∧
      (∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, energyNormSq n (ψ j - ψ k) < ε) ∧
      Tendsto (fun j => ∫⁻ p, ENNReal.ofReal (cos p.1 ^ (2 * n) *
        (ψ j (p.1, p.2) - φ (p.1, p.2)) ^ 2) ∂μ n) atTop (nhds 0) ∧
      ∀ χ, IsTest χ → Tendsto (fun j => jacobiPair n (ψ j) χ) atTop (nhds 0)

/-- The normalized normal speed of the infinitesimal Heisenberg translation `K_v + cT` of the unit
Pansu sphere in the coordinates `(u, ζ)`: `c tan u + ⟨v, ζ⟩_{ℝ^{2n}}` (CKL-JS §6). -/
noncomputable def transSpeed (n : ℕ) (c : ℝ) (v : V n) (p : ℝ × V n) : ℝ :=
  c * tan p.1 + (inner ℂ v p.2).re

/-- **The kernel of the Jacobi operator** (CKL-JS Theorem 1.3, last sentence; add-on): for `n ≥ 2`,
the Jacobi fields of the unit Pansu sphere are exactly the normal speeds `c tan u + ⟨v, ζ⟩` of the
infinitesimal Heisenberg translations `K_v + cT`, a.e. on `I × S^{2n−1}`. -/
theorem isJacobiField_iff {n : ℕ} (hn : 2 ≤ n) (φ : ℝ × V n → ℝ) :
    IsJacobiField n φ ↔ ∃ (c : ℝ) (v : V n),
      ∀ᵐ p ∂μ n, φ (p.1, p.2) = transSpeed n c v (p.1, p.2) := by
  sorry

end JacobiSpectrum
