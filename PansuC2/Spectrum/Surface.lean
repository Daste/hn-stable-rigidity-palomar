/-
Statement surface of the Jacobi spectrum of the unit Pansu sphere (CKL-JS Theorem 1.3), target T6 of
`PLAN.md`: the definitions of the counting formulation, copied verbatim in `Challenge.lean`
(namespace `JacobiSpectrum`; `lake comparator` checks that they agree). Sanity checks:
`PansuC2/Spectrum/SurfaceSanity.lean`, `PansuC2/Spectrum/MainSanity.lean`.

Coordinates of CKL-JS §3–4: the regular part of the unit Pansu sphere is parametrized by
`(u, ζ) ∈ I × S^{2n−1}`, `I = (−π/2, π/2)`, with `dσ_H = cos^{2n}u du dω` (CKL-JS Corollary 3.2); the
Jacobi form is CKL-JS (3.6) and `X = L²(dσ_H)`. `countBelow n s` is the supremum of the dimensions of
spaces of test functions on which `Q − s‖·‖²_X` is negative definite; by the Glazman lemma it is the
number of eigenvalues `< s` (with multiplicity) of the Friedrichs Jacobi operator, `C_c^∞` being a
form core (CKL-JS Proposition 4.3).
-/
module

public import Mathlib

@[expose] public section

open MeasureTheory Real Set
open scoped ContDiff

namespace JacobiSpectrum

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

end JacobiSpectrum
