/-
Statement surface of the kernel of the Jacobi operator of the unit Pansu sphere (last sentence of
CKL-JS Theorem 1.3), target T7 of `PLAN.md`: the definitions, to be copied verbatim into
`Challenge.lean` (namespace `JacobiSpectrum`) together with the theorem `isJacobiField_iff`.

`ker L` is described without operators: `φ ∈ ker L` iff `φ` is the `X`-limit of test functions that
are Cauchy in the energy norm `‖·‖_{E_n}` (CKL-JS (4.1)) and whose pairing `Q(ψ_j, χ)` with every
test function `χ` tends to `0`. By CKL-JS Proposition 4.3 (`E_n` is complete, `‖·‖_X ≤ ‖·‖_{E_n}`,
`C_c^∞` is dense in `E_n`, `Dom L = {ψ ∈ E_n : Q(·, ψ) = ⟨·, g⟩_X}`) this is `φ ∈ Dom L`, `Lφ = 0`.
-/
module

public import PansuC2.Spectrum.Surface

@[expose] public section

open MeasureTheory Real Set Filter

namespace JacobiSpectrum

variable {n : ℕ}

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

end JacobiSpectrum
