/-
T2, steps R1/R2: **the CR sphere `S^{2n−1} ⊂ V`** (`V` a complex inner product space of dimension
`n`): its round measure, its CR distribution and the horizontal gradient `∇_b`, and the statement of
the CR Poincaré inequality.

Source (CKL-JS, §"Model geometry and the regular Jacobi form", "Angular conventions"): on the unit
sphere `S ⊂ ℂⁿ` with position vector `ζ` and round measure `dω`, `ϑ = −Im⟨ζ, dζ⟩`, the CR distribution
is `ξ = ker ϑ` (complex structure: multiplication by `i`), the Hopf field is `T = iζ`, and the
`ξ`-valued gradient `∇_bψ` is defined by `g(∇_bψ, Y) = Yψ` for `Y ∈ ξ`.

Lean rendering: `ξ_ζ = {Y : ⟪Y, ζ⟫_ℝ = 0, ⟪Y, iζ⟫_ℝ = 0}` (tangent to `S` and orthogonal to the Hopf
field), and `horGrad ψ ζ = ∇ψ − ⟪∇ψ, ζ⟫ζ − ⟪∇ψ, iζ⟫ iζ` for `ψ` defined (and `C¹`) on `V`, the
orthogonal projection of the ambient gradient onto `ξ_ζ`. The sanity lemmas `horGrad_mem_xi`,
`inner_horGrad` show that it is the source's `∇_bψ` (it lies in `ξ` and represents `Y ↦ Yψ` on `ξ`).
The round measure is `μ.toSphere` for an additive Haar measure `μ` on `V` (any normalization; the
statements are invariant under scaling).
-/
module

public import Mathlib

@[expose] public section

open Set Function Metric MeasureTheory Measure Filter Topology Complex
open scoped RealInnerProductSpace

noncomputable section

namespace PansuC2.CR

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The CR distribution of the unit sphere at `ζ`: `ξ_ζ = ζ^⊥ ∩ (iζ)^⊥` (real orthogonality). -/
def xi (ζ : V) : Set V := {Y | ⟪Y, ζ⟫ = 0 ∧ ⟪Y, I • ζ⟫ = 0}

/-- The horizontal (CR) gradient `∇_bψ(ζ) = ∇ψ − ⟪∇ψ, ζ⟫ζ − ⟪∇ψ, iζ⟫ iζ` of the unit sphere. -/
def horGrad (ψ : V → ℝ) (ζ : V) : V :=
  gradient ψ ζ - ⟪gradient ψ ζ, ζ⟫ • ζ - ⟪gradient ψ ζ, I • ζ⟫ • (I • ζ)

lemma inner_I_smul_self (ζ : V) : ⟪ζ, I • ζ⟫ = 0 :=
  real_inner_I_smul_self ℂ ζ

lemma inner_I_smul_self' (ζ : V) : ⟪I • ζ, ζ⟫ = 0 := by
  rw [real_inner_comm]; exact inner_I_smul_self ζ

lemma norm_I_smul (ζ : V) : ‖I • ζ‖ = ‖ζ‖ := by simp [norm_smul]

lemma inner_I_smul_I_smul (ζ : V) : ⟪I • ζ, I • ζ⟫ = ⟪ζ, ζ⟫ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_I_smul]

/-- Sanity check: `∇_bψ(ζ) ∈ ξ_ζ` on the unit sphere. -/
theorem horGrad_mem_xi (ψ : V → ℝ) {ζ : V} (hζ : ‖ζ‖ = 1) : horGrad ψ ζ ∈ xi ζ := by
  have h1 : ⟪ζ, ζ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hζ]; norm_num
  have h2 : ⟪I • ζ, I • ζ⟫ = 1 := by rw [inner_I_smul_I_smul, h1]
  constructor
  · simp only [horGrad, inner_sub_left, inner_smul_left, h1, inner_I_smul_self', conj_trivial]
    ring
  · simp only [horGrad, inner_sub_left, inner_smul_left, h2, inner_I_smul_self, conj_trivial]
    ring

/-- Sanity check (the source's defining property `g(∇_bψ, Y) = Yψ` for `Y ∈ ξ`). -/
theorem inner_horGrad {ψ : V → ℝ} {ζ Y : V} (hY : Y ∈ xi ζ) :
    ⟪horGrad ψ ζ, Y⟫ = fderiv ℝ ψ ζ Y := by
  obtain ⟨h1, h2⟩ := hY
  rw [real_inner_comm] at h1 h2
  simp only [horGrad, inner_sub_left, inner_smul_left, h1, h2, conj_trivial, mul_zero, sub_zero]
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- `|∇_bψ|² = |∇ψ|² − ⟪∇ψ, ζ⟫² − ⟪∇ψ, iζ⟫²` on the unit sphere. -/
theorem norm_horGrad_sq (ψ : V → ℝ) {ζ : V} (hζ : ‖ζ‖ = 1) :
    ‖horGrad ψ ζ‖ ^ 2 =
      ‖gradient ψ ζ‖ ^ 2 - ⟪gradient ψ ζ, ζ⟫ ^ 2 - ⟪gradient ψ ζ, I • ζ⟫ ^ 2 := by
  have h1 : ⟪ζ, ζ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hζ]; norm_num
  have h2 : ⟪I • ζ, I • ζ⟫ = 1 := by rw [inner_I_smul_I_smul, h1]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [horGrad, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1, h2,
    inner_I_smul_self, inner_I_smul_self', conj_trivial, real_inner_comm ζ (gradient ψ ζ),
    real_inner_comm (I • ζ) (gradient ψ ζ)]
  ring

variable [MeasurableSpace V] [BorelSpace V]

/-- **The CR Poincaré inequality of `S^{2n−1}`** (statement; `n = dim_ℂ V`): for every
`ψ ∈ C¹(V; ℝ)` whose restriction to the unit sphere has mean zero,
`(2n−2) ∫_S ψ² dω ≤ ∫_S |∇_bψ|² dω`. The constant is sharp (equality for real linear functions:
CKL-JS Proposition 4.2, eigenvalue `Λ_{1,±1} = 2n−2`, the least positive eigenvalue of `−Δ_b`). -/
def CRPoincareIneq (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) : Prop :=
  ∀ ψ : V → ℝ, ContDiff ℝ 1 ψ → ∫ ζ : sphere (0 : V) 1, ψ ζ ∂μ.toSphere = 0 →
    (2 * (Module.finrank ℂ V : ℝ) - 2) * ∫ ζ : sphere (0 : V) 1, ψ ζ ^ 2 ∂μ.toSphere ≤
      ∫ ζ : sphere (0 : V) 1, ‖horGrad ψ ζ‖ ^ 2 ∂μ.toSphere

end PansuC2.CR
