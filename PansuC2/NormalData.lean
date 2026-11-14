/-
Normal data of a hypersurface at a noncharacteristic point, pointwise (the normal data (tilt, horizontal normal):
N = cos u ν_H + sin u T, Z = Jν_H, α = tan u, φ_W = ⟨W,N⟩/cos u).

The `g₁`-unit normal `N` is a pair `(N_H, N_T)` in frame coordinates with `|N_H|² + N_T² = 1` and
`N_H ≠ 0` (noncharacteristic). Tangent vectors of `Σ` at the point are the frame-coordinate vectors
`g₁`-orthogonal to `N` (`g₁(N, ·) = 0`). We define `ν_H = N_H/|N_H|` and the tilt `u = arcsin N_T`
(`tiltOf`), and check the defining property of the tilt and the formulas of the normal data (tilt, horizontal normal).
-/
module

public import PansuC2.ModelArea

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The horizontal normal `ν_H = N_H/|N_H|`. -/
def nuOf (N : V × ℝ) : V := ((‖N.1‖⁻¹ : ℝ) : ℂ) • N.1

variable {N : V × ℝ}

lemma norm_nuOf (h0 : N.1 ≠ 0) : ‖nuOf N‖ = 1 := by
  have : ‖N.1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  rw [nuOf, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ this]

lemma sin_tiltOf (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) : Real.sin (tiltOf N) = N.2 :=
  Real.sin_arcsin (by nlinarith [norm_nonneg N.1]) (by nlinarith [norm_nonneg N.1])

/-! ### The poles -/

/-- the properties of the reconstructed centre at the poles: on `𝒮_a`, the centre of the poles `a·(0,±π/4)` (normals `±T`) is `a`. -/
theorem centre_poles (a : Heis V) :
    Cen (a * ⟨0, Real.pi / 4⟩) ((0 : V), (1 : ℝ)) = a ∧
    Cen (a * ⟨0, -(Real.pi / 4)⟩) ((0 : V), (-1 : ℝ)) = a := by
  obtain ⟨h1, h2⟩ := IG_poles (V := V)
  constructor
  · rw [Cen, h1]; group
  · rw [Cen, h2]; group

/-! ### Tying the pointwise data of / to the normal -/

/-- the properties of the reconstructed centre, the coordinate formula for the reconstructed centre with the normal data of N = cos u ν_H + sin u T:
`z₀ = z − cos u e^{uJ} ν_H`, `u = tiltOf N`, `ν_H = nuOf N`. -/
theorem centre_formula_normal (x : Heis V) (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) :
    (Cen x N).z = x.z - ((Real.cos (tiltOf N) : ℂ) * eJ (tiltOf N)) • nuOf N := by
  rw [centre_formula_tilt x hN h0, nuOf]
  congr 3
  push_cast; rw [one_div]

end PansuC2
