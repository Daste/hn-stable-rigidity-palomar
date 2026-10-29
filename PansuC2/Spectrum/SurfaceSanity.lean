/-
Sanity checks of the parameters of the spectral surface (`PansuC2/Spectrum/Surface.lean`):
`M_{0,0} = 1`, `M_{1,1} = 2n` (for `n = 3`), the degree-2 count `M_{2,0} + M_{2,2} = 20` of harmonic
quadratics on `ℝ⁶`, `ϱ(0) = n − 1`, `ϱ(Λ_{1,1}) = n`, and the eigenvalues `−(2n−1), 0` of the constant
sector and `0` of `H_{1,1}`.
-/
module

public import PansuC2.Spectrum.Surface

@[expose] public section

namespace JacobiSpectrum
example : mult 3 0 0 = 1 := by decide
example : mult 3 1 1 = 6 := by decide
/-- the dimension count of degree-2 harmonics on `ℝ⁶`: `M_{2,0} + M_{2,2} = 20` -/
example : mult 3 2 0 + mult 3 2 2 = 20 := by decide

theorem bigΛ_one_one (n : ℕ) (hn : 2 ≤ n) : bigΛ n 1 1 = 2 * n - 2 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simp [bigΛ]; ring

theorem ϱ_zero (n : ℕ) (hn : 2 ≤ n) : ϱ n 0 = n - 1 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : 1 + 4 * (((n : ℝ) - 1) * (n - 2) + 0) = (2 * n - 3) ^ 2 := by ring
  rw [ϱ, this, Real.sqrt_sq (by linarith)]; ring

theorem ϱ_one_one (n : ℕ) (hn : 2 ≤ n) : ϱ n (bigΛ n 1 1) = n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : 1 + 4 * (((n : ℝ) - 1) * (n - 2) + bigΛ n 1 1) = (2 * n - 1) ^ 2 := by
    rw [bigΛ_one_one n hn]; ring
  rw [ϱ, this, Real.sqrt_sq (by linarith)]; ring

/-- constant sector: `µ_{0,0,0} = −(2n−1)`, `µ_{0,0,1} = 0`; first sector: `µ_{1,1,0} = 0` -/
example (n : ℕ) (hn : 2 ≤ n) :
    eig n 0 0 0 = -(2 * n - 1) ∧ eig n 0 0 1 = 0 ∧ eig n 1 1 0 = 0 := by
  have h0 : bigΛ n 0 0 = 0 := by simp [bigΛ]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [eig, h0, ϱ_zero n hn, ϱ_one_one n hn] <;> push_cast <;> ring

end JacobiSpectrum
