/-
Abstract algebra of (CKL-RIG Proposition 3.2, CKL-RIG Lemma 3.1) and of the global identity
(CKL-RIG Theorem 4.1, Step 3; CKL-RIG Proposition 4.4), and the model numbers (the perimeter and volume of the Pansu ball).

The second variation `Hess_h` is not constructed (out of reach); it enters as an arbitrary
symmetric bilinear form on a real vector space of "fields", with the one property the proofs use:
`Hess_h(Dil, W) = −h δV[W]` (CKL-RIG Proposition 3.2, which itself comes from (V3) and homogeneity).
-/
module

public import PansuC2.LocalIdentity

@[expose] public section

noncomputable section

namespace PansuC2

section Critical

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The data of : a symmetric form `Hess`, the volume flux `δV`, the dilation field `D`,
the multiplier `h`. -/
structure StabData (M : Type*) [AddCommGroup M] [Module ℝ M] where
  Hess : LinearMap.BilinForm ℝ M
  hsymm : ∀ U W, Hess U W = Hess W U
  δV : M →ₗ[ℝ] ℝ
  D : M
  h : ℝ
  hD : 0 < δV D
  hHD : ∀ W, Hess D W = -h * δV W

variable (S : StabData M)

/-- The critical coefficient `c_* = h/δV[Dil]`. -/
def StabData.ccrit : ℝ := S.h / S.δV S.D

/-- The full form `𝒬(U,W) = Hess(U,W) + c_* δV[U] δV[W]`. -/
def StabData.Q (U W : M) : ℝ := S.Hess U W + S.ccrit * S.δV U * S.δV W

/-- CKL-RIG Proposition 3.2: `𝒬(Dil, W) = 0`. -/
theorem StabData.Q_D (W : M) : S.Q S.D W = 0 := by
  have := S.hD.ne'
  simp only [StabData.Q, StabData.ccrit, S.hHD]; field_simp; ring

/-- CKL-RIG Proposition 3.2: `𝒬(W + λDil, W + λDil) = 𝒬(W,W)`. -/
theorem StabData.Q_add_D (W : M) (lam : ℝ) : S.Q (W + lam • S.D) (W + lam • S.D) = S.Q W W := by
  have h1 := S.Q_D W
  have h2 := S.Q_D S.D
  have hs : S.Q W S.D = S.Q S.D W := by simp [StabData.Q, S.hsymm W S.D]; ring
  simp only [StabData.Q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul] at h1 h2 hs ⊢
  linear_combination (2 * lam) * h1 + lam ^ 2 * h2 + lam * hs

/-- CKL-RIG Proposition 3.2: nonnegativity of `Hess` on `δV = 0` iff nonnegativity of `𝒬` everywhere. -/
theorem StabData.stable_iff :
    (∀ W, S.δV W = 0 → 0 ≤ S.Hess W W) ↔ ∀ W, 0 ≤ S.Q W W := by
  constructor
  · intro h W
    set lam := S.δV W / S.δV S.D
    have hW0 : S.δV (W - lam • S.D) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, lam]; field_simp [S.hD.ne']; ring
    have := S.Q_add_D (W - lam • S.D) lam
    rw [sub_add_cancel] at this
    rw [this]
    have hQ : S.Q (W - lam • S.D) (W - lam • S.D) = S.Hess (W - lam • S.D) (W - lam • S.D) := by
      simp [StabData.Q, hW0]
    rw [hQ]; exact h _ hW0
  · intro h W hW
    have := h W
    simpa [StabData.Q, hW] using this

/-- CKL-RIG Proposition 3.2, the computation: if `Dil = Σ_i Dil_i` with `Hess(Dil_i,Dil_i) =
Hess(Dil,Dil_i)` (locality) and `v_i = δV[Dil_i] > 0`, then each `𝒬(Dil_i,Dil_i) =
−h v_i (1 − v_i/Σ v_k)`; it is negative as soon as there are two components. -/
theorem StabData.Q_component {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ι] (Di : ι → M) (hsum : ∑ i, Di i = S.D)
    (hloc : ∀ i, S.Hess (Di i) (Di i) = S.Hess S.D (Di i)) (hpos : ∀ i, 0 < S.δV (Di i))
    (hh : 0 < S.h) (i j : ι) (hij : i ≠ j) : S.Q (Di i) (Di i) < 0 := by
  have hV : S.δV S.D = ∑ k, S.δV (Di k) := by rw [← hsum, map_sum]
  have hlt : S.δV (Di i) < S.δV S.D := by
    rw [hV, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : 0 < ∑ k ∈ Finset.univ.erase i, S.δV (Di k) :=
      Finset.sum_pos (fun k _ => hpos k) ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩⟩
    linarith
  have hD := S.hD
  have hi := hpos i
  simp only [StabData.Q, StabData.ccrit, hloc, S.hHD]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  have : S.h * S.δV (Di i) * S.δV (Di i) / S.δV S.D < S.h * S.δV (Di i) := by
    rw [div_lt_iff₀ hD]
    have := mul_lt_mul_of_pos_left hlt (mul_pos hh hi)
    linarith
  linarith

end Critical

/-- CKL-RIG Lemma 3.1 from homogeneity: `δP₀[Dil] = (2n+1)P₀`, `δV[Dil] = (2n+2)|Ω|`, so
`h = δP₀[Dil]/δV[Dil] = (2n+1)P₀/((2n+2)|Ω|)`; and CKL-RIG Proposition 3.2: if `h = 2n`,
`c_* = h/δV[Dil] = 4n²/((2n+1)P₀)`. -/
theorem ccrit_value (n : ℕ) (hn : 1 ≤ n) (P vol : ℝ) (hP : 0 < P) (hvol : 0 < vol)
    (hh : (2 * n : ℝ) = (2 * n + 1) * P / ((2 * n + 2) * vol)) :
    (2 * n : ℝ) / ((2 * n + 2) * vol) = 4 * n ^ 2 / ((2 * n + 1) * P) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < 2 * n + 2 := by linarith
  have h3 : (0 : ℝ) < 2 * n + 1 := by linarith
  have e : (2 * n + 2) * vol = (2 * n + 1) * P / (2 * n) := by
    field_simp at hh ⊢; linarith
  rw [e]; field_simp; ring

/-- proof of CKL-RIG Proposition 3.2: along the dilates `δ_λΩ` the multiplier is `h/λ` and the volume
`λ^{2n+2}|Ω|`, so `dh/dV = −h/((2n+2)|Ω|) = −c_*` at `λ = 1`. -/
theorem dh_dV (n : ℕ) (h vol : ℝ) (hvol : 0 < vol) :
    HasDerivAt (fun l : ℝ => h / l) (-h) 1 ∧
    HasDerivAt (fun l : ℝ => l ^ (2 * n + 2) * vol) ((2 * n + 2) * vol) 1 := by
  constructor
  · have := (hasDerivAt_id (1 : ℝ)).inv (by norm_num : (1 : ℝ) ≠ 0)
    have := this.const_mul h
    refine HasDerivAt.congr_deriv (by simpa [div_eq_mul_inv] using this) ?_
    simp
  · have := ((hasDerivAt_id (1 : ℝ)).pow (2 * n + 2)).mul_const vol
    refine HasDerivAt.congr_deriv (by simpa using this) ?_
    push_cast; ring

/-- CKL-RIG Theorem 4.1, Steps 2-3 (the algebra): with CKL-RIG Proposition 4.4
`2n I_F = (2n+1)P₀ − β`, `c_* = 4n²/((2n+1)P₀)` and
`Hess(X_F,X_F) = −𝓔 − ∫|E_u|² + 2β − (2n+1)P₀`, one gets
`𝒬(X_F,X_F) = −∫(𝔢 + |E_u|²) + β²/((2n+1)P₀)`; with Cauchy–Schwarz `β² ≤ P₀ ∫|E_u|²` this is
`≤ −∫(𝔢 + 2n/(2n+1)|E_u|²)`. -/
theorem centre_identity_algebra (n : ℕ) (hn : 1 ≤ n) (P IF β cE IEu Hess : ℝ) (hP : 0 < P)
    (hflux : 2 * n * IF = (2 * n + 1) * P - β)
    (hHess : Hess = -cE - IEu + 2 * β - (2 * n + 1) * P) :
    Hess + 4 * n ^ 2 / ((2 * n + 1) * P) * IF ^ 2 = -(cE + IEu) + β ^ 2 / ((2 * n + 1) * P) ∧
    (β ^ 2 ≤ P * IEu →
      Hess + 4 * n ^ 2 / ((2 * n + 1) * P) * IF ^ 2 ≤ -(cE + 2 * n / (2 * n + 1) * IEu)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (0 : ℝ) < 2 * n + 1 := by linarith
  have key : 4 * (n : ℝ) ^ 2 / ((2 * n + 1) * P) * IF ^ 2 =
      ((2 * n + 1) * P - β) ^ 2 / ((2 * n + 1) * P) := by
    rw [← hflux]; ring
  have e1 : Hess + 4 * n ^ 2 / ((2 * n + 1) * P) * IF ^ 2 =
      -(cE + IEu) + β ^ 2 / ((2 * n + 1) * P) := by
    rw [key, hHess]; field_simp; ring
  refine ⟨e1, fun hCS => ?_⟩
  rw [e1]
  have : β ^ 2 / ((2 * n + 1) * P) ≤ IEu / (2 * n + 1) := by
    rw [div_le_div_iff₀ (by positivity) h3]; nlinarith
  have e2 : -(cE + 2 * n / (2 * n + 1) * IEu) = -(cE + IEu) + IEu / (2 * n + 1) := by
    field_simp; ring
  rw [e2]; linarith

/-- CKL-RIG Lemma 3.4, last step: integrating `div_Σ Y = cos u (Zu + 2n(F−1))` gives
`0 = β + 2n I_F − (2n+1)P₀` (with `∫ cos u (Zu+1) dσ₁ = β`, `∫ cos u F dσ₁ = I_F`,
`∫ cos u dσ₁ = P₀`), i.e. CKL-RIG Proposition 4.4. -/
theorem flux_identity_algebra (n : ℕ) (P IF β : ℝ) (h : 0 = β + 2 * n * IF - (2 * n + 1) * P) :
    2 * n * IF = (2 * n + 1) * P - β := by linarith

/-- Remark after CKL-RIG Proposition 4.3: on `𝒮` (`q_Σ = (2n−2)sec²u`, `|∇^H_Σ u| = 1`),
`j^H = −(3 + cos²u (2n−2)sec²u) = −(2n+1)`. -/
theorem jH_model (n : ℕ) {u : ℝ} (hu : |u| < Real.pi / 2) :
    -(3 * 1 ^ 2 + Real.cos u ^ 2 * ((2 * n - 2) / Real.cos u ^ 2)) = -(2 * (n : ℝ) + 1) := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  field_simp; ring

/-! ### the perimeter and volume of the Pansu ball -/

/-- Wallis: `∫_{−π/2}^{π/2} cos^{2n} u du = π (2n)! / (4ⁿ (n!)²)`. -/
theorem integral_cos_pow_even (n : ℕ) :
    ∫ u in (-(Real.pi / 2))..(Real.pi / 2), Real.cos u ^ (2 * n) =
      Real.pi * (2 * n).factorial / (4 ^ n * (n.factorial : ℝ) ^ 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, integral_cos_pow, ih]
    simp only [Real.cos_pi_div_two, Real.cos_neg, Real.sin_neg, Real.sin_pi_div_two]
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [zero_pow (by omega)]
    field_simp
    ring

/-- the perimeter and volume of the Pansu ball: for `n = 1`, `P₀(ℬ) = vol(𝕊¹) ∫cos² = 2π · π/2 = π²`. -/
theorem P0_bubble_n1 : 2 * Real.pi * ∫ u in (-(Real.pi / 2))..(Real.pi / 2), Real.cos u ^ 2 =
    Real.pi ^ 2 := by
  have h := integral_cos_pow_even 1
  rw [show 2 * 1 = 2 from rfl] at h
  rw [h]; simp; ring

/-- the perimeter and volume of the Pansu ball: with `vol(𝕊^{2n−1}) = 2πⁿ/(n−1)!` (standard, not proved here), Wallis and
the stated volume `|ℬ| = π^{n+1}(2n+1)!/(2^{2n+1}(n+1)(n!)³)`, the ratio is
`P₀(ℬ)/|ℬ| = 2n(2n+2)/(2n+1)`. -/
theorem model_ratio (n : ℕ) (hn : 1 ≤ n) :
    (2 * Real.pi ^ n / (n - 1).factorial * (Real.pi * (2 * n).factorial / (4 ^ n * (n.factorial : ℝ) ^ 2))) /
      (Real.pi ^ (n + 1) * (2 * n + 1).factorial / (2 ^ (2 * n + 1) * (n + 1) * (n.factorial : ℝ) ^ 3)) =
      2 * n * (2 * n + 2) / (2 * n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.factorial_succ (2 * (k + 1)), Nat.factorial_succ k]
  have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have : (0 : ℝ) < ((2 * (k + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hpi := Real.pi_pos
  push_cast
  rw [pow_succ 2 (2 * (k + 1)), pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  field_simp
  ring

/-- the perimeter and volume of the Pansu ball / the sharp isoperimetric inequality for `n = 1`: `|ℬ| = 3π²/8`, `P₀(ℬ) = π²`, and
`P₀(ℬ)⁴/|ℬ|³ = 512π²/27`. -/
theorem model_numbers_n1 :
    Real.pi ^ (1 + 1) * (2 * 1 + 1).factorial / (2 ^ (2 * 1 + 1) * (1 + 1) * (Nat.factorial 1 : ℝ) ^ 3) =
      3 * Real.pi ^ 2 / 8 ∧
    (Real.pi ^ 2) ^ 4 / (3 * Real.pi ^ 2 / 8) ^ 3 = 512 * Real.pi ^ 2 / 27 := by
  have hpi := Real.pi_pos
  constructor
  · simp [Nat.factorial]; ring
  · field_simp; ring

/-- the perimeter and volume of the Pansu ball: near the poles `𝒮` is the graph of `g(r) = ½(arccos r + r√(1−r²))`
with `g'(r) = −r²/√(1−r²)`. -/
theorem hasDerivAt_gprof {r : ℝ} (h0 : -1 < r) (h1 : r < 1) :
    HasDerivAt gprof (-(r ^ 2) / Real.sqrt (1 - r ^ 2)) r := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hpos
  have ha := Real.hasDerivAt_arccos h0.ne' h1.ne
  have hq : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by
    have := ((hasDerivAt_id r).pow 2).const_sub 1
    refine HasDerivAt.congr_deriv this ?_; simp
  have hsq := hq.sqrt hpos.ne'
  have := ((ha.add ((hasDerivAt_id r).mul hsq)).div_const 2)
  refine HasDerivAt.congr_deriv this ?_
  have e : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hpos.le
  simp only [id]
  field_simp
  nlinarith [e]

end PansuC2
