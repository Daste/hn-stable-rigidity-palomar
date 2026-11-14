/-
Abstract algebra of (CKL-RIG Proposition 3.2, CKL-RIG Lemma 3.1) and of the global identity
(CKL-RIG Theorem 4.1, Step 3; CKL-RIG Proposition 4.4), and the model numbers (the perimeter and volume of the Pansu ball).

The second variation `Hess_h` is not constructed (out of reach); it enters as an arbitrary
symmetric bilinear form on a real vector space of "fields", with the one property the proofs use:
`Hess_h(Dil, W) = −h δV[W]` (CKL-RIG Proposition 3.2, which itself comes from (V3) and homogeneity).
-/
module

public import PansuC2.CentreDifferential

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

/-! ### the perimeter and volume of the Pansu ball -/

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
