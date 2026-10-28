/-
The local centre identity (CKL-RIG Proposition 4.3, CKL-RIG (4.8), the expansion of cos²u q,
), pointwise.

Pointwise data at a noncharacteristic point of an oriented `C²` (`C³` on `Σ*`) hypersurface:
the horizontal normal `ν`, the tilt `u`, the horizontal shape operator `𝔖` (a real-linear map,
symmetric on `𝒟 ∩ TΣ = ν^⊥` and preserving it), the horizontal tangential gradient
`∇^H_Σ u ∈ ν^⊥`, and an orthonormal frame of `ν^⊥` (which has `2n − 1` elements,
`HFrame.card_eq`). The derivative `Zα` enters through the chain rule `Zα = sec²u Zu`
(`α = tan u`).

The divergence terms are not computed here: `div^H_Σ Y` for `Y = (E_𝔖 − (H₀−2n)Id)Z` is given by
the Codazzi contraction for `C³` hypersurfaces (a hypothesis here), and `div^H_Σ(ωY)` by the Leibniz
rule `div(ωY) = ω div Y + ⟨∇ω, Y⟩` with `∇ω = 2cos²u ∇u` (hypotheses `hLeib`; see `dω_du`).
-/
module

public import PansuC2.CentreDifferential

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `dω/du = 2cos²u` for `ω = u + sin u cos u`, so `∇^H_Σ ω = 2cos²u ∇^H_Σ u` (proof of CKL-RIG Proposition 4.3, Step 3). -/
lemma dω_du (u : ℝ) :
    HasDerivAt (fun v => v + Real.sin v * Real.cos v) (2 * Real.cos u ^ 2) u := by
  have := (hasDerivAt_id u).add ((Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u))
  refine HasDerivAt.congr_deriv this ?_
  simp; nlinarith [Real.sin_sq_add_cos_sq u]

/-- Pointwise data for CKL-RIG Proposition 4.3. -/
structure LocalData (ν : V) where
  u : ℝ
  hu : |u| < Real.pi / 2
  S : V →ₗ[ℝ] V
  hS : ∀ X, rip X ν = 0 → rip (S X) ν = 0
  symm : ∀ X Y, rip X ν = 0 → rip Y ν = 0 → rip (S X) Y = rip X (S Y)
  gu : V
  hgu : rip gu ν = 0

namespace LocalData

variable {ν : V} (L : LocalData ν)

/-- `Z = Jν_H`. -/
def Z (_L : LocalData ν) : V := I • ν
/-- `Zu = ⟨∇^H_Σ u, Z⟩`. -/
def Zu : ℝ := rip L.gu L.Z
/-- `Zα = sec²u Zu`. -/
def Zα : ℝ := L.Zu / Real.cos L.u ^ 2
/-- `α = tan u`. -/
def α : ℝ := Real.tan L.u
/-- `ω = dF/dα = u + sin u cos u`. -/
def ω : ℝ := L.u + Real.sin L.u * Real.cos L.u
/-- The shape defect `E_𝔖 = 𝔖 − (Id + Z⊗Z)` (CKL-RIG (2.7)). -/
def ES (X : V) : V := L.S X - (X + rip X L.Z • L.Z)
/-- The tilt defect `E_u = ∇^H_Σ u + Z` (CKL-RIG (2.7)). -/
def Eu : V := L.gu + L.Z

lemma hZ : rip L.Z ν = 0 := rip_I_self ν

lemma ES_perp {X : V} (hX : rip X ν = 0) : rip (L.ES X) ν = 0 := by
  simp only [ES, rip_sub_left, rip_add_left, rip_rsmul_left, L.hS X hX, hX, L.hZ]; ring

lemma ES_symm {X Y : V} (hX : rip X ν = 0) (hY : rip Y ν = 0) :
    rip (L.ES X) Y = rip X (L.ES Y) := by
  simp only [ES, rip_sub_left, rip_sub_right, rip_add_left, rip_add_right, rip_rsmul_left,
    rip_rsmul_right, L.symm X Y hX hY, rip_comm X Y, rip_comm L.Z X, rip_comm Y L.Z]; ring

/-- The defect data of the square identity for the centre energy built from `L`. -/
def toDefect : DefectData ν where
  u := L.u
  hu := L.hu
  ES := L.ES
  Eu := L.Eu
  hEu := by simp only [Eu, rip_add_left, L.hgu, L.hZ]; ring
  hES := fun X hX => L.ES_perp hX
  symm := fun X Y hX hY => L.ES_symm hX hY

variable {m : ℕ} (F : HFrame ν m) (n : ℕ)

/-- `H₀ = tr 𝔖`. -/
def H0 : ℝ := F.tr L.S
/-- The Jacobi potential `q_Σ = |𝔖|² + 4Zα + 2(n+1)α²` (the Jacobi potential q = |𝔖|² + 4Zα + 2(n+1)α²). -/
def q : ℝ := F.hs L.S + 4 * L.Zα + 2 * (n + 1) * L.α ^ 2
/-- The contracted Jacobi density `j^H = −(3|∇^H_Σ u|² + cos²u q_Σ)`. -/
def jH : ℝ := -(3 * ‖L.gu‖ ^ 2 + Real.cos L.u ^ 2 * L.q F n)
/-- `a_ω = 2cos²u(1 − Zu) − 2(n−1)αω`. -/
def aω : ℝ := 2 * Real.cos L.u ^ 2 * (1 - L.Zu) - 2 * (n - 1) * L.α * L.ω
/-- `Y = (E_𝔖 − (H₀ − 2n)Id)Z`; `Y_ω = ωY`. -/
def Y : V := L.ES L.Z - (L.H0 F - 2 * n) • L.Z

variable {L F n}

/-- Step 1, the expansion of cos²u q. -/
theorem potential_expansion (hν : ‖ν‖ = 1) (hm : (m : ℝ) + 1 = 2 * n) :
    Real.cos L.u ^ 2 * L.q F n = 2 * (n - 1) + F.hs (fun X => (Real.cos L.u : ℂ) • L.ES X) +
      2 * Real.cos L.u ^ 2 * rip (L.ES L.Z) L.Z + 4 * (L.Zu + 1) +
      2 * Real.cos L.u ^ 2 * (L.H0 F - 2 * n) := by
  have hc := (cos_pos_of_abs_lt L.hu).ne'
  have hZ1 : ‖L.Z‖ = 1 := by simp only [Z]; rw [norm_smul, norm_I, one_mul, hν]
  set M : V → V := fun X => X + rip X L.Z • L.Z
  -- `|𝔖|² = |M|² + 2⟨M, E_𝔖⟩ + |E_𝔖|²`
  have hSM : ∀ X, L.S X = M X + L.ES X := by intro X; simp [M, ES]
  have hs : F.hs L.S = F.hs M + 2 * ∑ a, rip (M (F.E a)) (L.ES (F.E a)) + F.hs L.ES := by
    simp only [HFrame.hs, hSM, norm_sq_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hM2 : F.hs M = m + 3 := F.hs_model L.hZ hZ1
  have htrM : F.tr M = m + 1 := F.tr_model L.hZ hZ1
  have hcross : ∑ a, rip (M (F.E a)) (L.ES (F.E a)) = (L.H0 F - (m + 1)) + rip (L.ES L.Z) L.Z := by
    have h1 : ∑ a, rip (F.E a) (L.ES (F.E a)) = L.H0 F - (m + 1) := by
      rw [← htrM, H0, HFrame.tr, HFrame.tr, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [rip_comm, ES, rip_sub_left]
    have h2 : ∑ a, rip (F.E a) L.Z * rip L.Z (L.ES (F.E a)) = rip (L.ES L.Z) L.Z := by
      rw [rip_comm (L.ES L.Z), F.rip_expand L.Z (L.ES_perp L.hZ)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [rip_comm (F.E a) L.Z, ← L.ES_symm L.hZ (F.perp a), rip_comm (L.ES L.Z)]
    simp only [M, rip_add_left, rip_rsmul_left, Finset.sum_add_distrib, h1, h2]
  have hcES : F.hs (fun X => (Real.cos L.u : ℂ) • L.ES X) = Real.cos L.u ^ 2 * F.hs L.ES := by
    simp only [HFrame.hs, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Finset.mul_sum]
  have hα : Real.cos L.u ^ 2 * L.α ^ 2 = 1 - Real.cos L.u ^ 2 := by
    rw [α, Real.tan_eq_sin_div_cos]; field_simp; linarith [Real.sin_sq_add_cos_sq L.u]
  have hZα : Real.cos L.u ^ 2 * L.Zα = L.Zu := by rw [Zα]; field_simp
  rw [q, hcES, hs, hM2, hcross]
  have : Real.cos L.u ^ 2 * (↑m + 3 + 2 * (L.H0 F - (↑m + 1) + rip (L.ES L.Z) L.Z) + F.hs L.ES +
      4 * L.Zα + 2 * (↑n + 1) * L.α ^ 2) = Real.cos L.u ^ 2 * (↑m + 3 + 2 * (L.H0 F - (↑m + 1) +
      rip (L.ES L.Z) L.Z) + F.hs L.ES) + 4 * (Real.cos L.u ^ 2 * L.Zα) +
      2 * (↑n + 1) * (Real.cos L.u ^ 2 * L.α ^ 2) := by ring
  rw [this, hZα, hα]
  have hm' : (m : ℝ) = 2 * n - 1 := by linarith
  rw [hm']; ring

/-- CKL-RIG Proposition 4.3, CKL-RIG (4.8):
`j^H = −𝔢 − |∇^H_Σ u|² − 2n − (H₀−2n) a_ω + div^H_Σ Y_ω`, given the Codazzi identity
`div^H_Σ Y = −(2n−2)α(H₀−2n)` and the Leibniz rule for `Y_ω = ωY` with `∇ω = 2cos²u ∇u`. -/
theorem local_identity (hν : ‖ν‖ = 1) (hm : (m : ℝ) + 1 = 2 * n) (divY divYω : ℝ)
    (hCod : divY = -(2 * n - 2) * L.α * (L.H0 F - 2 * n))
    (hLeib : divYω = L.ω * divY + rip ((2 * Real.cos L.u ^ 2) • L.gu) (L.Y F n)) :
    L.jH F n = -fe F L.toDefect - ‖L.gu‖ ^ 2 - 2 * n - (L.H0 F - 2 * n) * L.aω n + divYω := by
  have hZ1 : ‖L.Z‖ = 1 := by simp only [Z]; rw [norm_smul, norm_I, one_mul, hν]
  have h1 := potential_expansion (L := L) (F := F) (n := n) hν hm
  have hsq := square_raw F L.toDefect hν
  have hEu : ‖L.Eu‖ ^ 2 = ‖L.gu‖ ^ 2 + 2 * L.Zu + 1 := by
    rw [Eu, norm_sq_add, hZ1]; simp only [Zu, one_pow]
  have hEuES : rip L.Eu (L.ES L.Z) = rip L.gu (L.ES L.Z) + rip (L.ES L.Z) L.Z := by
    rw [Eu, rip_add_left, rip_comm L.Z]
  have hY : rip L.gu (L.Y F n) = rip L.gu (L.ES L.Z) - (L.H0 F - 2 * n) * L.Zu := by
    rw [Y, rip_sub_right, rip_rsmul_right]; rfl
  rw [jH, fe]
  simp only [toDefect] at hsq ⊢
  rw [hsq, show I • ν = L.Z from rfl]
  rw [hEu, hEuES, hLeib, hCod, rip_rsmul_left, hY, aω, ω]
  rw [h1]
  ring

/-! ### The case `n = 1` -/

lemma ES_smul (c : ℝ) (X : V) : L.ES (c • X) = c • L.ES X := by
  simp only [ES, map_smul, rip_rsmul_left, smul_sub, smul_add, smul_smul]

/-- CKL-RIG Proposition 4.3: for `n = 1` (`dim 𝒟 ∩ TΣ = 1`), `Y_ω ≡ 0`, i.e. `E_𝔖 Z = (H₀ − 2)Z`. -/
theorem Y_zero_n1 (hν : ‖ν‖ = 1) (F : HFrame ν 1) : L.Y F 1 = 0 := by
  have hZ1 : ‖L.Z‖ = 1 := by simp only [Z]; rw [norm_smul, norm_I, one_mul, hν]
  set E0 := F.E 0
  have hZ'' : L.Z = rip L.Z E0 • E0 := by
    have := F.complete L.Z L.hZ
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using this
  have hs' : rip L.Z E0 ^ 2 = 1 := by
    have := F.parseval L.hZ
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hZ1, one_pow]
      using this
  set s := rip L.Z E0 with hsd
  have hZ' : L.Z = s • E0 := hZ''
  have hs : s ^ 2 = 1 := hs'
  -- every `v ⊥ ν` is a multiple of `Z`
  have span : ∀ v, rip v ν = 0 → v = rip v L.Z • L.Z := by
    intro v hv
    have hv' : v = rip v E0 • E0 := by
      have := F.complete v hv
      simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using this
    have hr : rip v L.Z = s * rip v E0 := by
      rw [hZ', rip_rsmul_right]
    rw [hr, hZ', smul_smul, show s * rip v E0 * s = rip v E0 * s ^ 2 by ring, hs, mul_one]
    exact hv'
  have hE0 : E0 = s • L.Z := by
    have h := span E0 (F.perp 0)
    rw [rip_comm, ← hsd] at h; exact h
  -- `tr E_𝔖 = H₀ − 2` and `tr E_𝔖 = ⟨E_𝔖 Z, Z⟩`
  have htrM : F.tr (fun X => X + rip X L.Z • L.Z) = 1 + 1 := by
    have := F.tr_model L.hZ hZ1; simpa using this
  have htr : rip (L.ES E0) E0 = L.H0 F - 2 := by
    have : rip (L.ES E0) E0 = rip (L.S E0) E0 - rip (E0 + rip E0 L.Z • L.Z) E0 := by
      rw [ES, rip_sub_left]
    rw [this, H0]
    simp only [HFrame.tr, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at htrM ⊢
    rw [htrM]; ring
  have htr' : rip (L.ES E0) E0 = rip (L.ES L.Z) L.Z := by
    conv_lhs => rw [hE0]
    rw [ES_smul, rip_rsmul_left, rip_rsmul_right, ← mul_assoc, ← sq, hs, one_mul]
  have hESZ := span (L.ES L.Z) (L.ES_perp L.hZ)
  rw [Y, hESZ, ← htr', htr, ← sub_smul]
  push_cast; simp

end LocalData

end PansuC2
