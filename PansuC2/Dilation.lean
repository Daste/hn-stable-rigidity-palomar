/-
Dilations on the model (the dilation field D, F(α) = 1 + α arctan α, CKL-JS (5.6),
the derivatives of F) and the model Jacobi computation (CKL-RIG §4.1, CKL-JS (3.4), `LF = −2n`).
-/
module

public import PansuC2.Gauss

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- F(α) = 1 + α arctan α: the dilation profile `F(α) = 1 + α arctan α`. -/
def Fp (α : ℝ) : ℝ := 1 + α * Real.arctan α

/-- `dF/dα = arctan α + α/(1+α²)`. -/
def dFp (α : ℝ) : ℝ := Real.arctan α + α / (1 + α ^ 2)

/-- `d²F/dα² = 2/(1+α²)²`. -/
def d2Fp (α : ℝ) : ℝ := 2 / (1 + α ^ 2) ^ 2

lemma one_add_sq_pos (α : ℝ) : 0 < 1 + α ^ 2 := by positivity

lemma hasDerivAt_Fp (α : ℝ) : HasDerivAt Fp (dFp α) α := by
  have := ((hasDerivAt_id α).mul (Real.hasDerivAt_arctan α)).const_add 1
  refine HasDerivAt.congr_deriv this ?_
  simp [dFp] <;> field_simp <;> ring

lemma hasDerivAt_dFp (α : ℝ) : HasDerivAt dFp (d2Fp α) α := by
  have h1 := Real.hasDerivAt_arctan α
  have h2 : HasDerivAt (fun α : ℝ => α / (1 + α ^ 2)) ((1 * (1 + α ^ 2) - α * (2 * α)) / (1 + α ^ 2) ^ 2) α := by
    have hd : HasDerivAt (fun α : ℝ => 1 + α ^ 2) (2 * α) α := by
      have := ((hasDerivAt_id α).pow 2).const_add 1
      refine HasDerivAt.congr_deriv this ?_; simp
    exact (hasDerivAt_id α).div hd (one_add_sq_pos α).ne'
  refine HasDerivAt.congr_deriv (h1.add h2) ?_
  have := one_add_sq_pos α
  simp only [d2Fp]; field_simp; ring

lemma one_add_tan_sq {u : ℝ} (hu : |u| < Real.pi / 2) : 1 + Real.tan u ^ 2 = 1 / Real.cos u ^ 2 := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  rw [Real.tan_eq_sin_div_cos]; field_simp; linarith [Real.sin_sq_add_cos_sq u]

lemma arctan_tan' {u : ℝ} (hu : |u| < Real.pi / 2) : Real.arctan (Real.tan u) = u := by
  have := abs_lt.mp hu; exact Real.arctan_tan this.1 this.2

/-- F(α) = 1 + α arctan α: `F = 1 + u tan u` when `α = tan u`. -/
lemma Fp_tan {u : ℝ} (hu : |u| < Real.pi / 2) : Fp (Real.tan u) = 1 + u * Real.tan u := by
  rw [Fp, arctan_tan' hu]; ring

/-- the derivatives of F. -/
theorem F_derivatives {u : ℝ} (hu : |u| < Real.pi / 2) :
    dFp (Real.tan u) = u + Real.sin u * Real.cos u ∧ dFp (Real.tan u) = 2 * tP u ∧
    d2Fp (Real.tan u) = 2 * Real.cos u ^ 4 ∧
    Fp (Real.tan u) - Real.tan u * dFp (Real.tan u) = Real.cos u ^ 2 := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  have h1 : dFp (Real.tan u) = u + Real.sin u * Real.cos u := by
    rw [dFp, arctan_tan' hu, one_add_tan_sq hu, Real.tan_eq_sin_div_cos]; field_simp
  refine ⟨h1, by rw [h1, tP_eq]; ring, ?_, ?_⟩
  · rw [d2Fp, one_add_tan_sq hu]; field_simp
  · rw [Fp, dFp, arctan_tan' hu, one_add_tan_sq hu, Real.tan_eq_sin_div_cos]
    field_simp; linear_combination (-(Real.cos u)) * Real.sin_sq_add_cos_sq u

/-- CKL-JS (5.6): the physical speed of `Dil` on `𝒮` is `⟨Dil, N⟩ = cos u + u sin u`. -/
theorem physical_speed_model {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    g1pair (ι u ζ) (Nm u ζ) (Dil (ι u ζ)) = Real.cos u + u * Real.sin u := by
  have h : g1pair (ι u ζ) (Nm u ζ) (Dil (ι u ζ)) = rip (Nm u ζ).1 (ι u ζ).z + (Nm u ζ).2 * (2 * tP u) := by
    have := congrArg Prod.snd (frame_Dil (ι u ζ))
    simp only [frame] at this
    unfold g1pair; rw [this]; rfl
  rw [h]
  simp only [Nm, nuH, ι, smul_smul, rip_smul_smul_unit hζ, tP_eq]
  trig_simp
  linear_combination (Real.cos u + 2 * Real.cos u ^ 3) * Real.sin_sq_add_cos_sq u

/-- CKL-JS (5.6): the normalized speed of `Dil` on `𝒮` is `φ_Dil = F(α)`. -/
theorem normalized_speed_model {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    g1pair (ι u ζ) (Nm u ζ) (Dil (ι u ζ)) / ‖(Nm u ζ).1‖ = Fp ((Nm u ζ).2 / ‖(Nm u ζ).1‖) := by
  rw [alpha_model hu hζ, physical_speed_model hu hζ, norm_Nm_H hu hζ, Fp_tan hu,
    Real.tan_eq_sin_div_cos]
  have hc := (cos_pos_of_abs_lt hu).ne'
  field_simp

/-! ### The model Jacobi computation (CKL-RIG §4.1, CKL-JS (3.4)) -/

end PansuC2
