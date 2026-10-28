/-
CKL-RIG Proposition 2.1 and CKL-JS Corollary 3.2: the horizontal shape operator and the tilt gradient of the unit Pansu
surface, computed in the meridian chart.

A tangent vector of `𝒮` at `ι(u,ζ)` is the velocity of `s ↦ ι(u + s a, ζ + s w)` with
`a ∈ ℝ` and `w ∈ T_ζ 𝕊^{2n−1}` (we differentiate the obvious extension of `ι`, which is linear in
`ζ`; derivatives along the sphere agree with those of any extension). It is horizontal and tangent
to the sphere iff the complex inner product `⟪ζ,w⟫ = 0` (`Xc_horizontal_iff`), i.e. iff
`X ∈ 𝒟 ∩ T𝒮`. The horizontal connection `∇^𝒟` is componentwise differentiation of the frame
coordinates (the normal data (tilt, horizontal normal)), so `∇^𝒟_X ν_H` is the derivative of `s ↦ ν_H(ι(u+sa, ζ+sw))`.
-/
module

public import PansuC2.Model

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `ν_H = e^{-2iu}ζ`, extended off the sphere. -/
lemma nuH_def (u : ℝ) (ζ : V) : nuH u ζ = eJ (-(2 * u)) • ζ := rfl

/-- The chart tangent vector in direction `(a, w)`: `X = a ∂_uι + dι(w)` (coordinates). -/
def Xc (u a : ℝ) (ζ w : V) : V × ℝ := a • dιu u ζ + dιw u w

/-- Its horizontal part `X_H = −a Z + cos u e^{−iu} w`. -/
lemma Xc_fst (u a : ℝ) (ζ w : V) :
    (Xc u a ζ w).1 = (a : ℂ) • (-(Zm u ζ)) + ((Real.cos u : ℂ) * eJ (-u)) • w := by
  simp only [Xc, dιu, dιw, Zm, nuH, Prod.fst_add, Prod.smul_fst, smul_smul, ← neg_smul]
  rw [← Complex.coe_smul, smul_smul]; ring_nf

lemma hasDerivAt_eJ_affine (u a : ℝ) :
    HasDerivAt (fun s : ℝ => eJ (-(2 * (u + s * a)))) (((-2 * a : ℝ) : ℂ) * I * eJ (-(2 * u))) 0 := by
  simp only [eJ_eq_exp]
  have h1 : HasDerivAt (fun s : ℝ => (((-(2 * (u + s * a))) : ℝ) : ℂ)) (((-2 * a : ℝ)) : ℂ) 0 := by
    have : HasDerivAt (fun s : ℝ => -(2 * (u + s * a))) (-2 * a) 0 := by
      have := (((hasDerivAt_id (0:ℝ)).mul_const a).const_add u).const_mul 2 |>.neg
      refine HasDerivAt.congr_deriv this ?_
      simp
    exact this.ofReal_comp
  have h2 := (h1.mul_const I).cexp
  refine HasDerivAt.congr_deriv h2 ?_
  simp; ring

/-- The derivative of `ν_H` along the chart direction `(a, w)`. -/
def Dnu (u a : ℝ) (ζ w : V) : V :=
  (((-2 * a : ℝ) : ℂ) * I * eJ (-(2 * u))) • ζ + eJ (-(2 * u)) • w

lemma hasDerivAt_nuH (u a : ℝ) (ζ w : V) :
    HasDerivAt (fun s : ℝ => nuH (u + s * a) (ζ + s • w)) (Dnu u a ζ w) 0 := by
  have hc := hasDerivAt_eJ_affine u a
  have hf : HasDerivAt (fun s : ℝ => ζ + s • w) w 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add ζ
    simpa using this
  have := hc.smul hf
  refine HasDerivAt.congr_deriv this ?_
  simp [Dnu, add_comm]

lemma hasDerivAt_Xc (u a : ℝ) (ζ w : V) :
    HasDerivAt (fun s : ℝ => toProd (ι (u + s * a) (ζ + s • w))) (Xc u a ζ w) 0 := by
  have hu : HasDerivAt (fun s : ℝ => u + s * a) a 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add u
    simpa using this
  have hc : HasDerivAt (fun s : ℝ => (Real.cos (u + s * a) : ℂ) * eJ (-(u + s * a)))
      (a • (-I * eJ (-(2 * u)))) 0 := by
    have h := (hasDerivAt_chart_coeff (u + 0 * a)).scomp (0 : ℝ) hu
    rw [zero_mul, add_zero] at h
    exact h
  have hf : HasDerivAt (fun s : ℝ => ζ + s • w) w 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add ζ
    simpa using this
  have ht : HasDerivAt (fun s : ℝ => tP (u + s * a)) (a • Real.cos u ^ 2) 0 := by
    have h := (hasDerivAt_tP (u + 0 * a)).scomp (0 : ℝ) hu
    rw [zero_mul, add_zero] at h
    exact h
  simp only [toProd, ι]
  refine HasDerivAt.congr_deriv ((hc.smul hf).prodMk ht) ?_
  simp only [Xc, dιu, dιw]
  ext
  · simp only [zero_mul, add_zero, Prod.fst_add, Prod.smul_fst]
    simp [add_comm]
    rw [← smul_assoc, Complex.real_smul]
  · simp

variable {ζ : V}

/-- `Θ(X) = cos²u Im⟪ζ,w⟫`: so `X` is horizontal iff `Im⟪ζ,w⟫ = 0`. -/
lemma Θ_Xc (hζ : ‖ζ‖ = 1) (u a : ℝ) (w : V) :
    Θ (ι u ζ) (Xc u a ζ w) = Real.cos u ^ 2 * (inner ℂ ζ w).im := by
  have h1 : Θ (ι u ζ) (Xc u a ζ w) = a * Θ (ι u ζ) (dιu u ζ) + Θ (ι u ζ) (dιw u w) := by
    simp only [Θ, Xc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      rip_add_right, rip_rsmul_right]; ring
  rw [h1, Θ_dιu hζ, mul_zero, zero_add]
  simp only [Θ, ι, dιw, smul_smul, rip_smul_smul]
  trig_simp
  linear_combination (inner ℂ ζ w).im * Real.cos u ^ 2 * Real.sin_sq_add_cos_sq u

/-- `X ∈ 𝒟 ∩ T𝒮` iff `⟪ζ,w⟫ = 0` (tangent to the sphere: `Re`, horizontal: `Im`). -/
lemma Xc_horizontal_iff (hζ : ‖ζ‖ = 1) {u : ℝ} (hu : |u| < Real.pi / 2) (a : ℝ) (w : V) :
    (rip ζ w = 0 ∧ Θ (ι u ζ) (Xc u a ζ w) = 0) ↔ inner ℂ ζ w = 0 := by
  rw [Θ_Xc hζ]
  have hc : Real.cos u ^ 2 ≠ 0 := (pow_pos (cos_pos_of_abs_lt hu) 2).ne'
  constructor
  · rintro ⟨h1, h2⟩
    apply Complex.ext
    · exact h1
    · simpa [hc] using h2
  · intro h
    refine ⟨by simp [rip, h], by simp [h]⟩

variable {w : V}

lemma inner_w_zeta (hw : inner ℂ ζ w = 0) : inner ℂ w ζ = 0 := by
  rw [← inner_conj_symm, hw, map_zero]

/-- `⟨X_H, Z⟩ = −a`. -/
lemma rip_Xc_Zm (hζ : ‖ζ‖ = 1) (hw : inner ℂ ζ w = 0) (u a : ℝ) :
    rip (Xc u a ζ w).1 (Zm u ζ) = -a := by
  rw [Xc_fst, rip_add_left, rip_smul_left, rip_smul_left, inner_neg_left]
  have h1 : inner ℂ (Zm u ζ) (Zm u ζ) = 1 := inner_self_unit (norm_Zm hζ u)
  have h2 : inner ℂ w (Zm u ζ) = 0 := by
    simp [Zm, nuH, inner_smul_right, inner_w_zeta hw]
  rw [h1, h2]; simp

/-- `⟨X_H, ν_H⟩ = 0`: chart vectors with `⟪ζ,w⟫ = 0` lie in `ν_H^⊥ = 𝒟 ∩ T𝒮`. -/
lemma rip_Xc_nuH (hζ : ‖ζ‖ = 1) (hw : inner ℂ ζ w = 0) (u a : ℝ) :
    rip (Xc u a ζ w).1 (nuH u ζ) = 0 := by
  rw [Xc_fst, rip_add_left, rip_smul_left, rip_smul_left, inner_neg_left]
  have h1 : inner ℂ (Zm u ζ) (nuH u ζ) = -I := by
    simp only [Zm, inner_smul_left, inner_self_unit (norm_nuH hζ u)]; simp
  have h2 : inner ℂ w (nuH u ζ) = 0 := by
    simp [nuH, inner_smul_right, inner_w_zeta hw]
  rw [h1, h2]; simp

/-- `⟨J X_H, ν_H⟩ = a`. -/
lemma rip_I_Xc_nuH (hζ : ‖ζ‖ = 1) (hw : inner ℂ ζ w = 0) (u a : ℝ) :
    rip (I • (Xc u a ζ w).1) (nuH u ζ) = a := by
  rw [rip_I_nu, ← Zm, rip_Xc_Zm hζ hw]; ring

/-- CKL-RIG Proposition 2.1 in the form the definition of 𝔖: `∇^𝒟_X ν_H + α J'X = X + ⟨X,Z⟩ Z`, i.e.
`𝔖 = Id + Z ⊗ Z` with `α = tan u`. -/
theorem shape_model (hζ : ‖ζ‖ = 1) (hw : inner ℂ ζ w = 0) {u : ℝ} (hu : |u| < Real.pi / 2)
    (a : ℝ) :
    Dnu u a ζ w + ((Real.tan u : ℝ) : ℂ) • Jp (nuH u ζ) (Xc u a ζ w).1 =
      (Xc u a ζ w).1 + ((rip (Xc u a ζ w).1 (Zm u ζ) : ℝ) : ℂ) • Zm u ζ := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  rw [Jp, rip_I_Xc_nuH hζ hw, rip_Xc_Zm hζ hw, Xc_fst]
  simp only [Dnu, Zm, nuH, smul_add, smul_sub, smul_neg, smul_smul]
  rw [Real.tan_eq_sin_div_cos]
  match_scalars <;> apply Complex.ext <;> trig_simp <;> field_simp <;> ring_nf <;>
    nlinarith [Real.sin_sq_add_cos_sq u]

/-- CKL-RIG Proposition 2.1: the horizontal shape operator (symmetric part of `X ↦ ∇^𝒟_X ν_H` on
`𝒟 ∩ T𝒮`) is `Id + Z ⊗ Z`:
`½(⟨∇_X ν_H, Y⟩ + ⟨∇_Y ν_H, X⟩) = ⟨X,Y⟩ + ⟨X,Z⟩⟨Y,Z⟩`. -/
theorem shapeForm_model (hζ : ‖ζ‖ = 1) {u : ℝ} (hu : |u| < Real.pi / 2) {a b : ℝ} {w w' : V}
    (hw : inner ℂ ζ w = 0) (hw' : inner ℂ ζ w' = 0) :
    (rip (Dnu u a ζ w) (Xc u b ζ w').1 + rip (Dnu u b ζ w') (Xc u a ζ w).1) / 2 =
      rip (Xc u a ζ w).1 (Xc u b ζ w').1 +
        rip (Xc u a ζ w).1 (Zm u ζ) * rip (Xc u b ζ w').1 (Zm u ζ) := by
  set X := (Xc u a ζ w).1
  set Y := (Xc u b ζ w').1
  have eX : Dnu u a ζ w = X + ((rip X (Zm u ζ) : ℝ) : ℂ) • Zm u ζ -
      ((Real.tan u : ℝ) : ℂ) • Jp (nuH u ζ) X := by
    rw [← shape_model hζ hw hu a]; abel
  have eY : Dnu u b ζ w' = Y + ((rip Y (Zm u ζ) : ℝ) : ℂ) • Zm u ζ -
      ((Real.tan u : ℝ) : ℂ) • Jp (nuH u ζ) Y := by
    rw [← shape_model hζ hw' hu b]; abel
  have hX : rip X (nuH u ζ) = 0 := rip_Xc_nuH hζ hw u a
  have hY : rip Y (nuH u ζ) = 0 := rip_Xc_nuH hζ hw' u b
  rw [eX, eY]
  simp only [rip_sub_left, rip_add_left, rip_real_smul_left]
  rw [rip_Jp hY, rip_Jp hX, rip_I_left X Y, rip_comm X (I • Y), rip_comm Y X, rip_comm (Zm u ζ) X,
    rip_comm (Zm u ζ) Y]
  ring

/-- CKL-RIG Proposition 2.1: `𝔖 Z = 2Z` (the direction `Z = −∂_uι` is `(a,w) = (−1,0)`) ... -/
lemma Zm_eq_Xc (u : ℝ) (ζ : V) : (Xc u (-1) ζ 0).1 = Zm u ζ := by
  rw [Xc_fst]; simp

/-- ... and `𝔖 = Id` on `𝒟^ℂ_Σ` (directions `(0,w)`, `⟪ζ,w⟫ = 0`): `⟨X, Z⟩ = 0` there. -/
lemma rip_DC_Z (hζ : ‖ζ‖ = 1) (hw : inner ℂ ζ w = 0) (u : ℝ) :
    rip (Xc u 0 ζ w).1 (Zm u ζ) = 0 := by
  rw [rip_Xc_Zm hζ hw]; simp

/-- CKL-RIG Proposition 2.1 and CKL-JS Corollary 3.2: `∇^H_Σ u = −Z`. The vector `−Z` lies in `𝒟 ∩ T𝒮` (it is the chart vector
`(a,w) = (1,0)`), and for every `X = (a,w) ∈ 𝒟 ∩ T𝒮` the derivative of `u` along `X` equals `⟨−Z, X⟩`.
(`X` is the velocity of `s ↦ ι(u + sa, ζ + sw)` by `hasDerivAt_Xc`, along which `u` moves with
speed `a`.) -/
theorem grad_u_model (hζ : ‖ζ‖ = 1) (hw : inner ℂ ζ w = 0) (u a : ℝ) :
    (Xc u 1 ζ 0).1 = -Zm u ζ ∧ Θ (ι u ζ) (Xc u 1 ζ 0) = 0 ∧
    rip (-Zm u ζ) (Xc u a ζ w).1 = a := by
  refine ⟨by rw [Xc_fst]; simp, by rw [Θ_Xc hζ]; simp, ?_⟩
  · rw [rip_neg_left, rip_comm, rip_Xc_Zm hζ hw]; ring

end PansuC2
