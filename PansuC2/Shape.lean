/-
the horizontal shape operator of a level set (the horizontal shape operator), level-set form.

Σ = {f = 0} near `p`, `f` of class `C²` on `V × ℝ` (coordinates of `ℍⁿ`). For `X ∈ V` let
`X̃` be the left-invariant horizontal field with frame coordinates `(X,0)` (`liField X`), and
`X̃f = df(X̃)`. The horizontal gradient satisfies `⟨∇_H f, Y⟩ = Ỹf` for constant `Y`, so
`⟨ν_H, Y⟩ = Ỹf / |∇_H f|`; we write `G` for `|∇_H f|` (any function differentiable at `p`
with `G(p) ≠ 0`), and `Tf = df(0,1)`.

Results:
* `XYf_sub_YXf`: `X̃Ỹf − ỸX̃f = [X̃,Ỹ]f = −2⟨JX,Y⟩ Tf` (symmetric second derivatives);
* `nabla_nu_pair`: for `Y ∈ 𝒟∩T_pΣ` (`Ỹf(p) = 0`), `⟨∇_X ν_H, Y⟩ = X̃Ỹf/|∇_H f|`
  (the shape operator of a level set, first formula);
* `shape_antisymm`: the antisymmetric part is `−α⟨JX,Y⟩ = −α⟨J'X,Y⟩`, `α = Tf/|∇_H f|`, which
  is the definition of 𝔖.
-/
module

public import PansuC2.Boundary

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `X̃f`. -/
def lieDer (X : V) (f : V × ℝ → ℝ) (q : V × ℝ) : ℝ := fderiv ℝ f q (liField X q)

lemma differentiable_liField (X : V) : Differentiable ℝ (liField X) := by
  rw [liField_eq]
  exact (liLin X).differentiable.const_add _

/-- `X̃(Ỹf)(p) = D²f(p)(X̃p, Ỹp) + Df(p)(DỸ(p) X̃p)`. -/
lemma fderiv_lieDer {f : V × ℝ → ℝ} {p : V × ℝ} (hf : ContDiffAt ℝ 2 f p) (X Y : V) :
    fderiv ℝ (lieDer Y f) p (liField X p) =
      fderiv ℝ f p (liLin Y (liField X p)) + fderiv ℝ (fderiv ℝ f) p (liField X p) (liField Y p) := by
  have hc : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := fderiv_clm_apply hc (differentiable_liField Y p)
  unfold lieDer
  rw [h, fderiv_liField]
  simp

/-- `X̃Ỹf − ỸX̃f = −2⟨JX,Y⟩ Tf` at a point where `f` is `C²` (proof of the horizontal shape operator of a level set). -/
theorem XYf_sub_YXf {f : V × ℝ → ℝ} {p : V × ℝ} (hf : ContDiffAt ℝ 2 f p) (X Y : V) :
    fderiv ℝ (lieDer Y f) p (liField X p) - fderiv ℝ (lieDer X f) p (liField Y p) =
      -2 * rip (I • X) Y * fderiv ℝ f p (0, 1) := by
  rw [fderiv_lieDer hf, fderiv_lieDer hf]
  have hsym := (hf.isSymmSndFDerivAt (by simp [minSmoothness])) (liField X p) (liField Y p)
  have hb := bracket_liField X Y p
  simp only [bracket, fderiv_liField] at hb
  have : fderiv ℝ f p (liLin Y (liField X p)) - fderiv ℝ f p (liLin X (liField Y p)) =
      fderiv ℝ f p ((0 : V), -2 * rip (I • X) Y) := by
    rw [← map_sub, hb]
  have h2 : fderiv ℝ f p ((0 : V), -2 * rip (I • X) Y) = -2 * rip (I • X) Y * fderiv ℝ f p (0, 1) := by
    rw [show ((0 : V), -2 * rip (I • X) Y) = (-2 * rip (I • X) Y) • ((0 : V), (1 : ℝ)) by
      simp, map_smul, smul_eq_mul]
  linarith

/-- the shape operator of a level set, first formula: if `Ỹf(p) = 0` (`Y ∈ 𝒟 ∩ T_pΣ`), the derivative along `X̃`
of `⟨ν_H, Y⟩ = Ỹf/G` at `p` is `X̃Ỹf(p)/G(p)`. -/
theorem nabla_nu_pair {f G : V × ℝ → ℝ} {p : V × ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hG : DifferentiableAt ℝ G p) (hG0 : G p ≠ 0) (X Y : V) (hY : lieDer Y f p = 0) :
    fderiv ℝ (fun q => lieDer Y f q / G q) p (liField X p) =
      fderiv ℝ (lieDer Y f) p (liField X p) / G p := by
  have hc : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (lieDer Y f) p := by
    unfold lieDer
    exact hc.clm_apply (differentiable_liField Y p)
  have e : (fun q => lieDer Y f q / G q) = fun q => lieDer Y f q * (G q)⁻¹ := by
    funext q; rw [div_eq_mul_inv]
  have hGi : DifferentiableAt ℝ (fun q => (G q)⁻¹) p := hG.inv hG0
  rw [e, fderiv_fun_mul hd hGi, hY]
  simp [div_eq_mul_inv, mul_comm]

/-- the horizontal shape operator of a level set, the definition of 𝔖: with `α = Tf/|∇_H f|` and `X, Y ∈ 𝒟∩T_pΣ`, the antisymmetric part of
`(X,Y) ↦ ⟨∇_X ν_H, Y⟩` is `−α⟨JX,Y⟩ = −α⟨J'X,Y⟩`; hence `⟨∇_Xν_H,Y⟩ = ⟨𝔖X,Y⟩ − α⟨J'X,Y⟩`. -/
theorem shape_antisymm {f G : V × ℝ → ℝ} {p : V × ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hG : DifferentiableAt ℝ G p) (hG0 : G p ≠ 0) (X Y : V)
    (hX : lieDer X f p = 0) (hY : lieDer Y f p = 0) :
    (fderiv ℝ (fun q => lieDer Y f q / G q) p (liField X p) -
      fderiv ℝ (fun q => lieDer X f q / G q) p (liField Y p)) / 2 =
      -(fderiv ℝ f p (0, 1) / G p) * rip (I • X) Y := by
  rw [nabla_nu_pair hf hG hG0 X Y hY, nabla_nu_pair hf hG hG0 Y X hX, div_sub_div_same,
    XYf_sub_YXf hf]
  field_simp

/-- The compression: for `Y ⊥ ν`, `⟨JX,Y⟩ = ⟨J'X,Y⟩` (so the antisymmetric part is `−α⟨J'X,Y⟩`). -/
lemma rip_I_eq_Jp {ν X Y : V} (hY : rip Y ν = 0) : rip (I • X) Y = rip (Jp ν X) Y :=
  (rip_Jp hY).symm

end PansuC2
