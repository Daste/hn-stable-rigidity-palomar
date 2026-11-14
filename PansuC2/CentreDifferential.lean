/-
The centre differential: CKL-RIG (2.8), (2.11), the square identity for the centre energy
(CKL-RIG (2.9)), the bound |D^H 𝒞|² ≤ 3𝔢 and the contact component of the centre differential.

Pointwise setting at a noncharacteristic point `x = (z,t)` of an oriented `C²` hypersurface:
* `ν : V` the horizontal normal (`|ν| = 1`), `u` the tilt (`|u| < π/2`), `Z = Jν`;
* `X ∈ 𝒟 ∩ T_xΣ`, i.e. `X ∈ V` with `⟨X,ν⟩ = 0`;
* `Du = Xu`, `Dν = ∇^𝒟_X ν_H`, and the horizontal shape operator `𝔖`, related by the definition of 𝔖
  (`Dν = 𝔖X − α J'X`, which is the horizontal shape operator of a level set; here a hypothesis);
* `E_𝔖 = 𝔖 − (Id + Z⊗Z)`, and `⟨E_u, X⟩ = Xu + ⟨Z,X⟩` (CKL-RIG (2.7)).
For the derivative statements, `z(s), t(s), u(s), ν(s)` are the values along a `C¹` curve in Σ
with horizontal velocity `X` at `s = 0`.
-/
module

public import PansuC2.Basic
public import PansuC2.Model

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma hasDerivAt_rip {f g : ℝ → V} {f' g' : V} {s : ℝ} (hf : HasDerivAt f f' s)
    (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s => rip (f s) (g s)) (rip (f s) g' + rip f' (g s)) s := by
  have h := HasDerivAt.inner ℂ hf hg
  have := (Complex.reCLM.hasFDerivAt (x := inner ℂ (f s) (g s))).comp_hasDerivAt s h
  simp only [Complex.reCLM_apply, map_add] at this
  exact this

/-- `d/du (cos u e^{uJ}) = J e^{2uJ}` (proof of CKL-RIG (2.8), (2.11)). -/
lemma hasDerivAt_centre_coeff (v : ℝ) :
    HasDerivAt (fun v : ℝ => (Real.cos v : ℂ) * eJ v) (I * eJ (2 * v)) v := by
  have e : (fun v : ℝ => (Real.cos v : ℂ) * eJ v) =
      fun v : ℝ => ((Real.cos v ^ 2 : ℝ) : ℂ) + ((Real.sin v * Real.cos v : ℝ) : ℂ) * I := by
    funext v; apply Complex.ext <;> trig_simp <;> ring
  rw [e]
  have h1 : HasDerivAt (fun u : ℝ => Real.cos u ^ 2) (2 * Real.cos v * (-Real.sin v)) v := by
    refine HasDerivAt.congr_deriv ((Real.hasDerivAt_cos v).pow 2) ?_; simp
  have h2 : HasDerivAt (fun u : ℝ => Real.sin u * Real.cos u)
      (Real.cos v * Real.cos v + Real.sin v * (-Real.sin v)) v :=
    (Real.hasDerivAt_sin v).mul (Real.hasDerivAt_cos v)
  refine HasDerivAt.congr_deriv (h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)) ?_
  apply Complex.ext <;> trig_simp <;> trig_close

lemma rip_eJ_smul_smul (a b : ℝ) (x y : V) : rip (eJ a • x) (eJ b • y) = rip x (eJ (b - a) • y) := by
  simp only [rip, inner_smul_left, inner_smul_right, ← mul_assoc, ← eJ_neg, ← eJ_add, ← sub_eq_add_neg]

/-- `J'X = JX + ⟨X,Z⟩ ν` (`⟨JX,ν⟩ = −⟨X,Z⟩`). -/
lemma Jp_eq (ν X : V) : Jp ν X = I • X + ((rip X (I • ν) : ℝ) : ℂ) • ν := by
  rw [Jp, rip_I_nu]; push_cast; rw [neg_smul, sub_neg_eq_add]

/-- The model operator (proof of CKL-RIG (2.8), (2.11)):
`cos u e^{uJ}(Id + Z⊗Z − αJ')X = X + ⟨X,Z⟩ e^{2uJ} Z`. -/
lemma model_operator {u : ℝ} (hu : |u| < Real.pi / 2) (ν X : V) :
    ((Real.cos u : ℂ) * eJ u) • (X + ((rip X (I • ν) : ℝ) : ℂ) • (I • ν) -
      ((Real.tan u : ℝ) : ℂ) • Jp ν X) =
      X + ((rip X (I • ν) : ℝ) : ℂ) • (eJ (2 * u) • (I • ν)) := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  rw [Jp_eq, Real.tan_eq_sin_div_cos]
  simp only [smul_add, smul_sub, smul_smul]
  match_scalars <;> apply Complex.ext <;> trig_simp <;> field_simp <;>
    trig_close

/-- The value of `X z₀` given by CKL-RIG (2.8). -/
def dz0 (u : ℝ) (ν : V) (ESX : V) (EuX : ℝ) : V :=
  -(((Real.cos u : ℂ) * eJ u) • ESX) - ((EuX : ℝ) : ℂ) • (eJ (2 * u) • (I • ν))

/-- CKL-RIG (2.8), algebraic part: with `Dν = 𝔖X − αJ'X`,
`X − (Xu) e^{2uJ}Z − cos u e^{uJ} Dν = −cos u e^{uJ} E_𝔖X − ⟨E_u,X⟩ e^{2uJ} Z`. -/
lemma dz0_algebra {u : ℝ} (hu : |u| < Real.pi / 2) (ν X SX Dν : V) (Du : ℝ)
    (hshape : Dν = SX - ((Real.tan u : ℝ) : ℂ) • Jp ν X) :
    X - ((Du : ℝ) : ℂ) • (eJ (2 * u) • (I • ν)) - ((Real.cos u : ℂ) * eJ u) • Dν =
      dz0 u ν (SX - (X + ((rip X (I • ν) : ℝ) : ℂ) • (I • ν))) (Du + rip X (I • ν)) := by
  have hm := model_operator hu ν X
  rw [hshape, dz0]
  have e : SX - ((Real.tan u : ℝ) : ℂ) • Jp ν X = (SX - (X + ((rip X (I • ν) : ℝ) : ℂ) • (I • ν))) +
      (X + ((rip X (I • ν) : ℝ) : ℂ) • (I • ν) - ((Real.tan u : ℝ) : ℂ) • Jp ν X) := by abel
  rw [e, smul_add, hm]
  push_cast
  rw [add_smul]
  abel

/-- CKL-RIG (2.8): the derivative of `z₀ = z − cos u e^{uJ} ν_H` along a curve
with horizontal velocity `X`. -/
theorem centre_differential_z {u : ℝ → ℝ} {z ν : ℝ → V} {X Dν SX : V} {Du : ℝ}
    (hu0 : |u 0| < Real.pi / 2)
    (hz : HasDerivAt z X 0) (huD : HasDerivAt u Du 0) (hν : HasDerivAt ν Dν 0)
    (hshape : Dν = SX - ((Real.tan (u 0) : ℝ) : ℂ) • Jp (ν 0) X) :
    HasDerivAt (fun s => z s - ((Real.cos (u s) : ℂ) * eJ (u s)) • ν s)
      (dz0 (u 0) (ν 0) (SX - (X + ((rip X (I • ν 0) : ℝ) : ℂ) • (I • ν 0))) (Du + rip X (I • ν 0))) 0 := by
  have hc : HasDerivAt (fun s => (Real.cos (u s) : ℂ) * eJ (u s)) (Du • (I * eJ (2 * u 0))) 0 :=
    (hasDerivAt_centre_coeff (u 0)).scomp 0 huD
  have := hz.sub (hc.smul hν)
  refine HasDerivAt.congr_deriv this ?_
  rw [← dz0_algebra hu0 (ν 0) X SX Dν Du hshape]
  simp only [Complex.real_smul]
  module

end PansuC2
