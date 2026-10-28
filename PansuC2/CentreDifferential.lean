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

public import PansuC2.Centre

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

/-- CKL-RIG (2.11): along a horizontal curve (`t' = −⟨Jz, X⟩`),
`t₀ = t + ⟨Jz₀,z⟩ − t_𝒫(u)` has derivative `⟨J(Xz₀), z⟩ − cos²u ⟨E_u, X⟩`. -/
theorem centre_differential_t {u t : ℝ → ℝ} {z ν : ℝ → V} {X Dν SX : V} {Du : ℝ}
    (hu0 : |u 0| < Real.pi / 2) (hν1 : ‖ν 0‖ = 1) (hX : rip X (ν 0) = 0)
    (hz : HasDerivAt z X 0) (ht : HasDerivAt t (-rip (I • z 0) X) 0)
    (huD : HasDerivAt u Du 0) (hν : HasDerivAt ν Dν 0)
    (hshape : Dν = SX - ((Real.tan (u 0) : ℝ) : ℂ) • Jp (ν 0) X) :
    let z0 := fun s => z s - ((Real.cos (u s) : ℂ) * eJ (u s)) • ν s
    let D := dz0 (u 0) (ν 0) (SX - (X + ((rip X (I • ν 0) : ℝ) : ℂ) • (I • ν 0))) (Du + rip X (I • ν 0))
    HasDerivAt (fun s => t s + rip (I • z0 s) (z s) - tP (u s))
      (rip (I • D) (z 0) - Real.cos (u 0) ^ 2 * (Du + rip X (I • ν 0))) 0 := by
  intro z0 D
  have hz0 : HasDerivAt z0 D 0 := centre_differential_z hu0 hz huD hν hshape
  have hIz0 : HasDerivAt (fun s => I • z0 s) (I • D) 0 := hz0.const_smul I
  have hr := hasDerivAt_rip hIz0 hz
  have htP : HasDerivAt (fun s => tP (u s)) (Du • Real.cos (u 0) ^ 2) 0 :=
    (hasDerivAt_tP (u 0)).scomp 0 huD
  refine HasDerivAt.congr_deriv ((ht.add hr).sub htP) ?_
  -- `−⟨Jz,X⟩ + ⟨Jz₀,X⟩ = −⟨J(z − z₀), X⟩ = −cos²u ⟨Z, X⟩`
  have hdiff : z 0 - z0 0 = ((Real.cos (u 0) : ℂ) * eJ (u 0)) • ν 0 := by simp [z0]
  have key : -rip (I • z 0) X + rip (I • z0 0) X = -(Real.cos (u 0) ^ 2 * rip X (I • ν 0)) := by
    have : rip (I • z 0) X - rip (I • z0 0) X = rip (I • (z 0 - z0 0)) X := by
      simp only [smul_sub, rip_sub_left]
    rw [hdiff, smul_smul] at this
    have e2 : rip ((I * ((Real.cos (u 0) : ℂ) * eJ (u 0))) • ν 0) X =
        Real.cos (u 0) ^ 2 * rip X (I • ν 0) := by
      rw [rip_smul_left, rip_comm X, rip_smul_left]
      have hX' : (inner ℂ (ν 0) X).re = 0 := by
        have := hX; rw [rip_comm] at this; exact this
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
        Complex.I_im, eJ_re, eJ_im, Complex.ofReal_re, Complex.ofReal_im, hX']
      ring
    linarith
  simp only [smul_eq_mul]
  linarith [key]

/-! ### the square identity for the centre energy -/

section Square

variable {ν : V} {m : ℕ} (F : HFrame ν m)

/-- Pointwise data of the square identity for the centre energy: the shape defect `E_𝔖` (a symmetric operator on `ν^⊥`, given
as a map `V → V`), the tilt defect `E_u ∈ ν^⊥`, and the tilt `u`. -/
structure DefectData (ν : V) where
  u : ℝ
  hu : |u| < Real.pi / 2
  ES : V → V
  Eu : V
  hEu : rip Eu ν = 0
  hES : ∀ X, rip X ν = 0 → rip (ES X) ν = 0
  symm : ∀ X Y, rip X ν = 0 → rip Y ν = 0 → rip (ES X) Y = rip X (ES Y)

variable (d : DefectData ν)

/-- `E_a z₀` for the frame vector `E_a` (CKL-RIG (2.8) with `⟨E_u,E_a⟩`). -/
def DZ (a : Fin m) : V := dz0 d.u ν (d.ES (F.E a)) (rip d.Eu (F.E a))

/-- `|D^H_Σ z₀|²`. -/
def DZ2 : ℝ := ∑ a, ‖DZ F d a‖ ^ 2

/-- The centre energy density `𝔢 = |D^H_Σ z₀|² + |E_u|²`. -/
def fe : ℝ := DZ2 F d + ‖d.Eu‖ ^ 2

/-- CKL-RIG (2.9): `|D^H_Σ z₀|² = |cos u E_𝔖|² + |E_u|² + 2cos²u ⟨E_u, E_𝔖 Z⟩`. -/
theorem square_raw (hν : ‖ν‖ = 1) :
    DZ2 F d = F.hs (fun X => (Real.cos d.u : ℂ) • d.ES X) + ‖d.Eu‖ ^ 2 +
      2 * Real.cos d.u ^ 2 * rip d.Eu (d.ES (I • ν)) := by
  set c := Real.cos d.u
  set Z := I • ν
  have hZ : rip Z ν = 0 := rip_I_self ν
  have each : ∀ a, ‖DZ F d a‖ ^ 2 = ‖(c : ℂ) • d.ES (F.E a)‖ ^ 2 + rip d.Eu (F.E a) ^ 2 +
      2 * c ^ 2 * (rip d.Eu (F.E a) * rip (F.E a) (d.ES Z)) := by
    intro a
    have hEa := F.perp a
    have hES := d.hES _ hEa
    simp only [DZ, dz0]
    rw [show -(((c : ℂ) * eJ d.u) • d.ES (F.E a)) - ((rip d.Eu (F.E a) : ℝ) : ℂ) • (eJ (2 * d.u) • Z) =
      -((((c : ℂ) * eJ d.u) • d.ES (F.E a)) + ((rip d.Eu (F.E a) : ℝ) : ℂ) • (eJ (2 * d.u) • Z)) by abel,
      norm_neg, norm_sq_add]
    have n1 : ‖((c : ℂ) * eJ d.u) • d.ES (F.E a)‖ = ‖(c : ℂ) • d.ES (F.E a)‖ := by
      rw [mul_comm, ← smul_smul, norm_eJ_smul]
    have n2 : ‖((rip d.Eu (F.E a) : ℝ) : ℂ) • (eJ (2 * d.u) • Z)‖ ^ 2 = rip d.Eu (F.E a) ^ 2 := by
      have hZ1 : ‖Z‖ = 1 := by simp only [Z]; rw [norm_smul, norm_I, one_mul, hν]
      rw [norm_smul, norm_eJ_smul, hZ1, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
    -- cross term
    have cr : rip (((c : ℂ) * eJ d.u) • d.ES (F.E a)) (((rip d.Eu (F.E a) : ℝ) : ℂ) • (eJ (2 * d.u) • Z)) =
        c ^ 2 * (rip d.Eu (F.E a) * rip (F.E a) (d.ES Z)) := by
      rw [rip_real_smul_right, mul_comm (c : ℂ), ← smul_smul, rip_eJ_smul_smul, rip_real_smul_left]
      rw [show 2 * d.u - d.u = d.u by ring]
      have : rip (d.ES (F.E a)) (eJ d.u • Z) = c * rip (d.ES (F.E a)) Z := by
        simp only [Z, rip, inner_smul_right]
        have hw : (inner ℂ (d.ES (F.E a)) ν).re = 0 := hES
        simp [Complex.mul_re, Complex.mul_im, hw, c] <;> ring
      rw [this, d.symm _ _ hEa hZ]
      ring
    rw [n1, n2, cr]; ring
  simp only [DZ2, each, Finset.sum_add_distrib, HFrame.hs]
  have p1 : ∑ a, rip d.Eu (F.E a) ^ 2 = ‖d.Eu‖ ^ 2 := F.parseval d.hEu
  have p2 : ∑ a, 2 * c ^ 2 * (rip d.Eu (F.E a) * rip (F.E a) (d.ES Z)) =
      2 * c ^ 2 * rip d.Eu (d.ES Z) := by
    rw [← Finset.mul_sum, ← F.rip_expand d.Eu (d.hES Z hZ)]
  rw [p1, p2]

/-- the square identity for the centre energy: `𝔢 = |cos u (E_𝔖 + E_u ⊗ Z)|² + (2 − cos²u)|E_u|²`, where `(E_u⊗Z)X = ⟨Z,X⟩E_u`. -/
theorem square (hν : ‖ν‖ = 1) :
    fe F d = F.hs (fun X => (Real.cos d.u : ℂ) • (d.ES X + rip (I • ν) X • d.Eu)) +
      (2 - Real.cos d.u ^ 2) * ‖d.Eu‖ ^ 2 := by
  have hZ : rip (I • ν) ν = 0 := rip_I_self ν
  have hZ1 : ‖I • ν‖ = 1 := by rw [norm_smul, norm_I, one_mul, hν]
  have each : ∀ a, ‖(Real.cos d.u : ℂ) • (d.ES (F.E a) + rip (I • ν) (F.E a) • d.Eu)‖ ^ 2 =
      ‖(Real.cos d.u : ℂ) • d.ES (F.E a)‖ ^ 2 +
      2 * Real.cos d.u ^ 2 * (rip (I • ν) (F.E a) * rip (F.E a) (d.ES d.Eu)) +
      Real.cos d.u ^ 2 * (rip (I • ν) (F.E a) ^ 2 * ‖d.Eu‖ ^ 2) := by
    intro a
    rw [smul_add, norm_sq_add, rip_real_smul_left, rip_real_smul_right, rip_rsmul_right,
      norm_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, d.symm _ _ (F.perp a) d.hEu]
    ring
  simp only [fe, square_raw F d hν, HFrame.hs, each, Finset.sum_add_distrib]
  have p1 : ∑ a, rip (I • ν) (F.E a) ^ 2 = 1 := by rw [F.parseval hZ, hZ1, one_pow]
  have p2 : ∑ a, rip (I • ν) (F.E a) * rip (F.E a) (d.ES d.Eu) = rip (I • ν) (d.ES d.Eu) :=
    (F.rip_expand (I • ν) (d.hES _ d.hEu)).symm
  have p3 : rip (I • ν) (d.ES d.Eu) = rip d.Eu (d.ES (I • ν)) := by
    rw [← d.symm _ _ hZ d.hEu, rip_comm]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, p1, p2, p3]
  ring

lemma norm_sq_le_two (x y : V) : ‖x‖ ^ 2 ≤ 2 * ‖x + y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 := norm_sq_add (x + y) (-y)
  rw [add_neg_cancel_right, norm_neg, rip_neg_right] at h1
  have h2 : -(2 * rip (x + y) y) ≤ ‖x + y‖ ^ 2 + ‖y‖ ^ 2 := by
    have := abs_rip_le (x + y) y
    nlinarith [(abs_le.mp this).1, sq_nonneg (‖x + y‖ - ‖y‖)]
  nlinarith [sq_nonneg ‖x + y‖, sq_nonneg ‖y‖]

/-- the square identity for the centre energy: `|E_u|² ≤ 𝔢` and `|cos u E_𝔖|² ≤ 2𝔢`. -/
theorem square_bounds (hν : ‖ν‖ = 1) :
    ‖d.Eu‖ ^ 2 ≤ fe F d ∧ F.hs (fun X => (Real.cos d.u : ℂ) • d.ES X) ≤ 2 * fe F d := by
  set c := Real.cos d.u
  have hc1 : c ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq d.u, sq_nonneg (Real.sin d.u)]
  have hsq := square F d hν
  have hnn : 0 ≤ F.hs (fun X => (c : ℂ) • (d.ES X + rip (I • ν) X • d.Eu)) :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have hE := sq_nonneg ‖d.Eu‖
  constructor
  · nlinarith
  · -- `|c E_𝔖 E_a|² ≤ 2|c(E_𝔖 E_a + ⟨Z,E_a⟩E_u)|² + 2c²⟨Z,E_a⟩²|E_u|²`
    have hZ : rip (I • ν) ν = 0 := rip_I_self ν
    have hZ1 : ‖I • ν‖ = 1 := by rw [norm_smul, norm_I, one_mul, hν]
    have p1 : ∑ a, rip (I • ν) (F.E a) ^ 2 = 1 := by rw [F.parseval hZ, hZ1, one_pow]
    have each : ∀ a, ‖(c : ℂ) • d.ES (F.E a)‖ ^ 2 ≤
        2 * ‖(c : ℂ) • (d.ES (F.E a) + rip (I • ν) (F.E a) • d.Eu)‖ ^ 2 +
        2 * (c ^ 2 * (rip (I • ν) (F.E a) ^ 2 * ‖d.Eu‖ ^ 2)) := by
      intro a
      have := norm_sq_le_two ((c : ℂ) • d.ES (F.E a)) ((c : ℂ) • (rip (I • ν) (F.E a) • d.Eu))
      rw [← smul_add] at this
      convert this using 2
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs]
    have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => each a
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, p1] at hs
    simp only [HFrame.hs] at hsq hnn ⊢
    nlinarith

/-! ### the bound |D^H 𝒞|² ≤ 3𝔢 -/

/-- `Θ(E_a 𝒞) = E_a t₀ + ⟨Jz₀, E_a z₀⟩` with `E_a t₀ = ⟨J(E_a z₀), z⟩ − cos²u ⟨E_u, E_a⟩`
(CKL-RIG (2.11)); `z` and `z₀` are the horizontal coordinates of the point and of its centre. -/
def ThetaC (z z0 : V) (a : Fin m) : ℝ :=
  (rip (I • DZ F d a) z - Real.cos d.u ^ 2 * rip d.Eu (F.E a)) + rip (I • z0) (DZ F d a)

/-- the contact component of the centre differential: if `z − z₀ = cos u e^{uJ} ν` (the coordinate formula for the reconstructed centre), then
`Θ(X𝒞) = cos u ⟨J(Xz₀), e^{uJ}ν⟩ − cos²u ⟨E_u, X⟩`. -/
theorem theta_centre {z z0 : V} (hz : z - z0 = ((Real.cos d.u : ℂ) * eJ d.u) • ν) (a : Fin m) :
    ThetaC F d z z0 a = Real.cos d.u * rip (I • DZ F d a) (eJ d.u • ν) -
      Real.cos d.u ^ 2 * rip d.Eu (F.E a) := by
  have : rip (I • DZ F d a) z + rip (I • z0) (DZ F d a) = rip (I • DZ F d a) (z - z0) := by
    rw [rip_sub_right, rip_I_left z0, rip_comm z0]; ring
  rw [hz, ← smul_smul, rip_real_smul_right] at this
  simp only [ThetaC]; linarith

/-- `|D^H_Σ 𝒞|²_{g₁} = Σ_a (|E_a z₀|² + Θ(E_a 𝒞)²)`. -/
def DC2 (z z0 : V) : ℝ := ∑ a, (‖DZ F d a‖ ^ 2 + ThetaC F d z z0 a ^ 2)

/-- the bound |D^H 𝒞|² ≤ 3𝔢: `|D^H_Σ 𝒞|²_{g₁} ≤ 3𝔢`. -/
theorem whole_centre (hν : ‖ν‖ = 1) {z z0 : V} (hz : z - z0 = ((Real.cos d.u : ℂ) * eJ d.u) • ν) :
    DC2 F d z z0 ≤ 3 * fe F d := by
  set c := Real.cos d.u
  have hc0 : 0 ≤ c := (cos_pos_of_abs_lt d.hu).le
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have each : ∀ a, ThetaC F d z z0 a ^ 2 ≤ 2 * ‖DZ F d a‖ ^ 2 + 2 * rip d.Eu (F.E a) ^ 2 := by
    intro a
    rw [theta_centre F d hz a]
    have h1 : |rip (I • DZ F d a) (eJ d.u • ν)| ≤ ‖DZ F d a‖ := by
      have := abs_rip_le (I • DZ F d a) (eJ d.u • ν)
      rwa [norm_smul, norm_I, one_mul, norm_eJ_smul, hν, mul_one] at this
    have h2 : |c * rip (I • DZ F d a) (eJ d.u • ν)| ≤ ‖DZ F d a‖ := by
      rw [abs_mul, abs_of_nonneg hc0]
      nlinarith [abs_nonneg (rip (I • DZ F d a) (eJ d.u • ν))]
    have h3 : |c ^ 2 * rip d.Eu (F.E a)| ≤ |rip d.Eu (F.E a)| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
      have hc2 : c ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (abs_nonneg _) hc2
    have h4 := abs_sub (c * rip (I • DZ F d a) (eJ d.u • ν)) (c ^ 2 * rip d.Eu (F.E a))
    have h5 : |c * rip (I • DZ F d a) (eJ d.u • ν) - c ^ 2 * rip d.Eu (F.E a)| ≤
        ‖DZ F d a‖ + |rip d.Eu (F.E a)| := by linarith
    have h6 := sq_le_sq' (by linarith [abs_nonneg (c * rip (I • DZ F d a) (eJ d.u • ν) -
      c ^ 2 * rip d.Eu (F.E a))]) h5
    rw [sq_abs] at h6
    nlinarith [sq_nonneg (‖DZ F d a‖ - |rip d.Eu (F.E a)|), sq_abs (rip d.Eu (F.E a))]
  have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => each a
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F.parseval d.hEu] at hs
  simp only [DC2, fe, DZ2, Finset.sum_add_distrib]
  nlinarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg ‖DZ F d a‖]

/-- The converse bound (remark after the bound |D^H 𝒞|² ≤ 3𝔢): `cos⁴u |E_u|² ≤ 2|D^H_Σ 𝒞|²_{g₁}`. -/
theorem whole_centre_converse (hν : ‖ν‖ = 1) {z z0 : V}
    (hz : z - z0 = ((Real.cos d.u : ℂ) * eJ d.u) • ν) :
    Real.cos d.u ^ 4 * ‖d.Eu‖ ^ 2 ≤ 2 * DC2 F d z z0 := by
  set c := Real.cos d.u
  have hc0 : 0 ≤ c := (cos_pos_of_abs_lt d.hu).le
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have each : ∀ a, c ^ 4 * rip d.Eu (F.E a) ^ 2 ≤
      2 * (‖DZ F d a‖ ^ 2 + ThetaC F d z z0 a ^ 2) := by
    intro a
    have ht := theta_centre F d hz a
    have h1 : |rip (I • DZ F d a) (eJ d.u • ν)| ≤ ‖DZ F d a‖ := by
      have := abs_rip_le (I • DZ F d a) (eJ d.u • ν)
      rwa [norm_smul, norm_I, one_mul, norm_eJ_smul, hν, mul_one] at this
    -- `c² ⟨E_u,E_a⟩ = c ⟨J E_a z₀, e^{uJ}ν⟩ − Θ_a`
    have e : c ^ 2 * rip d.Eu (F.E a) = c * rip (I • DZ F d a) (eJ d.u • ν) - ThetaC F d z z0 a := by
      linarith
    have h2 : (c * rip (I • DZ F d a) (eJ d.u • ν)) ^ 2 ≤ ‖DZ F d a‖ ^ 2 := by
      rw [mul_pow]
      have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      have hc2 : c ^ 2 ≤ 1 := by nlinarith
      exact (mul_le_of_le_one_left (sq_nonneg _) hc2).trans this
    have : c ^ 4 * rip d.Eu (F.E a) ^ 2 = (c ^ 2 * rip d.Eu (F.E a)) ^ 2 := by ring
    rw [this, e]
    nlinarith [sq_nonneg (c * rip (I • DZ F d a) (eJ d.u • ν) + ThetaC F d z z0 a)]
  have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => each a
  rw [← Finset.mul_sum, F.parseval d.hEu, ← Finset.mul_sum] at hs
  simpa [DC2] using hs

/-- the bound |D^H 𝒞|² ≤ 3𝔢, Euclidean form: with `E_a t₀ = Θ(E_a𝒞) − ⟨Jz₀, E_a z₀⟩`,
`|D^H_Σ t₀|² ≤ 2(1 + |z₀|²)|D^H_Σ𝒞|²_{g₁}`. -/
theorem dt0_bound (z z0 : V) :
    ∑ a, (ThetaC F d z z0 a - rip (I • z0) (DZ F d a)) ^ 2 ≤ 2 * (1 + ‖z0‖ ^ 2) * DC2 F d z z0 := by
  rw [DC2, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := abs_rip_le (I • z0) (DZ F d a)
  rw [norm_smul, norm_I, one_mul] at h
  have h2 : rip (I • z0) (DZ F d a) ^ 2 ≤ ‖z0‖ ^ 2 * ‖DZ F d a‖ ^ 2 := by
    rw [← mul_pow]; exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  nlinarith [sq_nonneg (ThetaC F d z z0 a + rip (I • z0) (DZ F d a)), sq_nonneg ‖z0‖,
    sq_nonneg (ThetaC F d z z0 a), sq_nonneg ‖DZ F d a‖]

end Square

end PansuC2
