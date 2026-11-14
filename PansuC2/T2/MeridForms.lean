/-
T2, step R4b (pointwise part): **the densities of the Jacobi form in the meridian chart.**

In the meridian chart `w ↦ ι(u, ζ)`, `(u, ζ) = (|w| − π/2, w/|w|)`, of the unit Pansu sphere
(normal `modelNormal a`), at every point (all are noncharacteristic):
* `model_shapeSqC_merid`: `|𝔖|² = 2n + 2` (CKL-RIG Proposition 2.1, `𝔖 = Id + Z ⊗ Z`);
* `model_ZuC_merid`: `Zu = −1`;
* `model_qC_merid`: the Jacobi potential `q = (2n − 2)/cos²u` (CKL-JS (3.4));
* `gradPair_merid`: if `f ∘ φ = φ̃ ∘ polarB` for a jointly `C¹` function `φ̃(u, ζ)`, then
  `|∇^H_Σ f|² = (∂_u φ̃)² + |∇_b φ̃|²/cos²u` (`∇_b = CR.horGrad`, the CR gradient of the sphere).
-/
module

public import PansuC2.T2.ModelBall
public import PansuC2.T2.Slice
public import PansuC2.ChartCalculus

@[expose] public section

open Complex Filter Topology Set Function

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

namespace MB

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

lemma tiltOf_Nm {u : ℝ} (hu : |u| < Real.pi / 2) (ζ : V) : tiltOf (Nm u ζ) = u := by
  have h := abs_lt.mp hu
  simp only [tiltOf, Nm]
  exact Real.arcsin_sin (by linarith) (by linarith)

lemma Zm_mem_horSpace {u : ℝ} (ζ : V) : Zm u ζ ∈ horSpace (Nm u ζ) := by
  rw [mem_horSpace]
  simp only [Nm, Zm, rip_real_smul_left]
  rw [rip_comm, rip_I_self, mul_zero]

lemma rip_Zm_NmH (u : ℝ) (ζ : V) : rip (Zm u ζ) (Nm u ζ).1 = 0 := by
  rw [rip_comm]; exact mem_horSpace.mp (Zm_mem_horSpace ζ)

section Chart

variable (a : Heis V) {w : V}

/-- The tilt along the meridian chart is `u = |w| − π/2`. -/
lemma tiltC_meridChart (hw : w ∈ bigDom) :
    tiltC (meridChart a) (modelNormal a) =ᶠ[𝓝 w] fun w' => (polarB w').1 := by
  filter_upwards [isOpen_bigDom.mem_nhds hw] with x hx
  rw [tiltC, modelNormal_meridChart a hx, tiltOf_Nm (abs_polarB_fst_lt hx)]

lemma nuC_meridChart_apply (hw : w ∈ bigDom) :
    nuC (meridChart a) (modelNormal a) w = nuH (polarB w).1 (polarB w).2 := by
  rw [nuC, modelNormal_meridChart a hw, nuOf_Nm (abs_polarB_fst_lt hw)
    (norm_polarB_snd (ne_zero_of_mem_bigDom hw))]

/-- `Zu = −1` in the meridian chart. -/
theorem model_ZuC_merid (hw : w ∈ bigDom) : ZuC (meridChart a) (modelNormal a) w = -1 := by
  have h0 := ne_zero_of_mem_bigDom hw
  set u := (polarB w).1
  set ζ := (polarB w).2
  have hζ : ‖ζ‖ = 1 := norm_polarB_snd h0
  have hI : I • nuC (meridChart a) (modelNormal a) w = Zm u ζ := by
    rw [nuC_meridChart_apply a hw]; rfl
  have hu' : uDer (meridChart a) (modelNormal a) w =
      (ContinuousLinearMap.fst ℝ ℝ V).comp (fderiv ℝ polarB w) := by
    rw [uDer, (tiltC_meridChart a hw).fderiv_eq]
    exact fderiv_comp w (ContinuousLinearMap.fst ℝ ℝ V).differentiableAt
      ((contDiffAt_polarB h0).differentiableAt (by simp)) |>.trans (by
        rw [ContinuousLinearMap.fderiv])
  rw [ZuC, hI, hu']
  obtain ⟨hX, hin⟩ := lift_meridChart a hw (Zm_mem_horSpace (u := u) ζ)
  set x := fderiv ℝ polarB w (lift (meridChart a) w (Zm u ζ))
  have h := rip_Xc_Zm hζ hin u x.1
  rw [hX, rip_self, norm_Zm hζ] at h
  show x.1 = -1
  linarith

/-- `⟨𝔖X, Y⟩ = ⟨X, Y⟩ + ⟨X, Z⟩⟨Y, Z⟩` in the meridian chart. -/
lemma model_shapeForm_merid (hw : w ∈ bigDom) {X Y : V}
    (hX : X ∈ horSpace (Nm (polarB w).1 (polarB w).2))
    (hY : Y ∈ horSpace (Nm (polarB w).1 (polarB w).2)) :
    shapeForm (meridChart a) (modelNormal a) w X Y =
      rip X Y + rip X (Zm (polarB w).1 (polarB w).2) * rip Y (Zm (polarB w).1 (polarB w).2) := by
  have h0 := ne_zero_of_mem_bigDom hw
  set u := (polarB w).1
  set ζ := (polarB w).2
  have hu : |u| < Real.pi / 2 := abs_polarB_fst_lt hw
  have hζ : ‖ζ‖ = 1 := norm_polarB_snd h0
  have hdν : fderiv ℝ (nuC (meridChart a) (modelNormal a)) w =
      (fderiv ℝ nuMap (polarB w)).comp (fderiv ℝ polarB w) := by
    rw [(nuC_meridChart a hw).fderiv_eq]
    exact fderiv_comp w (contDiff_nuMap.differentiable (by simp) _)
      ((contDiffAt_polarB h0).differentiableAt (by simp))
  obtain ⟨hX', hinX⟩ := lift_meridChart a hw hX
  obtain ⟨hY', hinY⟩ := lift_meridChart a hw hY
  set x := fderiv ℝ polarB w (lift (meridChart a) w X)
  set y := fderiv ℝ polarB w (lift (meridChart a) w Y)
  have eX : fderiv ℝ (nuC (meridChart a) (modelNormal a)) w (lift (meridChart a) w X) =
      Dnu u x.1 ζ x.2 := by
    rw [hdν, ContinuousLinearMap.comp_apply]
    change fderiv ℝ nuMap (polarB w) x = _
    have ex : x = (x.1, x.2) := rfl
    rw [ex, fderiv_nuMap_apply]
  have eY : fderiv ℝ (nuC (meridChart a) (modelNormal a)) w (lift (meridChart a) w Y) =
      Dnu u y.1 ζ y.2 := by
    rw [hdν, ContinuousLinearMap.comp_apply]
    change fderiv ℝ nuMap (polarB w) y = _
    have ey : y = (y.1, y.2) := rfl
    rw [ey, fderiv_nuMap_apply]
  have hs := shapeForm_model hζ hu (a := x.1) (b := y.1) hinX hinY
  rw [hX', hY'] at hs
  rw [shapeForm, eX, eY]
  rw [← hX', ← hY'] at *
  convert hs using 2

/-- **`|𝔖|² = 2n + 2`** in the meridian chart (CKL-RIG Proposition 2.1). -/
theorem model_shapeSqC_merid (hw : w ∈ bigDom) :
    shapeSqC (meridChart a) (modelNormal a) w = 2 * Module.finrank ℂ V + 2 := by
  have h0 := ne_zero_of_mem_bigDom hw
  set u := (polarB w).1
  set ζ := (polarB w).2
  have hu : |u| < Real.pi / 2 := abs_polarB_fst_lt hw
  have hζ : ‖ζ‖ = 1 := norm_polarB_snd h0
  have hN : modelNormal a ((meridChart a).φ w) = Nm u ζ := modelNormal_meridChart a hw
  set M := modelNormal a ((meridChart a).φ w)
  have hreg' : M.1 ≠ 0 := by rw [hN]; exact Nm_H_ne_zero hu hζ
  have hw1 : ∑ k, rip (Zm u ζ) (hframe M k : V) ^ 2 = 1 := by
    have h := sum_inner_hframe_sq hreg' (Zm u ζ)
    have e : ∀ k, inner ℝ (hframe M k : V) (Zm u ζ) ^ 2 = rip (Zm u ζ) (hframe M k : V) ^ 2 :=
      fun k => by rw [← rip_eq_real_inner, rip_comm]
    simp only [e] at h
    rw [h, hN, rip_Zm_NmH, norm_Zm hζ]; ring
  have hon : ∀ k l, rip (hframe M k : V) (hframe M l : V) = if k = l then 1 else 0 := by
    intro k l
    rw [rip_eq_real_inner]
    exact (orthonormal_iff_ite.mp ((hframe M).orthonormal.comp_linearIsometry
      (Submodule.subtypeₗᵢ _))) k l
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (horSpace M))) : ℝ) =
      2 * Module.finrank ℂ V - 1 := by
    rw [Fintype.card_fin]
    have := finrank_horSpace hreg'
    have : (Module.finrank ℝ (horSpace M) : ℝ) + 1 = 2 * Module.finrank ℂ V := by
      exact_mod_cast this
    linarith
  have hgoal : shapeSqC (meridChart a) (modelNormal a) w = ∑ k, ∑ l,
      shapeForm (meridChart a) (modelNormal a) w (hframe M k : V) (hframe M l : V) ^ 2 := rfl
  have hmem : ∀ k, (hframe M k : V) ∈ horSpace (Nm u ζ) := fun k => by
    rw [← hN]; exact (hframe M k).2
  rw [hgoal]
  have hterm : ∀ k l, shapeForm (meridChart a) (modelNormal a) w (hframe M k : V)
      (hframe M l : V) ^ 2 =
      (if k = l then 1 else 0) + 2 * (if k = l then 1 else 0) *
        (rip (Zm u ζ) (hframe M k : V) * rip (Zm u ζ) (hframe M l : V)) +
        rip (Zm u ζ) (hframe M k : V) ^ 2 * rip (Zm u ζ) (hframe M l : V) ^ 2 := by
    intro k l
    rw [model_shapeForm_merid a hw (hmem k) (hmem l), hon, rip_comm (hframe M k : V),
      rip_comm (hframe M l : V)]
    split_ifs <;> ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have e2 : ∑ k, 2 * (rip (Zm u ζ) (hframe M k : V) * rip (Zm u ζ) (hframe M k : V)) = 2 := by
    rw [← Finset.mul_sum]; simp only [← sq]; rw [hw1]; ring
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at *
  rw [e2, hw1, hcard]
  ring

/-- **CKL-JS (3.4)** in the meridian chart: `q_Σ = (2n−2)/cos²u`. -/
theorem model_qC_merid (hw : w ∈ bigDom) :
    qC (meridChart a) (modelNormal a) w =
      (2 * Module.finrank ℂ V - 2) / Real.cos (polarB w).1 ^ 2 := by
  have hu : |(polarB w).1| < Real.pi / 2 := abs_polarB_fst_lt hw
  have hc := (cos_pos_of_abs_lt hu).ne'
  have ht : tiltC (meridChart a) (modelNormal a) w = (polarB w).1 :=
    (tiltC_meridChart a hw).self_of_nhds
  rw [qC, model_shapeSqC_merid a hw, ZalphaC, model_ZuC_merid a hw, alphaC, ht,
    Real.tan_eq_sin_div_cos]
  field_simp
  have := Real.sin_sq_add_cos_sq (polarB w).1
  linear_combination (2 * (Module.finrank ℂ V : ℝ) + 2) * this

end Chart

/-! ### The horizontal gradient in the meridian chart -/

lemma rip_smul_orth {ζ h : V} (hζh : inner ℂ ζ h = 0) (α β : ℂ) : rip (α • ζ) (β • h) = 0 := by
  rw [rip_smul_smul, hζh]; simp

lemma inner_zeta_of_mem_xi {ζ h : V} (hh : h ∈ CR.xi ζ) : inner ℂ ζ h = 0 := by
  obtain ⟨h1, h2⟩ := hh
  rw [← rip_eq_real_inner] at h1 h2
  apply Complex.ext
  · rw [Complex.zero_re]; rw [rip_comm] at h1; exact h1
  · have : rip h (I • ζ) = (I * inner ℂ h ζ).re := rip_smul_right _ _ _
    rw [this] at h2
    have e : (I * inner ℂ h ζ).re = -(inner ℂ h ζ).im := by simp
    rw [e] at h2
    have e2 : (inner ℂ ζ h).im = -(inner ℂ h ζ).im := by
      rw [← inner_conj_symm ζ h, Complex.conj_im]
    rw [e2, Complex.zero_im]; linarith

lemma mem_xi_of_inner {ζ h : V} (hh : inner ℂ ζ h = 0) : h ∈ CR.xi ζ := by
  constructor
  · rw [← rip_eq_real_inner]; show (inner ℂ h ζ).re = 0; rw [inner_w_zeta hh]; simp
  · rw [← rip_eq_real_inner, rip_smul_right, inner_w_zeta hh]; simp

lemma Zm_eq_smul (u : ℝ) (ζ : V) : Zm u ζ = (I * eJ (-(2 * u))) • ζ := by
  rw [Zm, nuH, smul_smul]

lemma NmH_eq_smul (u : ℝ) (ζ : V) : (Nm u ζ).1 = ((Real.cos u : ℂ) * eJ (-(2 * u))) • ζ := by
  rw [Nm, nuH, smul_smul]

variable (a : Heis V) {w : V}

/-- **The horizontal gradient in the meridian chart**: if `f ∘ φ_chart = φ̃ ∘ polarB` with `φ̃`
jointly `C¹`, then `|∇^H_Σ f|² = (∂_u φ̃)² + |∇_b φ̃|²/cos²u`. -/
theorem gradPair_merid (hw : w ∈ bigDom) {f : V × ℝ → ℝ} {φ : ℝ → V → ℝ}
    (hφ : ContDiff ℝ 1 (uncurry φ))
    (hf : ∀ w' ∈ bigDom, f ((meridChart a).φ w') = φ (polarB w').1 (polarB w').2) :
    gradPair (meridChart a) (modelNormal a) f f w =
      Slice.dU φ (polarB w).1 (polarB w).2 ^ 2 +
        ‖CR.horGrad (φ (polarB w).1) (polarB w).2‖ ^ 2 / Real.cos (polarB w).1 ^ 2 := by
  have h0 := ne_zero_of_mem_bigDom hw
  set u := (polarB w).1
  set ζ := (polarB w).2
  have hu : |u| < Real.pi / 2 := abs_polarB_fst_lt hw
  have hζ : ‖ζ‖ = 1 := norm_polarB_snd h0
  have hc := cos_pos_of_abs_lt hu
  set c := Real.cos u
  set D := Slice.dU φ u ζ
  set hg := CR.horGrad (φ u) ζ
  have hgζ : inner ℂ ζ hg = 0 := inner_zeta_of_mem_xi (CR.horGrad_mem_xi _ hζ)
  have hN : modelNormal a ((meridChart a).φ w) = Nm u ζ := modelNormal_meridChart a hw
  set M := modelNormal a ((meridChart a).φ w)
  have hreg : M.1 ≠ 0 := by rw [hN]; exact Nm_H_ne_zero hu hζ
  -- the chain rule
  have hcomp : (fun z => f ((meridChart a).φ z)) =ᶠ[𝓝 w] uncurry φ ∘ polarB := by
    filter_upwards [isOpen_bigDom.mem_nhds hw] with x hx using hf x hx
  have hD : fderiv ℝ (fun z => f ((meridChart a).φ z)) w =
      (fderiv ℝ (uncurry φ) (polarB w)).comp (fderiv ℝ polarB w) := by
    rw [hcomp.fderiv_eq]
    exact fderiv_comp w (hφ.differentiable one_ne_zero _)
      ((contDiffAt_polarB h0).differentiableAt (by simp))
  have hslice : ∀ v : V, fderiv ℝ (uncurry φ) (u, ζ) (0, v) = fderiv ℝ (φ u) ζ v := by
    intro v
    rw [(Slice.hasFDerivAt_slice hφ u ζ).fderiv]; rfl
  -- the gradient vector
  set G : V := (-D) • Zm u ζ + c⁻¹ • (eJ (-u) • hg)
  have hhor : ∀ X ∈ horSpace (Nm u ζ),
      horDer (meridChart a) f w X = inner ℝ X G := by
    intro X hX
    obtain ⟨hX', hin⟩ := lift_meridChart a hw hX
    set x := fderiv ℝ polarB w (lift (meridChart a) w X)
    have h1 : horDer (meridChart a) f w X = x.1 * D + rip x.2 hg := by
      rw [horDer, hD, ContinuousLinearMap.comp_apply]
      change fderiv ℝ (uncurry φ) (u, ζ) x = _
      have ex : x = x.1 • ((1 : ℝ), (0 : V)) + ((0 : ℝ), x.2) := by ext <;> simp
      rw [ex, map_add, map_smul, hslice, ← Slice.dU_eq hφ,
        ← CR.inner_horGrad (mem_xi_of_inner hin), ← rip_eq_real_inner, rip_comm]
      simp [D]
      try rfl
    rw [h1, ← rip_eq_real_inner, ← hX']
    simp only [G, rip_add_right, rip_rsmul_right]
    rw [rip_Xc_Zm hζ hin, Xc_fst, rip_add_left]
    have e1 : rip ((x.1 : ℂ) • -Zm u ζ) (eJ (-u) • hg) = 0 := by
      rw [smul_neg, rip_neg_left, Zm_eq_smul, smul_smul, rip_smul_orth hgζ, neg_zero]
    have e2 : rip (((c : ℂ) * eJ (-u)) • x.2) (eJ (-u) • hg) = c * rip x.2 hg := by
      rw [mul_smul, rip_real_smul_left, rip_eJ_eJ]
    rw [e1, e2]
    field_simp
    ring
  have hsum : gradPair (meridChart a) (modelNormal a) f f w =
      ∑ k, inner ℝ (hframe M k : V) G ^ 2 := by
    simp only [gradPair, frameSum, sq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (hframe M k : V) ∈ horSpace (Nm u ζ) := by rw [← hN]; exact (hframe M k).2
    rw [hhor _ hk]
  rw [hsum, sum_inner_hframe_sq hreg]
  have hGN : rip G M.1 = 0 := by
    rw [hN]
    simp only [G, rip_add_left, rip_rsmul_left, rip_Zm_NmH, mul_zero, zero_add]
    rw [NmH_eq_smul, rip_comm]
    rw [rip_smul_orth hgζ, mul_zero]
  have hG2 : ‖G‖ ^ 2 = D ^ 2 + ‖hg‖ ^ 2 / c ^ 2 := by
    have e : rip (Zm u ζ) (eJ (-u) • hg) = 0 := by rw [Zm_eq_smul]; exact rip_smul_orth hgζ _ _
    rw [← rip_self]
    simp only [G, rip_add_left, rip_add_right, rip_rsmul_left, rip_rsmul_right]
    rw [e, rip_comm (eJ (-u) • hg) (Zm u ζ), e, rip_eJ_eJ, rip_self, rip_self, norm_Zm hζ]
    field_simp
    ring
  rw [hGN, hG2]
  ring

end MB

end PansuC2
