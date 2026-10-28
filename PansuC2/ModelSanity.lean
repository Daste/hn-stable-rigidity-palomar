/-
Sanity checks of the chart densities of `HorizontalFrame.lean` on the unit Pansu surface `𝒮_a` with its
atlas `modelAtlas a` and outward normal `modelNormal a` (`ModelAtlas.lean`):
* `𝔢 = 0` and `|E_u|² = 0` at every noncharacteristic point (the properties of the reconstructed centre, CKL-RIG Proposition 2.2);
* `H₀ = 2n` at every noncharacteristic point of every chart (CKL-RIG Proposition 2.1), so the normalization
  hypothesis `HZeroEq c N (2n)` of `C2_rigidity` is satisfiable.
-/
module

public import PansuC2.ModelAtlas
public import PansuC2.Rigidity

@[expose] public section

open Complex Filter Topology Set

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

lemma modelAtlas_chartNormal (a : Heis V) (i : Option Bool) :
    ChartNormal (modelAtlas a i) (modelNormal a) :=
  (modelAtlas_isUnitNormal a).chart i

/-! ### `𝔢 = 0`, `|E_u|² = 0` on `𝒮_a` -/

/-- `𝔢 = 0` on `𝒮_a` (at noncharacteristic points of every chart). -/
theorem model_centreEnergyC (hV : 2 ≤ Module.finrank ℂ V) (a : Heis V) (i : Option Bool) {y : V}
    (hy : y ∈ (modelAtlas a i).U) (hreg : (modelNormal a ((modelAtlas a i).φ y)).1 ≠ 0) :
    centreEnergyC (modelAtlas a i) (modelNormal a) y = 0 :=
  (centreEnergyC_eq_zero_iff (finrank_real_of_complex V) (modelAtlas_chartNormal a i) hy).mpr
    fun v hv => model_zeroCentreEnergy hV a i y hy hreg v hv

/-- `|E_u|² = 0` on `𝒮_a`. -/
theorem model_EuSqC (hV : 2 ≤ Module.finrank ℂ V) (a : Heis V) (i : Option Bool) {y : V}
    (hy : y ∈ (modelAtlas a i).U) (hreg : (modelNormal a ((modelAtlas a i).φ y)).1 ≠ 0) :
    EuSqC (modelAtlas a i) (modelNormal a) y = 0 := by
  have h := model_centreEnergyC hV a i hy hreg
  have e : centreEnergyC (modelAtlas a i) (modelNormal a) y =
      frameSum (modelNormal a ((modelAtlas a i).φ y)) (fun X =>
        ‖zDer (modelAtlas a i) (modelNormal a) y (lift (modelAtlas a i) y X)‖ ^ 2) +
      EuSqC (modelAtlas a i) (modelNormal a) y := by
    rw [centreEnergyC, EuSqC, frameSum, frameSum, frameSum, ← Finset.sum_add_distrib]
  have h1 : 0 ≤ frameSum (modelNormal a ((modelAtlas a i).φ y)) (fun X =>
      ‖zDer (modelAtlas a i) (modelNormal a) y (lift (modelAtlas a i) y X)‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ EuSqC (modelAtlas a i) (modelNormal a) y := by
    unfold EuSqC frameSum; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-! ### Two facts about the frame of `𝒟 ∩ TΣ` -/

/-- `dim 𝒟 ∩ TΣ = 2n − 1` at noncharacteristic points. -/
lemma finrank_horSpace {N : V × ℝ} (h : N.1 ≠ 0) :
    Module.finrank ℝ (horSpace N) + 1 = 2 * Module.finrank ℂ V := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) (ℝ ∙ N.1)
  rw [finrank_span_singleton h, finrank_real_of_complex] at h1
  rw [horSpace]; omega

/-- Bessel/Parseval on `𝒟 ∩ TΣ = N_H^⊥`: `Σ_a ⟨E_a, x⟩² = |x|² − ⟨x, N_H⟩²/|N_H|²`. -/
lemma sum_inner_hframe_sq {N : V × ℝ} (h : N.1 ≠ 0) (x : V) :
    ∑ k, inner ℝ (hframe N k : V) x ^ 2 = ‖x‖ ^ 2 - rip x N.1 ^ 2 / ‖N.1‖ ^ 2 := by
  have hn : ‖N.1‖ ≠ 0 := norm_ne_zero_iff.mpr h
  set x' : V := x - (rip x N.1 / ‖N.1‖ ^ 2) • N.1
  have hx' : x' ∈ horSpace N := by
    rw [mem_horSpace, rip_sub_right, rip_rsmul_right, rip_self, rip_comm]
    field_simp; ring
  have e : ∀ k, inner ℝ (hframe N k : V) x = inner ℝ (hframe N k) (⟨x', hx'⟩ : horSpace N) := by
    intro k
    have hk : rip N.1 (hframe N k : V) = 0 := mem_horSpace.mp (hframe N k).2
    show inner ℝ (hframe N k : V) x = inner ℝ (hframe N k : V) x'
    rw [← rip_eq_real_inner, ← rip_eq_real_inner, rip_sub_right, rip_rsmul_right,
      rip_comm (hframe N k : V) N.1, hk, mul_zero, sub_zero]
  simp only [e]
  rw [onb_sum_inner_sq]
  show ‖x'‖ ^ 2 = _
  rw [← rip_self, rip_sub_left, rip_sub_right, rip_sub_right, rip_rsmul_left, rip_rsmul_right,
    rip_rsmul_left, rip_rsmul_right, rip_self x, rip_self N.1, rip_comm N.1 x]
  field_simp
  ring

lemma sum_norm_hframe_sq {N : V × ℝ} (h : N.1 ≠ 0) :
    ∑ k, ‖(hframe N k : V)‖ ^ 2 = 2 * (Module.finrank ℂ V : ℝ) - 1 := by
  have e : ∀ k, ‖(hframe N k : V)‖ ^ 2 = 1 := fun k => by
    rw [show ‖(hframe N k : V)‖ = ‖hframe N k‖ from rfl, (hframe N).orthonormal.1 k, one_pow]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have := finrank_horSpace h
  have : (Module.finrank ℝ (horSpace N) : ℝ) + 1 = 2 * Module.finrank ℂ V := by exact_mod_cast this
  linarith

/-! ### Charts of `𝒮_a` and left translations -/

omit [FiniteDimensional ℂ V] in
lemma hor_ltr (a : Heis V) (p : V × ℝ) (X : V) : hor (ltr a p) X = dL a (hor p X) := by
  ext
  · rfl
  · simp only [hor, dL, ltr, Heis.toProd, Heis.mul_z, Heis.ofProd_z, ω_eq_neg_rip_I, smul_add,
      rip_add_left]
    ring

lemma fderiv_modelChart_apply (a : Heis V) {U : Set V} {φ : V → V × ℝ} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) (himm : ∀ y ∈ U, Function.Injective (fderiv ℝ φ y))
    (hmaps : MapsTo φ U surfP) {y : V} (hy : y ∈ U) (v : V) :
    fderiv ℝ (modelChart a U φ hU hφ himm hmaps).φ y v = dL a (fderiv ℝ φ y v) := by
  have hd : DifferentiableAt ℝ φ y :=
    (hφ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hl : DifferentiableAt ℝ (ltr a) (φ y) := (contDiff_ltr a).differentiable one_ne_zero _
  have e : fderiv ℝ (fun y => ltr a (φ y)) y = (fderiv ℝ (ltr a) (φ y)).comp (fderiv ℝ φ y) :=
    fderiv_comp y hl hd
  show fderiv ℝ (fun y => ltr a (φ y)) y v = _
  rw [e, ContinuousLinearMap.comp_apply, fderiv_ltr_apply]

/-- A chart vector of `modelChart a U φ` whose image under `dφ` is `hor (φ y) X` is the lift of `X`. -/
lemma lift_modelChart (a : Heis V) {U : Set V} {φ : V → V × ℝ} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) (himm : ∀ y ∈ U, Function.Injective (fderiv ℝ φ y))
    (hmaps : MapsTo φ U surfP) {y : V} (hy : y ∈ U) {X v : V}
    (h : fderiv ℝ φ y v = hor (φ y) X) : lift (modelChart a U φ hU hφ himm hmaps) y X = v := by
  apply lift_eq_of_fderiv hy
  rw [fderiv_modelChart_apply a hU hφ himm hmaps hy, h]
  exact (hor_ltr a (φ y) X).symm

/-! ### `H₀ = 2n` in the polar charts -/

/-- `ν_H` along the polar charts: `ν = z − (σ√(1−|z|²)/|z|) Jz` (for `0 < |z| < 1`). -/
def nuCap (σ : ℝ) (z : V) : V := z - (σ * Real.sqrt (1 - ‖z‖ ^ 2) / ‖z‖) • (I • z)

omit [FiniteDimensional ℂ V] in
lemma norm_capNormal_fst {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : V} (hz : ‖z‖ < 1) :
    ‖(capNormal σ z).1‖ = ‖z‖ := by
  have hs : Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg z])
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hzI : rip z (I • z) = 0 := by rw [rip_comm]; exact rip_I_self z
  have h1 : rip (capNormal σ z).1 (capNormal σ z).1 = ‖z‖ ^ 2 := by
    simp only [capNormal, normSmul, rip_sub_left, rip_sub_right, rip_rsmul_left, rip_rsmul_right]
    rw [rip_I_I, rip_I_self, hzI, rip_self z]
    linear_combination (σ ^ 2 * ‖z‖ ^ 2) * hs + (‖z‖ ^ 2 * (1 - ‖z‖ ^ 2)) * hσ2
  have h2 : ‖(capNormal σ z).1‖ ^ 2 = ‖z‖ ^ 2 := by rw [← rip_self]; exact h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

omit [FiniteDimensional ℂ V] in
lemma nuOf_capNormal {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : V} (hz : ‖z‖ < 1) (h0 : z ≠ 0) :
    nuOf (capNormal σ z) = nuCap σ z := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  rw [nuOf, norm_capNormal_fst hσ hz, Complex.coe_smul]
  simp only [capNormal, normSmul, nuCap, smul_sub, smul_smul]
  rw [inv_mul_cancel₀ hr, one_smul]
  congr 1
  rw [mul_comm, div_eq_mul_inv]

omit [FiniteDimensional ℂ V] in
/-- The derivative of `k = σ s/r`, `s = √(1−|z|²)`, `r = |z|`: `dk = −σ⟨z, ·⟩/(s r³)`. -/
lemma hasFDerivAt_capCoeff (σ : ℝ) {z : V} (hz : ‖z‖ < 1) (h0 : z ≠ 0) :
    HasFDerivAt (fun x : V => σ * Real.sqrt (1 - ‖x‖ ^ 2) / ‖x‖)
      ((-(σ / (Real.sqrt (1 - ‖z‖ ^ 2) * ‖z‖ ^ 3))) • innerSL ℝ z) z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasFDerivAt (fun x : V => 1 - ‖x‖ ^ 2) (-(2 • innerSL ℝ z)) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1
  have h2 := (h1.sqrt hpos.ne').const_mul σ
  have h3 := (hasDerivAt_inv hr.ne').comp_hasFDerivAt z (hasFDerivAt_norm_of_ne h0)
  have h4 := h2.mul h3
  refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_fderiv ?_
  · simp only [div_eq_mul_inv, Pi.mul_apply, Function.comp_apply]
  · ext v
    simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Function.comp_apply]
    have e : Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt hpos.le
    field_simp
    linear_combination (-(σ * inner ℝ z v)) * e

omit [FiniteDimensional ℂ V] in
/-- `⟨∇_b ν, b⟩` in the polar charts. -/
lemma rip_fderiv_nuCap {σ : ℝ} {z : V} (hz : ‖z‖ < 1) (h0 : z ≠ 0) (b : V) :
    rip (fderiv ℝ (nuCap σ) z b) b = ‖b‖ ^ 2 +
      σ / (Real.sqrt (1 - ‖z‖ ^ 2) * ‖z‖ ^ 3) * rip z b * rip (I • z) b := by
  have hk := hasFDerivAt_capCoeff σ hz h0
  have hI : HasFDerivAt (fun x : V => I • x) ((I : ℂ) • ContinuousLinearMap.id ℝ V) z :=
    (ContinuousLinearMap.id ℝ V).hasFDerivAt.const_smul I
  have h := (hasFDerivAt_id z).sub (hk.smul hI)
  have h' : HasFDerivAt (nuCap σ) (ContinuousLinearMap.id ℝ V -
      ((σ * Real.sqrt (1 - ‖z‖ ^ 2) / ‖z‖) • ((I : ℂ) • ContinuousLinearMap.id ℝ V) +
        ((-(σ / (Real.sqrt (1 - ‖z‖ ^ 2) * ‖z‖ ^ 3))) • innerSL ℝ z).smulRight (I • z))) z :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
  rw [h'.fderiv]
  simp only [sub_apply, ContinuousLinearMap.id_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  rw [rip_sub_left, rip_add_left, rip_rsmul_left, rip_rsmul_left, rip_self, ← rip_eq_real_inner]
  rw [rip_I_self]
  ring

/-- CKL-RIG Proposition 2.1 in the polar charts: `H₀ = 2n` at the noncharacteristic points (`z ≠ 0`). -/
theorem model_H0C_polar (a : Heis V) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : V}
    (hz : z ∈ (polarChart a σ hσ).U)
    (hreg : (modelNormal a ((polarChart a σ hσ).φ z)).1 ≠ 0) :
    H0C (polarChart a σ hσ) (modelNormal a) z = 2 * Module.finrank ℂ V := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hN : modelNormal a ((polarChart a σ hσ).φ z) = capNormal σ z := by
    show modelNormal a (ltr a (z, σ * gprof ‖z‖)) = _
    rw [modelNormal_ltr, Nmod_cap hσ hz']
  rw [hN] at hreg
  have h0 : z ≠ 0 := by
    intro h; apply hreg; simp [capNormal, normSmul, h]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have hs : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := sqrt_one_sub_norm_sq_pos hz
  have hs2 : Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hnu : nuC (polarChart a σ hσ) (modelNormal a) =ᶠ[𝓝 z] nuCap σ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz, isOpen_compl_singleton.mem_nhds h0] with x hx hx0
    show nuOf (modelNormal a (ltr a (x, σ * gprof ‖x‖))) = nuCap σ x
    rw [modelNormal_ltr, Nmod_cap hσ (mem_ball_zero_iff.mp hx),
      nuOf_capNormal hσ (mem_ball_zero_iff.mp hx) hx0]
  have hlift : ∀ b ∈ horSpace (capNormal σ z), lift (polarChart a σ hσ) z b = b := by
    intro b hb
    apply lift_modelChart a Metric.isOpen_ball (capMap_contDiffOn σ)
      (fun _ hy => capMap_immersion σ hy) (capMap_mapsTo hσ) hz
    rw [fderiv_capMap hz']
    have hp := capNormal_perp hσ hz' b
    rw [g1pair_eq, mem_horSpace.mp hb, zero_add] at hp
    have hθ : Θc (z, σ * gprof ‖z‖) (b, σ * gcapDeriv z b) = 0 := by
      rcases mul_eq_zero.mp hp with h | h
      · exfalso; simp only [capNormal] at h
        rcases hσ with rfl | rfl <;> simp at h <;> linarith
      · exact h
    ext
    · rfl
    · simp only [Θc] at hθ; simp only [hor]; linarith
  -- the summand
  have hterm : ∀ b ∈ horSpace (capNormal σ z),
      rip (fderiv ℝ (nuCap σ) z b) b = ‖b‖ ^ 2 + rip (I • z) b ^ 2 / ‖z‖ ^ 4 := by
    intro b hb
    have hb' := mem_horSpace.mp hb
    simp only [capNormal, normSmul, rip_sub_left, rip_rsmul_left] at hb'
    rw [rip_fderiv_nuCap hz' h0]
    have e : rip z b = σ * Real.sqrt (1 - ‖z‖ ^ 2) * rip (I • z) b / ‖z‖ := by
      field_simp; linarith
    rw [e]
    field_simp
    linear_combination (rip (I • z) b ^ 2) * hσ2
  rw [H0C, hN, hnu.fderiv_eq, frameSum]
  have hsum : ∀ k, rip (fderiv ℝ (nuCap σ) z (lift (polarChart a σ hσ) z
      (hframe (capNormal σ z) k : V))) (hframe (capNormal σ z) k : V) =
      ‖(hframe (capNormal σ z) k : V)‖ ^ 2 +
        inner ℝ (hframe (capNormal σ z) k : V) (I • z) ^ 2 / ‖z‖ ^ 4 := by
    intro k
    have hk := (hframe (capNormal σ z) k).2
    rw [hlift _ hk, hterm _ hk, ← rip_eq_real_inner, rip_comm]
  simp only [hsum, Finset.sum_add_distrib, ← Finset.sum_div, sum_norm_hframe_sq hreg,
    sum_inner_hframe_sq hreg, norm_capNormal_fst hσ hz']
  have hIz : ‖I • z‖ = ‖z‖ := by rw [norm_smul, norm_I, one_mul]
  have hzI : rip z (I • z) = 0 := by rw [rip_comm]; exact rip_I_self z
  have hN1 : rip (I • z) (capNormal σ z).1 = -(σ * Real.sqrt (1 - ‖z‖ ^ 2)) * ‖z‖ ^ 2 := by
    simp only [capNormal, normSmul, rip_sub_right, rip_rsmul_right, rip_I_self, rip_I_I, rip_self,
      norm_smul, norm_I, one_mul]
    ring
  rw [hIz, hN1]
  field_simp
  linear_combination (-σ ^ 2) * hs2 - (1 - ‖z‖ ^ 2) * hσ2

/-! ### `H₀ = 2n` in the equatorial chart -/

/-- `ν_H = e^{−2iu}ζ` as a function of `(u, ζ)`. -/
def nuMap (x : ℝ × V) : V := nuH x.1 x.2

omit [FiniteDimensional ℂ V] in
lemma contDiff_nuMap : ContDiff ℝ ⊤ (nuMap (V := V)) := by
  have e : nuMap (V := V) = fun x => eJ (-(2 * x.1)) • x.2 := rfl
  rw [e]
  exact (contDiff_eJ.comp (contDiff_fst.const_smul (2 : ℝ)).neg).smul contDiff_snd

omit [FiniteDimensional ℂ V] in
lemma fderiv_nuMap_apply (x : ℝ × V) (a : ℝ) (w : V) :
    fderiv ℝ nuMap x (a, w) = Dnu x.1 a x.2 w := by
  have h1 : HasFDerivAt (nuMap (V := V)) (fderiv ℝ nuMap x) (x + (0 : ℝ) • (a, w)) := by
    rw [zero_smul, add_zero]
    exact (contDiff_nuMap.differentiable (by simp) x).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => x + s • ((a, w) : ℝ × V)) (a, w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, w) : ℝ × V)).const_add x
  have h2 := h1.comp_hasDerivAt (0 : ℝ) hl
  have h3 := hasDerivAt_nuH x.1 a x.2 w
  have e : (fun s : ℝ => nuH (x.1 + s * a) (x.2 + s • w)) =
      nuMap ∘ fun s : ℝ => x + s • ((a, w) : ℝ × V) := by
    funext s; rfl
  rw [e] at h3
  exact h2.unique h3

omit [FiniteDimensional ℂ V] in
lemma nuOf_Nm {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) : nuOf (Nm u ζ) = nuH u ζ := by
  rw [nuOf, norm_Nm_H hu hζ]
  simp only [Nm, smul_smul]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ (cos_pos_of_abs_lt hu).ne', Complex.ofReal_one, one_smul]

/-- CKL-RIG Proposition 2.1 in the equatorial chart: `H₀ = 2n` (every point is noncharacteristic). -/
theorem model_H0C_equator (a : Heis V) {w : V} (hw : w ∈ (equatorChart a).U) :
    H0C (equatorChart a) (modelNormal a) w = 2 * Module.finrank ℂ V := by
  have hw' : w ∈ annulus := hw
  have h0 := ne_zero_of_mem_annulus hw'
  set u := (polarMap w).1
  set ζ := (polarMap w).2
  have hu : |u| < Real.pi / 2 := abs_polarMap_fst_lt hw'
  have hζ : ‖ζ‖ = 1 := norm_polarMap_snd h0
  have hφ : (equatorChart a).φ w = ltr a (toProd (ι u ζ)) := rfl
  have hN : modelNormal a ((equatorChart a).φ w) = Nm u ζ := by
    rw [hφ, modelNormal_ltr, Nmod_ι hu hζ]
  have hreg : (Nm u ζ).1 ≠ 0 := Nm_H_ne_zero hu hζ
  -- `ν_H` along the chart is `nuMap ∘ polarMap`
  have hnu : nuC (equatorChart a) (modelNormal a) =ᶠ[𝓝 w] nuMap ∘ polarMap := by
    filter_upwards [isOpen_annulus.mem_nhds hw'] with x hx
    have h0x := ne_zero_of_mem_annulus hx
    show nuOf (modelNormal a (ltr a (toProd (ι (polarMap x).1 (polarMap x).2)))) = nuMap (polarMap x)
    rw [modelNormal_ltr, Nmod_ι (abs_polarMap_fst_lt hx) (norm_polarMap_snd h0x),
      nuOf_Nm (abs_polarMap_fst_lt hx) (norm_polarMap_snd h0x)]
    rfl
  have hdν : fderiv ℝ (nuC (equatorChart a) (modelNormal a)) w =
      (fderiv ℝ nuMap (polarMap w)).comp (fderiv ℝ polarMap w) := by
    rw [hnu.fderiv_eq]
    exact fderiv_comp w (contDiff_nuMap.differentiable (by simp) _)
      ((contDiffAt_polarMap h0).differentiableAt (by simp))
  have hcN := modelAtlas_chartNormal a none
  -- the summand
  have hterm : ∀ b ∈ horSpace (Nm u ζ),
      rip (fderiv ℝ (nuC (equatorChart a) (modelNormal a)) w (lift (equatorChart a) w b)) b =
        ‖b‖ ^ 2 + rip b (Zm u ζ) ^ 2 := by
    intro b hb
    set v := lift (equatorChart a) w b
    have hb' : b ∈ horSpace (modelNormal a ((modelAtlas a none).φ w)) := by
      show b ∈ horSpace (modelNormal a ((equatorChart a).φ w)); rw [hN]; exact hb
    have hd := fderiv_lift (finrank_real_of_complex V) hcN hw hb'
    change fderiv ℝ (equatorChart a).φ w v = hor ((equatorChart a).φ w) b at hd
    have hfd : fderiv ℝ (equatorChart a).φ w v =
        dL a (fderiv ℝ (fun w : V => merid (polarMap w)) w v) :=
      fderiv_modelChart_apply a isOpen_annulus equatorMap_contDiffOn
        (fun _ hw => equatorMap_immersion hw) equatorMap_mapsTo hw' v
    rw [hfd, show (equatorChart a).φ w = ltr a (merid (polarMap w)) from rfl, hor_ltr] at hd
    have hd' := dL_injective a hd
    rw [fderiv_equatorMap hw', ContinuousLinearMap.comp_apply] at hd'
    set x := fderiv ℝ polarMap w v
    have ex : x = (x.1, x.2) := rfl
    rw [ex, fderiv_merid_apply] at hd'
    have hX : (Xc u x.1 ζ x.2).1 = b := by rw [hd']; rfl
    have hΘ : Θ (ι u ζ) (Xc u x.1 ζ x.2) = 0 := by
      have := Θc_hor (merid (polarMap w)) b
      rw [← hd'] at this
      exact this
    rw [Θ_Xc hζ] at hΘ
    have hc := cos_pos_of_abs_lt hu
    have him : (inner ℂ ζ x.2).im = 0 := by
      rcases mul_eq_zero.mp hΘ with h | h
      · exact absurd h (pow_pos hc 2).ne'
      · exact h
    have hre : (inner ℂ ζ x.2).re = 0 := rip_polarMap_fderiv h0 v
    have hin : inner ℂ ζ x.2 = 0 := Complex.ext hre him
    rw [hdν, ContinuousLinearMap.comp_apply]
    show rip (fderiv ℝ nuMap (polarMap w) x) b = _
    rw [ex, fderiv_nuMap_apply]
    have hs := shapeForm_model hζ hu (a := x.1) (b := x.1) hin hin
    rw [hX] at hs
    rw [rip_self] at hs
    linarith
  rw [H0C, hN, frameSum]
  have hsum : ∀ k, rip (fderiv ℝ (nuC (equatorChart a) (modelNormal a)) w
      (lift (equatorChart a) w (hframe (Nm u ζ) k : V))) (hframe (Nm u ζ) k : V) =
      ‖(hframe (Nm u ζ) k : V)‖ ^ 2 + inner ℝ (hframe (Nm u ζ) k : V) (Zm u ζ) ^ 2 := by
    intro k
    rw [hterm _ (hframe (Nm u ζ) k).2, rip_eq_real_inner]
  simp only [hsum, Finset.sum_add_distrib, sum_norm_hframe_sq hreg, sum_inner_hframe_sq hreg]
  have hZN : rip (Zm u ζ) (Nm u ζ).1 = 0 := by
    simp only [Zm, Nm, rip_real_smul_right]
    rw [rip_I_self, mul_zero]
  rw [hZN, norm_Zm hζ]
  ring

/-- CKL-RIG Proposition 2.1 for the atlas: `H₀ ≡ 2n` on `(𝒮_a)_reg`, so the normalization hypothesis of
`C2_rigidity` is satisfiable. -/
theorem model_HZeroEq (a : Heis V) :
    HZeroEq (modelAtlas a) (modelNormal a) (2 * Module.finrank ℂ V) := by
  intro i y hy hreg
  rcases i with _ | _ | _
  · exact model_H0C_equator a hy
  · exact model_H0C_polar a (Or.inr rfl) hy hreg
  · exact model_H0C_polar a (Or.inl rfl) hy hreg

end PansuC2
