/-
Sanity check of the Jacobi potential (`WeakCalculus.lean`) on the model: **CKL-JS (3.4)**
`q_Σ = (2n−2) sec²u` on `𝒮_a`, in the polar charts (all noncharacteristic points with `|z| < 1`, i.e. off
the equator), together with `|𝔖|² = 2n+2` (CKL-RIG Proposition 2.1) and `Zu = −1` (every chart).
-/
module

public import PansuC2.ModelSanity
public import PansuC2.WeakCalculus

@[expose] public section

open Complex Filter Topology Set

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

/-- **`Zu = −1` on `𝒮_a`** (every chart, noncharacteristic points): `E_u = ∇u + Z = 0`. -/
theorem model_ZuC (hV : 2 ≤ Module.finrank ℂ V) (a : Heis V) (i : Option Bool) {y : V}
    (hy : y ∈ (modelAtlas a i).U) (hreg : (modelNormal a ((modelAtlas a i).φ y)).1 ≠ 0) :
    ZuC (modelAtlas a i) (modelNormal a) y = -1 := by
  set ch := modelAtlas a i
  set N := modelNormal a
  have hE : Module.finrank ℝ V = 2 * Module.finrank ℂ V := finrank_real_of_complex V
  have b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := Module.finBasis ℝ V
  have hN : ChartNormal ch N := modelAtlas_chartNormal a i
  set ν := nuC ch N y
  -- the linear functional `X ↦ Xu + ⟨Z, X⟩`
  set L : V →ₗ[ℝ] ℝ := (uDer ch N y : V →ₗ[ℝ] ℝ) ∘ₗ liftCL b ch N y + innerₗ V (I • ν)
  have hL : ∀ X ∈ horSpace (N (ch.φ y)), L X = uDer ch N y (lift ch y X) + rip (I • ν) X := by
    intro X hX
    have e : L X = uDer ch N y (liftC b ch N y X) + inner ℝ (I • ν) X := rfl
    rw [e, liftC_eq b hE hN hy hX, rip_eq_real_inner]
  have h0 := model_EuSqC hV a i hy hreg
  rw [EuSqC, frameSum] at h0
  have hk : ∀ k, L (hframe (N (ch.φ y)) k : V) = 0 := by
    intro k
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ (uDer ch N y (lift ch y (hframe (N (ch.φ y)) j : V)) +
        rip (I • nuC ch N y) (hframe (N (ch.φ y)) j : V)) ^ 2 := fun _ _ => sq_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 k (Finset.mem_univ _)
    rw [hL _ (hframe (N (ch.φ y)) k).2]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- `Z ∈ 𝒟 ∩ TΣ`, expanded in the frame
  have hZ : I • ν ∈ horSpace (N (ch.φ y)) := nuC_mem y
  have hexp := (hframe (N (ch.φ y))).sum_repr' ⟨I • ν, hZ⟩
  have hLZ : L (I • ν) = 0 := by
    have h2 := congrArg (fun v : horSpace (N (ch.φ y)) => L (v : V)) hexp
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, hk, smul_zero,
      Finset.sum_const_zero] at h2
    exact h2.symm
  rw [hL _ hZ, rip_self, norm_I_nuC hreg, one_pow] at hLZ
  have : uDer ch N y (lift ch y (I • ν)) = ZuC ch N y := rfl
  linarith

section Polar

variable (a : Heis V) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)

/-- In the polar charts, `⟨∇_X ν_H, X⟩ = |X|² + ⟨Jz, X⟩²/|z|⁴` for `X ∈ 𝒟 ∩ TΣ` (from the proof of
`model_H0C_polar`), and the lift of `X` is `X`. -/
lemma model_polar_data {z : V} (hz : z ∈ (polarChart a σ hσ).U)
    (hreg : (modelNormal a ((polarChart a σ hσ).φ z)).1 ≠ 0) :
    modelNormal a ((polarChart a σ hσ).φ z) = capNormal σ z ∧ z ≠ 0 ∧
    (∀ X ∈ horSpace (capNormal σ z), lift (polarChart a σ hσ) z X = X) ∧
    (∀ X ∈ horSpace (capNormal σ z),
      rip (fderiv ℝ (nuC (polarChart a σ hσ) (modelNormal a)) z X) X =
        ‖X‖ ^ 2 + rip (I • z) X ^ 2 / ‖z‖ ^ 4) := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hN : modelNormal a ((polarChart a σ hσ).φ z) = capNormal σ z := by
    show modelNormal a (ltr a (z, σ * gprof ‖z‖)) = _
    rw [modelNormal_ltr, Nmod_cap hσ hz']
  rw [hN] at hreg
  have h0 : z ≠ 0 := by
    intro h; apply hreg; simp [capNormal, normSmul, h]
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs := sqrt_one_sub_norm_sq_pos hz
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
  have hterm : ∀ b ∈ horSpace (capNormal σ z),
      rip (fderiv ℝ (nuCap σ) z b) b = ‖b‖ ^ 2 + rip (I • z) b ^ 2 / ‖z‖ ^ 4 := by
    intro b hb
    have hb' := mem_horSpace.mp hb
    simp only [capNormal, normSmul, rip_sub_left, rip_rsmul_left] at hb'
    rw [rip_fderiv_nuCap hz' h0]
    have e : rip z b = σ * Real.sqrt (1 - ‖z‖ ^ 2) * rip (I • z) b / ‖z‖ := by
      have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      field_simp; linarith
    rw [e]
    have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hs : Real.sqrt (1 - ‖z‖ ^ 2) ≠ 0 := (sqrt_one_sub_norm_sq_pos hz).ne'
    field_simp
    linear_combination (rip (I • z) b ^ 2) * hσ2
  refine ⟨hN, h0, hlift, fun X hX => ?_⟩
  rw [hnu.fderiv_eq]
  exact hterm X hX

/-- `⟨𝔖X, Y⟩ = ⟨X, Y⟩ + ⟨Jz, X⟩⟨Jz, Y⟩/|z|⁴` in the polar charts (CKL-RIG Proposition 2.1: `𝔖 = Id + Z⊗Z`). -/
lemma model_shapeForm_polar {z : V} (hz : z ∈ (polarChart a σ hσ).U)
    (hreg : (modelNormal a ((polarChart a σ hσ).φ z)).1 ≠ 0) {X Y : V}
    (hX : X ∈ horSpace (modelNormal a ((polarChart a σ hσ).φ z)))
    (hY : Y ∈ horSpace (modelNormal a ((polarChart a σ hσ).φ z))) :
    shapeForm (polarChart a σ hσ) (modelNormal a) z X Y =
      rip X Y + rip (I • z) X * rip (I • z) Y / ‖z‖ ^ 4 := by
  obtain ⟨hN, h0, hlift, hq⟩ := model_polar_data a hσ hz hreg
  rw [hN] at hX hY
  have hXY : X + Y ∈ horSpace (capNormal σ z) := Submodule.add_mem _ hX hY
  set D := fderiv ℝ (nuC (polarChart a σ hσ) (modelNormal a)) z
  have e1 := hq _ hXY
  have e2 := hq _ hX
  have e3 := hq _ hY
  rw [map_add, rip_add_left, rip_add_right, rip_add_right] at e1
  have hn : ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + 2 * rip X Y + ‖Y‖ ^ 2 := by
    rw [← rip_self, rip_add_left, rip_add_right, rip_add_right, rip_self, rip_self, rip_comm Y X]
    ring
  rw [hn, rip_add_right] at e1
  rw [shapeForm, hlift X hX, hlift Y hY]
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  field_simp
  field_simp at e1 e2 e3
  linear_combination e1 - e2 - e3

/-- **`|𝔖|² = 2n + 2`** in the polar charts (CKL-RIG Proposition 2.1). -/
theorem model_shapeSqC_polar {z : V} (hz : z ∈ (polarChart a σ hσ).U)
    (hreg : (modelNormal a ((polarChart a σ hσ).φ z)).1 ≠ 0) :
    shapeSqC (polarChart a σ hσ) (modelNormal a) z = 2 * Module.finrank ℂ V + 2 := by
  obtain ⟨hN, h0, -, -⟩ := model_polar_data a hσ hz hreg
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set M := modelNormal a ((polarChart a σ hσ).φ z)
  have hreg' : M.1 ≠ 0 := hreg
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  -- `Σ_a ⟨Jz, E_a⟩² = |z|⁴`
  have hw : ∑ k, rip (I • z) (hframe M k : V) ^ 2 = ‖z‖ ^ 4 := by
    have h := sum_inner_hframe_sq hreg' (I • z)
    have e : ∀ k, inner ℝ (hframe M k : V) (I • z) ^ 2 = rip (I • z) (hframe M k : V) ^ 2 := fun k => by
      rw [← rip_eq_real_inner, rip_comm]
    simp only [e] at h
    rw [h, hN, norm_capNormal_fst hσ hz']
    have hIz : ‖I • z‖ = ‖z‖ := by rw [norm_smul, norm_I, one_mul]
    have hzI : rip z (I • z) = 0 := by rw [rip_comm]; exact rip_I_self z
    have hN1 : rip (I • z) (capNormal σ z).1 = -(σ * Real.sqrt (1 - ‖z‖ ^ 2)) * ‖z‖ ^ 2 := by
      simp only [capNormal, normSmul, rip_sub_right, rip_rsmul_right, rip_I_self, rip_self,
        norm_smul, norm_I, one_mul]
      ring
    have hs2 : Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [hIz, hN1]
    field_simp
    linear_combination (-σ ^ 2) * hs2 + (-(1 - ‖z‖ ^ 2)) * hσ2
  have hon : ∀ k l, rip (hframe M k : V) (hframe M l : V) = if k = l then 1 else 0 := by
    intro k l
    rw [rip_eq_real_inner]
    exact (orthonormal_iff_ite.mp ((hframe M).orthonormal.comp_linearIsometry
      (Submodule.subtypeₗᵢ _))) k l
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (horSpace M))) : ℝ) =
      2 * Module.finrank ℂ V - 1 := by
    rw [Fintype.card_fin]
    have := finrank_horSpace hreg'
    have : (Module.finrank ℝ (horSpace M) : ℝ) + 1 = 2 * Module.finrank ℂ V := by exact_mod_cast this
    linarith
  have hgoal : shapeSqC (polarChart a σ hσ) (modelNormal a) z = ∑ k, ∑ l,
      shapeForm (polarChart a σ hσ) (modelNormal a) z (hframe M k : V) (hframe M l : V) ^ 2 := rfl
  rw [hgoal]
  have hterm : ∀ k l, shapeForm (polarChart a σ hσ) (modelNormal a) z (hframe M k : V) (hframe M l : V) ^ 2 =
      (if k = l then 1 else 0) + 2 * (if k = l then 1 else 0) *
        (rip (I • z) (hframe M k : V) * rip (I • z) (hframe M l : V) / ‖z‖ ^ 4) +
        rip (I • z) (hframe M k : V) ^ 2 / ‖z‖ ^ 4 * (rip (I • z) (hframe M l : V) ^ 2 / ‖z‖ ^ 4) := by
    intro k l
    rw [model_shapeForm_polar a hσ hz hreg (hframe M k).2 (hframe M l).2, hon]
    split_ifs <;> ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have e2 : ∑ k, 2 * (rip (I • z) (hframe M k : V) * rip (I • z) (hframe M k : V) / ‖z‖ ^ 4) = 2 := by
    rw [← Finset.mul_sum]
    have : ∑ k, rip (I • z) (hframe M k : V) * rip (I • z) (hframe M k : V) / ‖z‖ ^ 4 = 1 := by
      rw [← Finset.sum_div]; simp only [← sq]; rw [hw]; field_simp
    rw [this]; ring
  have e3 : ∑ k, rip (I • z) (hframe M k : V) ^ 2 / ‖z‖ ^ 4 = 1 := by
    rw [← Finset.sum_div, hw]; field_simp
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at *
  rw [e2, e3, hcard]
  ring

/-- **CKL-JS (3.4)**: `q_Σ = (2n−2) sec²u` on `𝒮_a`, in the polar charts. -/
theorem model_qC_polar (hV : 2 ≤ Module.finrank ℂ V) {z : V} (hz : z ∈ (polarChart a σ hσ).U)
    (hreg : (modelNormal a ((polarChart a σ hσ).φ z)).1 ≠ 0) :
    qC (polarChart a σ hσ) (modelNormal a) z =
      (2 * Module.finrank ℂ V - 2) / Real.cos (tiltC (polarChart a σ hσ) (modelNormal a) z) ^ 2 := by
  have hZu : ZuC (polarChart a σ hσ) (modelNormal a) z = -1 := by
    rcases hσ with rfl | rfl
    · exact model_ZuC hV a (some true) hz hreg
    · exact model_ZuC hV a (some false) hz hreg
  have hN := (modelAtlas_isUnitNormal a).unit _
    ((polarChart a σ hσ).mapsTo hz)
  have hc : Real.cos (tiltC (polarChart a σ hσ) (modelNormal a) z) =
      ‖(modelNormal a ((polarChart a σ hσ).φ z)).1‖ := cos_tiltOf hN
  have ht : alphaC (polarChart a σ hσ) (modelNormal a) z =
      (modelNormal a ((polarChart a σ hσ).φ z)).2 / ‖(modelNormal a ((polarChart a σ hσ).φ z)).1‖ := by
    rw [alphaC, tiltC, tiltOf, Real.tan_arcsin,
      show 1 - (modelNormal a ((polarChart a σ hσ).φ z)).2 ^ 2 =
        ‖(modelNormal a ((polarChart a σ hσ).φ z)).1‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  have hpos : ‖(modelNormal a ((polarChart a σ hσ).φ z)).1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [qC, model_shapeSqC_polar a hσ hz hreg, ZalphaC, hZu, ht, hc]
  field_simp
  have hN' : (modelNormal a ((polarChart a σ hσ).φ z)).2 ^ 2 =
      1 - ‖(modelNormal a ((polarChart a σ hσ).φ z)).1‖ ^ 2 := by linarith
  rw [hN']
  ring

end Polar

end PansuC2
