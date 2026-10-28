/-
the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality) in chart form: the bound `|Hess_h(U,W)| ≤ C|U|_{C¹}|W|_{C¹}` (and the first-order
bounds), locality (the forms see only the fields near `Σ`; `Hess_h(U,W) = 0` when `U` or `W` vanishes
near each point of `Σ`), and the approximation of `C¹` fields near `Σ` by smooth compactly supported ones.
The `C¹` size of a field is taken on `Σ`: `|W|_{C¹} = sup_{p ∈ Σ} (|W(p)| + |DW(p)|)`, entering as a
bound `a` with `jetNorm W p ≤ a` for `p ∈ S`.
-/
module

public import PansuC2.ChartDilation
public import PansuC2.SmoothApproxC1

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### Locality of the densities -/

section PointwiseLocality

variable {ch : C2Chart E S} (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

omit [FiniteDimensional ℂ V] in
lemma eventuallyEq_comp_chart_at {W W' : V × ℝ → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (h : W =ᶠ[𝓝 (ch.φ y)] W') : (W ∘ ch.φ) =ᶠ[𝓝 y] (W' ∘ ch.φ) := by
  have hc : ContinuousAt ch.φ y := ch.contDiff.continuousOn.continuousAt (ch.isOpen.mem_nhds hy)
  exact hc.tendsto.eventually h

omit [FiniteDimensional ℂ V] in
lemma eventuallyEq_comp_chart {W W' : V × ℝ → V × ℝ} (hloc : ∀ p ∈ S, W =ᶠ[𝓝 p] W') {y : E}
    (hy : y ∈ ch.U) : (W ∘ ch.φ) =ᶠ[𝓝 y] (W' ∘ ch.φ) :=
  eventuallyEq_comp_chart_at hy (hloc _ (ch.mapsTo hy))

lemma gB_congr {W W' : V × ℝ → V × ℝ} {y : E} (h : (W ∘ ch.φ) =ᶠ[𝓝 y] (W' ∘ ch.φ)) (a : Fin 𝔪) :
    gB ch W b a y = gB ch W' b a y := by
  have hv : W (ch.φ y) = W' (ch.φ y) := h.eq_of_nhds
  unfold gB
  rw [hv, h.fderiv_eq (𝕜 := ℝ)]

lemma vB_congr {W W' : V × ℝ → V × ℝ} {y : E} (h : (W ∘ ch.φ) =ᶠ[𝓝 y] (W' ∘ ch.φ)) :
    vB ch W b y = vB ch W' b y := by
  unfold vB
  rw [h.fderiv_eq (𝕜 := ℝ)]

lemma gB_zero (a : Fin 𝔪) (y : E) : gB ch (0 : V × ℝ → V × ℝ) b a y = 0 := by
  have : (0 : V × ℝ → V × ℝ) ∘ ch.φ = fun _ => 0 := rfl
  ext r col
  cases r using Fin.cases <;> cases col using Fin.cases <;> simp [gB, coordMat, this]

lemma vB_zero (y : E) : vB ch (0 : V × ℝ → V × ℝ) b y = 0 := by
  have : (0 : V × ℝ → V × ℝ) ∘ ch.φ = fun _ => 0 := rfl
  ext k j; simp [vB, this]

/-- If `U = 0` near `φ(y)`, every density with `U` in one slot vanishes at `y`. -/
lemma densities_eq_zero_of_eventually {U : V × ℝ → V × ℝ} {y : E}
    (h : (U ∘ ch.φ) =ᶠ[𝓝 y] ((0 : V × ℝ → V × ℝ) ∘ ch.φ)) (W : V × ℝ → V × ℝ) :
    hdensP ch b U W y = 0 ∧ vmix ch b U W y = 0 ∧ pdot ch b U y = 0 ∧ vdot ch b U y = 0 := by
  have hg : ∀ a, gB ch U b a y = 0 := fun a => (gB_congr b h a).trans (gB_zero b a y)
  have hv : vB ch U b y = 0 := (vB_congr b h).trans (vB_zero b y)
  have hU0 : U (ch.φ y) = 0 := h.eq_of_nhds
  have hd : gdot ch b U y = 0 := by simp [gdot, hg]
  have hm : gmix ch b U W y = 0 := by simp [gmix, hg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hdensP, hd, hm]
  · simp [vmix, hv, hU0]
  · simp [pdot, hd]
  · simp [vdot, hv, hU0]

end PointwiseLocality

lemma cofG_congr (b : Module.Basis (Fin 𝔪) ℝ E) {f f' : E → V × ℝ} {x : E} (h : f =ᶠ[𝓝 x] f') :
    cofG b f x = cofG b f' x := by
  unfold cofG
  rw [h.eq_of_nhds, h.fderiv_eq (𝕜 := ℝ)]

lemma cofV_congr (b : Module.Basis (Fin 𝔪) ℝ E) {f f' : E → V × ℝ} {x : E} (h : f =ᶠ[𝓝 x] f') :
    cofV b f x = cofV b f' x := by
  unfold cofV
  rw [h.eq_of_nhds, h.fderiv_eq (𝕜 := ℝ)]

/-! ### Locality of the forms (the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)) -/

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c)
  {b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E} {N : V × ℝ → V × ℝ}

/-- The chart functionals of `Id + sW` only see `W` near `Σ`. -/
lemma Pc_affFam_congr {W W' : V × ℝ → V × ℝ} (hloc : ∀ p ∈ S, W =ᶠ[𝓝 p] W') (s : ℝ) :
    σ.Pc b (affFam W s) = σ.Pc b (affFam W' s) := by
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  have h := eventuallyEq_comp_chart hloc hy
  have h' : (affFam W s ∘ (c i).φ) =ᶠ[𝓝 y] (affFam W' s ∘ (c i).φ) := by
    filter_upwards [h] with z hz
    simp only [Function.comp_apply, affFam] at hz ⊢
    rw [hz]
  rw [cofG_congr b h']

lemma Vc_affFam_congr {W W' : V × ℝ → V × ℝ} (hloc : ∀ p ∈ S, W =ᶠ[𝓝 p] W') (s : ℝ) :
    σ.Vc b N (affFam W s) = σ.Vc b N (affFam W' s) := by
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  have h := eventuallyEq_comp_chart hloc hy
  have h' : (affFam W s ∘ (c i).φ) =ᶠ[𝓝 y] (affFam W' s ∘ (c i).φ) := by
    filter_upwards [h] with z hz
    simp only [Function.comp_apply, affFam] at hz ⊢
    rw [hz]
  rw [cofV_congr b h']

lemma deltaP_congr {W W' : V × ℝ → V × ℝ} (hloc : ∀ p ∈ S, W =ᶠ[𝓝 p] W') :
    σ.deltaP b W = σ.deltaP b W' := by
  simp only [deltaP, σ.Pc_affFam_congr hloc]

lemma deltaV_congr {W W' : V × ℝ → V × ℝ} (hloc : ∀ p ∈ S, W =ᶠ[𝓝 p] W') :
    σ.deltaV b N W = σ.deltaV b N W' := by
  simp only [deltaV, σ.Vc_affFam_congr hloc]

lemma hessP_congr {U U' W W' : V × ℝ → V × ℝ} (hU : ∀ p ∈ S, U =ᶠ[𝓝 p] U')
    (hW : ∀ p ∈ S, W =ᶠ[𝓝 p] W') : σ.hessP b U W = σ.hessP b U' W' := by
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  have h1 := eventuallyEq_comp_chart hU hy
  have h2 := eventuallyEq_comp_chart hW hy
  simp only [hdensP, gdot, gmix, gB_congr b h1, gB_congr b h2]

lemma hessV_congr {U U' W W' : V × ℝ → V × ℝ} (hU : ∀ p ∈ S, U =ᶠ[𝓝 p] U')
    (hW : ∀ p ∈ S, W =ᶠ[𝓝 p] W') : σ.hessV b N U W = σ.hessV b N U' W' := by
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  have h1 := eventuallyEq_comp_chart hU hy
  have h2 := eventuallyEq_comp_chart hW hy
  have e1 : U ((c i).φ y) = U' ((c i).φ y) := h1.eq_of_nhds
  have e2 : W ((c i).φ y) = W' ((c i).φ y) := h2.eq_of_nhds
  simp only [vmix, vB_congr b h1, vB_congr b h2, e1, e2]

/-- **Locality** (the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)): `Hess_h(U,W)` depends only on `U`, `W` near `Σ`. -/
lemma hessF_congr (h : ℝ) {U U' W W' : V × ℝ → V × ℝ} (hU : ∀ p ∈ S, U =ᶠ[𝓝 p] U')
    (hW : ∀ p ∈ S, W =ᶠ[𝓝 p] W') : σ.hessF b N h U W = σ.hessF b N h U' W' := by
  simp only [hessF, σ.hessP_congr hU hW, σ.hessV_congr hU hW]

/-- **Locality** (the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)): `Hess_h(U,W) = 0` if at every point of `Σ` one of `U`, `W`
vanishes nearby (disjoint supports along `Σ`). -/
lemma hessF_eq_zero_of_disjoint (h : ℝ) {U W : V × ℝ → V × ℝ}
    (hUW : ∀ p ∈ S, U =ᶠ[𝓝 p] 0 ∨ W =ᶠ[𝓝 p] 0) : σ.hessF b N h U W = 0 := by
  have hP : σ.hessP b U W = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    refine (setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_).trans
      (integral_zero _ _)
    rcases hUW _ ((c i).mapsTo hy) with h0 | h0
    · simp [(densities_eq_zero_of_eventually b (eventuallyEq_comp_chart_at hy h0) W).1]
    · simp [hdensP_comm U W, (densities_eq_zero_of_eventually b (eventuallyEq_comp_chart_at hy h0) U).1]
  have hV : σ.hessV b N U W = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    refine (setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_).trans
      (integral_zero _ _)
    rcases hUW _ ((c i).mapsTo hy) with h0 | h0
    · simp [(densities_eq_zero_of_eventually b (eventuallyEq_comp_chart_at hy h0) W).2.1]
    · simp [vmix_comm U W, (densities_eq_zero_of_eventually b (eventuallyEq_comp_chart_at hy h0) U).2.1]
  simp [hessF, hP, hV]

/-! ### The bounds of the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality) -/

lemma abs_orientC_le {ch : C2Chart E S} (y : E) : |orientC ch N b y| ≤ 1 := by
  unfold orientC
  rcases SignType.trichotomy (SignType.sign (chartDet ch N b y)) with h | h | h <;> simp [h]

/-- One chart of the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality). -/
lemma chart_forms_bound (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) {i : ι}
    (hi : i ∈ σ.s) : ∃ C, 0 ≤ C ∧ ∀ U W : V × ℝ → V × ℝ, ContDiff ℝ 1 U → ContDiff ℝ 1 W →
      ∀ a a' : ℝ, 0 ≤ a → 0 ≤ a' → (∀ p ∈ S, jetNorm U p ≤ a) → (∀ p ∈ S, jetNorm W p ≤ a') →
      |∫ y in (c i).U, σ.χ i ((c i).φ y) * hdensP (c i) b U W y ∂b.addHaar| ≤ C * (a * a') ∧
      |∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vmix (c i) b U W y ∂b.addHaar|
        ≤ C * (a * a') ∧
      |∫ y in (c i).U, σ.χ i ((c i).φ y) * pdot (c i) b W y ∂b.addHaar| ≤ C * a' ∧
      |∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vdot (c i) b W y ∂b.addHaar|
        ≤ C * a' := by
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  have hKm := hKc.isClosed.measurableSet
  have hUm := (c i).isOpen.measurableSet
  obtain ⟨Cg, hCg0, hCg⟩ := exists_chart_bound (ch := c i) b hKc hKU
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_nonneg_bound hKc
    (((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mono hKU)
  have hχ : ∀ y ∈ K, |σ.χ i ((c i).φ y)| ≤ Cχ := fun y hy => by simpa using hCχ y hy
  have hχε : ∀ y ∈ K, |σ.χ i ((c i).φ y) * orientC (c i) N b y| ≤ Cχ := fun y hy => by
    rw [abs_mul]
    exact (mul_le_mul (hχ y hy) (abs_orientC_le y) (abs_nonneg _) hCχ0).trans (by rw [mul_one])
  have hw0 : ∀ y ∈ (c i).U, y ∉ K → σ.χ i ((c i).φ y) = 0 := hK0
  have hwε0 : ∀ y ∈ (c i).U, y ∉ K → σ.χ i ((c i).φ y) * orientC (c i) N b y = 0 :=
    fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]
  have hinv := integrableOn_inv_norm_gdens0 (c := c) (b := b) hn hN i hKc hKU
  set μK := b.addHaar.real K
  set IK := ∫ y in K, ‖gdens0 (c i) b y‖⁻¹ ∂b.addHaar
  have hμK : 0 ≤ μK := measureReal_nonneg
  have hIK : 0 ≤ IK := setIntegral_nonneg hKm fun y _ => inv_nonneg.mpr (norm_nonneg _)
  have hconst : IntegrableOn (fun _ : E => (1 : ℝ)) K b.addHaar :=
    integrableOn_const hKc.measure_lt_top.ne
  refine ⟨Cχ * (Cg * μK + 2 * Cg ^ 2 * IK), by positivity,
    fun U W hU hW a a' ha ha' hUa hWa => ?_⟩
  have hjU : ∀ y ∈ K, jetNorm U ((c i).φ y) ≤ a := fun y hy => hUa _ ((c i).mapsTo (hKU hy))
  have hjW : ∀ y ∈ K, jetNorm W ((c i).φ y) ≤ a' := fun y hy => hWa _ ((c i).mapsTo (hKU hy))
  have hb : ∀ y ∈ K, ‖gdot (c i) b W y‖ ≤ Cg * a' ∧ ‖gdot (c i) b U y‖ ≤ Cg * a ∧
      ‖gmix (c i) b U W y‖ ≤ Cg * (a * a') ∧ |vdot (c i) b W y| ≤ Cg * a' ∧
      |vmix (c i) b U W y| ≤ Cg * (a * a') := by
    intro y hy
    have hUd := hU.differentiable one_ne_zero ((c i).φ y)
    have hWd := hW.differentiable one_ne_zero ((c i).φ y)
    obtain ⟨g1, g2, g3, g4⟩ := hCg y hy U W hUd hWd
    obtain ⟨g1', -, -, -⟩ := hCg y hy W U hWd hUd
    have hjU' := hjU y hy
    have hjW' := hjW y hy
    have hj0 := jetNorm_nonneg U ((c i).φ y)
    have hj0' := jetNorm_nonneg W ((c i).φ y)
    refine ⟨g1.trans (mul_le_mul_of_nonneg_left hjW' hCg0),
      g1'.trans (mul_le_mul_of_nonneg_left hjU' hCg0),
      g2.trans (mul_le_mul_of_nonneg_left (mul_le_mul hjU' hjW' hj0' ha) hCg0),
      g3.trans (mul_le_mul_of_nonneg_left hjW' hCg0),
      g4.trans (mul_le_mul_of_nonneg_left (mul_le_mul hjU' hjW' hj0' ha) hCg0)⟩
  have e1 : ∫ y in K, (1 : ℝ) ∂b.addHaar = μK := by simp [μK]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hg : IntegrableOn (fun y => Cg * (a * a') * 1 +
        2 * (Cg * a) * (Cg * a') * ‖gdens0 (c i) b y‖⁻¹) K b.addHaar :=
      (hconst.const_mul _).add (hinv.const_mul _)
    refine (abs_setIntegral_weight_mul_le hKU hUm hχ hw0 hg (fun y hy => ?_) hKm).trans ?_
    · refine (abs_hdensP_le b U W y).trans ?_
      obtain ⟨h1, h2, h3, -, -⟩ := hb y hy
      rw [div_eq_mul_inv, mul_one]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)) (by norm_num : (0 : ℝ) ≤ 2))
        (inv_nonneg.mpr (norm_nonneg (gdens0 (c i) b y)))
      nlinarith
    · rw [integral_add (hconst.const_mul _) (hinv.const_mul _), integral_const_mul,
        integral_const_mul, e1]
      have : Cχ * (Cg * (a * a') * μK + 2 * (Cg * a) * (Cg * a') * IK) =
          Cχ * (Cg * μK + 2 * Cg ^ 2 * IK) * (a * a') := by ring
      rw [this]
  · refine (abs_setIntegral_weight_mul_le hKU hUm hχε hwε0 (hconst.const_mul (Cg * (a * a')))
      (fun y hy => by rw [mul_one]; exact (hb y hy).2.2.2.2) hKm).trans ?_
    rw [integral_const_mul, e1]
    have : 0 ≤ Cχ * (2 * Cg ^ 2 * IK) * (a * a') := by positivity
    nlinarith
  · refine (abs_setIntegral_weight_mul_le hKU hUm hχ hw0 (hconst.const_mul (Cg * a'))
      (fun y hy => by rw [mul_one]; exact (abs_pdot_le b W y).trans (hb y hy).1) hKm).trans ?_
    rw [integral_const_mul, e1]
    have : 0 ≤ Cχ * (2 * Cg ^ 2 * IK) * a' := by positivity
    nlinarith
  · refine (abs_setIntegral_weight_mul_le hKU hUm hχε hwε0 (hconst.const_mul (Cg * a'))
      (fun y hy => by rw [mul_one]; exact (hb y hy).2.2.2.1) hKm).trans ?_
    rw [integral_const_mul, e1]
    have : 0 ≤ Cχ * (2 * Cg ^ 2 * IK) * a' := by positivity
    nlinarith

/-- **the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)** (bounds): there is `C` with `|Hess_P(U,W)|, |Hess_V(U,W)| ≤ C|U|_{C¹}|W|_{C¹}` and
`|δP₀[W]|, |δV[W]| ≤ C|W|_{C¹}` for all `C¹` fields (`|·|_{C¹}` on `Σ`; `n ≥ 2`). -/
theorem exists_forms_bound (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) :
    ∃ C, 0 ≤ C ∧ ∀ U W : V × ℝ → V × ℝ, ContDiff ℝ 1 U → ContDiff ℝ 1 W →
      ∀ a a' : ℝ, 0 ≤ a → 0 ≤ a' → (∀ p ∈ S, jetNorm U p ≤ a) → (∀ p ∈ S, jetNorm W p ≤ a') →
      |σ.hessP b U W| ≤ C * (a * a') ∧ |σ.hessV b N U W| ≤ C * (a * a') ∧
      |σ.deltaP b W| ≤ C * a' ∧ |σ.deltaV b N W| ≤ C * a' := by
  have hex : ∀ i, ∃ C, 0 ≤ C ∧ (i ∈ σ.s → ∀ U W : V × ℝ → V × ℝ, ContDiff ℝ 1 U →
      ContDiff ℝ 1 W → ∀ a a' : ℝ, 0 ≤ a → 0 ≤ a' → (∀ p ∈ S, jetNorm U p ≤ a) →
      (∀ p ∈ S, jetNorm W p ≤ a') →
      |∫ y in (c i).U, σ.χ i ((c i).φ y) * hdensP (c i) b U W y ∂b.addHaar| ≤ C * (a * a') ∧
      |∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vmix (c i) b U W y ∂b.addHaar|
        ≤ C * (a * a') ∧
      |∫ y in (c i).U, σ.χ i ((c i).φ y) * pdot (c i) b W y ∂b.addHaar| ≤ C * a' ∧
      |∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vdot (c i) b W y ∂b.addHaar|
        ≤ C * a') := by
    intro i
    by_cases hi : i ∈ σ.s
    · obtain ⟨C, hC0, hC⟩ := σ.chart_forms_bound hn hN hi
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hi⟩
  choose C hC0 hC using hex
  have hV : 0 < Module.finrank ℂ V := by omega
  refine ⟨∑ i ∈ σ.s, C i, Finset.sum_nonneg fun i _ => hC0 i,
    fun U W hU hW a a' ha ha' hUa hWa => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (hC i hi U W hU hW a a' ha ha' hUa hWa).1
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (hC i hi U W hU hW a a' ha ha' hUa hWa).2.1
  · rw [σ.deltaP_eq' hV hN hW]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (hC i hi U W hU hW a a' ha ha' hUa hWa).2.2.1
  · rw [σ.deltaV_eq' hN hW]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (hC i hi U W hU hW a a' ha ha' hUa hWa).2.2.2

/-- **the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)** for `Hess_h`: `|Hess_h(U,W)| ≤ C_{Σ,h} |U|_{C¹} |W|_{C¹}`. -/
theorem exists_hessF_bound (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) (h : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ U W : V × ℝ → V × ℝ, ContDiff ℝ 1 U → ContDiff ℝ 1 W →
      ∀ a a' : ℝ, 0 ≤ a → 0 ≤ a' → (∀ p ∈ S, jetNorm U p ≤ a) → (∀ p ∈ S, jetNorm W p ≤ a') →
      |σ.hessF b N h U W| ≤ C * (a * a') := by
  obtain ⟨C, hC0, hC⟩ := σ.exists_forms_bound (b := b) hn hN
  refine ⟨(1 + |h|) * C, by positivity, fun U W hU hW a a' ha ha' hUa hWa => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hC U W hU hW a a' ha ha' hUa hWa
  unfold hessF
  calc |σ.hessP b U W - h * σ.hessV b N U W| ≤ |σ.hessP b U W| + |h| * |σ.hessV b N U W| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ C * (a * a') + |h| * (C * (a * a')) := by gcongr
    _ = (1 + |h|) * C * (a * a') := by ring

end HPerimeterData

/-! ### Cut-offs and smooth approximation near a compact set -/

omit [FiniteDimensional ℂ V] in
lemma jetNorm_continuous {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) : Continuous (jetNorm W) :=
  hW.continuous.norm.add (hW.continuous_fderiv one_ne_zero).norm

omit [FiniteDimensional ℂ V] in
lemma exists_jetNorm_bound (hS : IsCompact S) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    ∃ a, 0 ≤ a ∧ ∀ p ∈ S, jetNorm W p ≤ a := by
  obtain ⟨a, ha⟩ := hS.exists_bound_of_continuousOn (jetNorm_continuous hW).continuousOn
  exact ⟨max a 0, le_max_right _ _, fun p hp =>
    (Real.le_norm_self _).trans ((ha p hp).trans (le_max_left _ _))⟩

/-- A smooth compactly supported cut-off equal to `1` near the compact set `S`. -/
lemma exists_cutoff (hS : IsCompact S) :
    ∃ ψ : V × ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ p ∈ S, ψ =ᶠ[𝓝 p] 1 := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_ball (0 : V × ℝ)
  set R' := max R 1
  have hR' : S ⊆ Metric.ball 0 R' := hR.trans (Metric.ball_subset_ball (le_max_left _ _))
  let f : ContDiffBump (0 : V × ℝ) := ⟨R', R' + 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    lt_add_one _⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, fun p hp => ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (hR' hp)] with q hq
  exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hq)

/-- Every `C¹` field agrees near `S` with a compactly supported `C¹` field. -/
lemma exists_compactSupport_near (hS : IsCompact S) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    ∃ W' : V × ℝ → V × ℝ, ContDiff ℝ 1 W' ∧ HasCompactSupport W' ∧ ∀ p ∈ S, W' =ᶠ[𝓝 p] W := by
  obtain ⟨ψ, hψ, hψc, hψ1⟩ := exists_cutoff hS
  refine ⟨fun p => ψ p • W p, (hψ.of_le (by simp)).smul hW, hψc.smul_right, fun p hp => ?_⟩
  filter_upwards [hψ1 p hp] with q hq
  simp [hq]

/-- **Smooth approximation of `C¹` fields near `Σ`** (proof of CKL-RIG Lemma 3.1: "approximation in `C¹`"):
for `W ∈ C¹` and `ε > 0` there is a smooth compactly supported `g` with `|g − W|_{C¹} ≤ ε` on `S`. -/
lemma exists_smooth_near (hS : IsCompact S) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {ε : ℝ}
    (hε : 0 < ε) : ∃ g : V × ℝ → V × ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ p ∈ S, jetNorm (g - W) p ≤ ε := by
  obtain ⟨W', hW', hW'c, hW'e⟩ := exists_compactSupport_near hS hW
  obtain ⟨g, hg, hgc, hgε⟩ := exists_smooth_C1_approx hW' hW'c (half_pos hε)
  refine ⟨g, hg, hgc, fun p hp => ?_⟩
  have he : (g - W) =ᶠ[𝓝 p] (g - W') := by
    filter_upwards [hW'e p hp] with q hq
    simp [hq]
  have hgd : DifferentiableAt ℝ g p := hg.differentiable (by simp) p
  have hWd : DifferentiableAt ℝ W' p := hW'.differentiable one_ne_zero p
  unfold jetNorm
  rw [he.eq_of_nhds, he.fderiv_eq (𝕜 := ℝ), fderiv_sub hgd hWd, Pi.sub_apply]
  linarith [(hgε p).1, (hgε p).2]

end PansuC2
