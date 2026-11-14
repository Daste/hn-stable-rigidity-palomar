/-
Auxiliary lemmas for CKL-RIG Proposition 4.6.

* `PhiN M = |M_H| + M_T arcsin M_T`: the normal component `g₁(N, X_F)` of the test field
  (`g1pair_XFExt`, valid at every point, also characteristic ones), with `Φ/|N_H| = F(α)` on `Σ_reg`
  (`PhiN_div`).
* Locality and integral bookkeeping: `hessF_congr_right_chart`, `integral_congr_reg`,
  `Integrable.congr_reg`, `Integrable.mul_comp`.
* `eq_of_reg`: two functions continuous along the charts and equal on `Σ_reg` are equal on `Σ`
  (`Σ_char` is null in every chart, hence has empty interior).
* The field `α² ∇^H_Σ a` of an ambient `C¹` function (`gradH`, `alphaGradField`), with
  `⟨α²∇a, ∇ψ⟩ = α²⟨∇a, ∇ψ⟩` (`dirDer_alphaGradField`), and the product identity
  `𝒥-density(αa, αψ) − 𝒥-density(α, aαψ) = α²⟨∇a, ∇ψ⟩` (`jacDens_alpha_mul_sub`), from the proof of
  CKL-RIG Proposition 4.6 ("expanding both forms shows").
-/
module

public import PansuC2.CharNull
public import PansuC2.Frames
public import PansuC2.LocalPairing
public import PansuC2.PairingNormal
public import PansuC2.ShapeOperator
public import PansuC2.LFSetup

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### The normal component of the test field -/

/-- `Φ(M) = |M_H| + M_T arcsin M_T`, the normal component `g₁(N, X_F) = cos u + u sin u`. -/
def PhiN (M : V × ℝ) : ℝ := ‖M.1‖ + M.2 * Real.arcsin M.2

omit [FiniteDimensional ℂ V] in
/-- **The normal component of `X_F`** at every point (characteristic points included):
`g₁(N, X_F) = |N_H| + N_T arcsin N_T`. -/
lemma g1pair_XFExt (p : V × ℝ) {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) :
    g1pair (ofProd p) M (XFExt p M) = PhiN M := by
  have hx := XF_eq_XFExt (ofProd p) hM
  rw [Heis.toProd_ofProd] at hx
  rw [← hx]
  have hf := congrArg Prod.snd (frame_DilAt_Cen (ofProd p) M)
  have h1 := congrArg Prod.fst (frame_DilAt_Cen (ofProd p) M)
  simp only [frame] at hf h1
  have e : g1pair (ofProd p) M (DilAt (Cen (ofProd p) M) (ofProd p)) =
      rip M.1 (IG M).z + M.2 * (2 * (IG M).t) := by
    unfold g1pair; rw [hf, h1]
  rw [e, IG, PhiN]
  simp only [Complex.coe_smul, rip_add_right, rip_rsmul_right, rip_self]
  rw [rip_comm, rip_I_self, mul_zero, add_zero]
  have : ‖M.1‖ ^ 2 * ‖M.1‖ + M.2 * (2 * ((Real.arcsin M.2 + M.2 * ‖M.1‖) / 2)) =
      ‖M.1‖ * (‖M.1‖ ^ 2 + M.2 ^ 2) + M.2 * Real.arcsin M.2 := by ring
  rw [mul_comm (‖M.1‖) (‖M.1‖ ^ 2), this, hM, mul_one]

/-- `Φ/|N_H| = F(α)` on `Σ_reg`. -/
lemma PhiN_div {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) (h0 : M.1 ≠ 0) :
    PhiN M / ‖M.1‖ = Fp (Real.tan (tiltOf M)) := by
  rw [Fp_tan (abs_tiltOf hM h0), tan_tiltOf_eq hM, PhiN, tiltOf]
  have : ‖M.1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  field_simp

lemma speedFn_eq_FFn_of_normal {N W : V × ℝ → V × ℝ} {p : V × ℝ}
    (hu : ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1) (h0 : (N p).1 ≠ 0)
    (hW : g1pair (ofProd p) (N p) (W p) = PhiN (N p)) : speedFn N W p = FFn N p := by
  rw [speedFn, hW, PhiN_div hu h0, FFn, alphaFn]

lemma normal_of_speedFn {N W : V × ℝ → V × ℝ} {p : V × ℝ}
    (hu : ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1) (h0 : (N p).1 ≠ 0)
    (hW : speedFn N W p = FFn N p) : g1pair (ofProd p) (N p) (W p) = PhiN (N p) := by
  have hn : ‖(N p).1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have h1 := PhiN_div hu h0
  rw [speedFn, FFn, alphaFn, ← h1] at hW
  field_simp at hW
  exact hW

/-! ### Locality and integrals -/

namespace HPerimeterData

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}
  {b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E}

/-- Locality in the second slot. -/
lemma hessF_congr_right_chart (h : ℝ) {U W W' : V × ℝ → V × ℝ}
    (hloc : ∀ i, ∀ y ∈ (c i).U, (W ∘ (c i).φ =ᶠ[𝓝 y] W' ∘ (c i).φ) ∨
      (U ∘ (c i).φ =ᶠ[𝓝 y] (0 : V × ℝ → V × ℝ) ∘ (c i).φ)) :
    σ.hessF b N h U W = σ.hessF b N h U W' := by
  rw [σ.hessF_comm, σ.hessF_congr_left_chart h hloc, σ.hessF_comm]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma integral_congr_reg {f g : ι → E → ℝ}
    (hfg : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 → f i y = g i y) :
    σ.integral N f = σ.integral N g := by
  refine Finset.sum_congr rfl fun i hi => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  by_cases h0 : (N ((c i).φ y)).1 = 0
  · simp [weight_eq_zero h0]
  · rw [hfg i hi y hy h0]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma Integrable.congr_reg {f g : ι → E → ℝ} (hg : σ.Integrable N g)
    (hfg : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 → f i y = g i y) :
    σ.Integrable N f := by
  intro i hi
  refine (hg i hi).congr_fun (fun y hy => ?_) (c i).isOpen.measurableSet
  by_cases h0 : (N ((c i).φ y)).1 = 0
  · simp [weight_eq_zero h0]
  · rw [hfg i hi y hy h0]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
/-- `w f ∈ L¹` for `f ∈ L¹` and `w` continuous on the compact `Σ`. -/
lemma Integrable.mul_comp (hS : IsCompact S) {f : ι → E → ℝ} (hf : σ.Integrable N f)
    {w : V × ℝ → ℝ} (hw : Continuous w) :
    σ.Integrable N fun i y => w ((c i).φ y) * f i y := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hw.continuousOn
  intro i hi
  have h := (hf i hi).bdd_mul (c := C) (f := fun y => w ((c i).φ y))
    ((hw.comp_continuousOn (c i).contDiff.continuousOn).aestronglyMeasurable
      (c i).isOpen.measurableSet) ?_
  · exact (show IntegrableOn _ (c i).U σ.basis.addHaar from h).congr_fun (fun y _ => by ring)
      (c i).isOpen.measurableSet
  · filter_upwards [ae_restrict_mem (c i).isOpen.measurableSet] with y hy
    exact hC _ ((c i).mapsTo hy)

end HPerimeterData

/-! ### Density of `Σ_reg` -/

section Dense

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {N : V × ℝ → V × ℝ}

/-- In a chart, every characteristic point is a limit of noncharacteristic points. -/
lemma frequently_reg (hV : 0 < Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) {ch : C2Chart E S} (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) : ∃ᶠ z in 𝓝 y, (N (ch.φ z)).1 ≠ 0 := by
  have b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by rw [hE, finrank_real_of_complex])
  intro hev
  simp only [ne_eq, not_not] at hev
  have hnull := addHaar_charSet_eq_zero hV hE hN b.addHaar
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.mp (hev.and (ch.isOpen.mem_nhds hy))
  have hsub : O ⊆ {y | y ∈ ch.U ∧ (N (ch.φ y)).1 = 0} := fun z hz => ⟨(hO z hz).2, (hO z hz).1⟩
  have hpos := hOo.measure_pos b.addHaar ⟨y, hyO⟩
  exact (hpos.trans_le (measure_mono hsub)).ne' hnull

/-- Two functions continuous along the charts and equal on `Σ_reg` are equal on `Σ`. -/
lemma eq_of_reg (hV : 0 < Module.finrank ℂ V) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {ι : Type*} {c : ι → C2Chart E S} (hN : IsUnitNormal S c N)
    (hcov : ∀ p ∈ S, ∃ i, p ∈ (c i).φ '' (c i).U) {f g : V × ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (fun y => f ((c i).φ y)) (c i).U)
    (hg : ∀ i, ContinuousOn (fun y => g ((c i).φ y)) (c i).U)
    (hfg : ∀ p ∈ S, (N p).1 ≠ 0 → f p = g p) : ∀ p ∈ S, f p = g p := by
  intro p hp
  obtain ⟨i, y, hy, rfl⟩ := hcov p hp
  have hU := (c i).isOpen.mem_nhds hy
  have h1 := (hf i).continuousAt hU
  have h2 := (hg i).continuousAt hU
  have hfr := frequently_reg hV hE (hN.chart i) hy
  have hne : (𝓝[{z | (N ((c i).φ z)).1 ≠ 0}] y).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_frequently]; exact hfr
  have hl : Tendsto (fun z => f ((c i).φ z) - g ((c i).φ z))
      (𝓝[{z | (N ((c i).φ z)).1 ≠ 0}] y) (𝓝 (f ((c i).φ y) - g ((c i).φ y))) :=
    (h1.sub h2).tendsto.mono_left nhdsWithin_le_nhds
  have hl0 : Tendsto (fun z => f ((c i).φ z) - g ((c i).φ z))
      (𝓝[{z | (N ((c i).φ z)).1 ≠ 0}] y) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with z hz hzU
    rw [hfg _ ((c i).mapsTo hzU) hz, sub_self]
  have := tendsto_nhds_unique hl hl0
  linarith

end Dense

/-! ### The field `α² ∇^H_Σ a` -/

/-- The horizontal gradient `∇_H a(p) = Σ_k (D a(p)[hor(p, e_k)]) e_k` of an ambient function. -/
def gradH (a : V × ℝ → ℝ) (p : V × ℝ) : V :=
  ∑ k, fderiv ℝ a p (hor p (eV k)) • (eV k : V)

lemma rip_gradH (a : V × ℝ → ℝ) (p : V × ℝ) (X : V) :
    rip (gradH a p) X = fderiv ℝ a p (hor p X) := by
  have hl : (fun X => fderiv ℝ a p (hor p X)) = ((fderiv ℝ a p : (V × ℝ) →ₗ[ℝ] ℝ) ∘ₗ horL p) := by
    funext X; rfl
  rw [gradH, rip_sum_left]
  simp only [rip_rsmul_left]
  have := sum_rip_eV_mul ((fderiv ℝ a p : (V × ℝ) →ₗ[ℝ] ℝ) ∘ₗ horL p) X
  rw [← hl] at this
  simp only [LinearMap.comp_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rip_comm]; ring

/-- The field `Y = α² π_H(∇_H a)` (`π_H` the projection onto `𝒟 ∩ TΣ`). -/
def alphaGradField (N : V × ℝ → V × ℝ) (a : V × ℝ → ℝ) (p : V × ℝ) : V :=
  (alphaFn N p ^ 2) • (projH (N p) (gradH a p) : V)

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma alphaGradField_mem (a : V × ℝ → ℝ) (p : V × ℝ) :
    alphaGradField N a p ∈ horSpace (N p) :=
  Submodule.smul_mem _ _ (projH (N p) (gradH a p)).2

/-- `⟨Y, ∇ψ⟩ = α² ⟨∇a, ∇ψ⟩` for `Y = α² π_H ∇_H a`. -/
lemma dirDer_alphaGradField (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) {a : V × ℝ → ℝ}
    (ha : DifferentiableAt ℝ a (ch.φ y)) (ψ : V × ℝ → ℝ) :
    dirDer ch (alphaGradField N a) ψ y =
      alphaFn N (ch.φ y) ^ 2 * gradPair ch N a ψ y := by
  set M := N (ch.φ y)
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hsub : (projH M (gradH a (ch.φ y)) : horSpace M) =
      ∑ k, rip (hframe M k : V) (gradH a (ch.φ y)) • hframe M k :=
    Subtype.ext (by rw [projH_eq_sum, Submodule.coe_sum]; rfl)
  have hlin : lift ch y (alphaGradField N a (ch.φ y)) = alphaFn N (ch.φ y) ^ 2 •
      ∑ k, rip (hframe M k : V) (gradH a (ch.φ y)) • lift ch y (hframe M k) := by
    have e : alphaGradField N a (ch.φ y) = ((alphaFn N (ch.φ y) ^ 2) •
        projH M (gradH a (ch.φ y)) : horSpace M) := rfl
    rw [e, ← liftLin_apply hE hN hy, map_smul, hsub, map_sum]
    simp only [map_smul, liftLin_apply]
  have hder : ∀ k, rip (hframe M k : V) (gradH a (ch.φ y)) = horDer ch a y (hframe M k) := by
    intro k
    rw [rip_comm, rip_gradH, horDer, fderiv_fun_comp y ha hφ, ContinuousLinearMap.comp_apply,
      fderiv_lift hE hN hy (hframe M k).2]
  rw [dirDer, hlin, ContinuousLinearMap.map_smul, smul_eq_mul, gradPair, frameSum,
    map_sum (fderiv ℝ (fun z => ψ (ch.φ z)) y), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, hder k]
  rfl

lemma gradPair_mul_right {f g h : V × ℝ → ℝ} {y : E}
    (hg : DifferentiableAt ℝ (fun z => g (ch.φ z)) y)
    (hh : DifferentiableAt ℝ (fun z => h (ch.φ z)) y) :
    gradPair ch N f (fun p => g p * h p) y =
      g (ch.φ y) * gradPair ch N f h y + h (ch.φ y) * gradPair ch N f g y := by
  rw [gradPair_comm, gradPair_mul_left hg hh, gradPair_comm h, gradPair_comm g]

/-- **The product identity** of the proof of CKL-RIG Proposition 4.6 ("expanding both forms"):
`𝒥-density(αa, αψ) − 𝒥-density(α, aαψ) = α²⟨∇a, ∇ψ⟩`. -/
lemma jacDens_alpha_mul_sub {ι : Type*} {c : ι → C2Chart E S} (hN : IsUnitNormal S c N) {i : ι}
    {y : E} (hy : y ∈ (c i).U) (hreg : (N ((c i).φ y)).1 ≠ 0) {a ψ : V × ℝ → ℝ}
    (ha : DifferentiableAt ℝ (fun z => a ((c i).φ z)) y)
    (hψ : DifferentiableAt ℝ (fun z => ψ ((c i).φ z)) y) :
    jacDens c N (fun p => alphaFn N p * a p) (fun p => alphaFn N p * ψ p) i y -
      jacDens c N (alphaFn N) (fun p => a p * (alphaFn N p * ψ p)) i y =
      alphaFn N ((c i).φ y) ^ 2 * gradPair (c i) N a ψ y := by
  have hα : DifferentiableAt ℝ (fun z => alphaFn N ((c i).φ z)) y :=
    (contDiffAt_alphaC (hN.chart i) hy hreg).differentiableAt one_ne_zero
  have hαψ : DifferentiableAt ℝ (fun z => alphaFn N ((c i).φ z) * ψ ((c i).φ z)) y := hα.mul hψ
  have e1 : gradPair (c i) N (fun p => alphaFn N p * a p) (fun p => alphaFn N p * ψ p) y =
      alphaFn N ((c i).φ y) * (alphaFn N ((c i).φ y) * gradPair (c i) N a ψ y +
        ψ ((c i).φ y) * gradPair (c i) N a (alphaFn N) y) +
      a ((c i).φ y) * (alphaFn N ((c i).φ y) * gradPair (c i) N (alphaFn N) ψ y +
        ψ ((c i).φ y) * gradPair (c i) N (alphaFn N) (alphaFn N) y) := by
    rw [gradPair_mul_left hα ha, gradPair_mul_right hα hψ, gradPair_mul_right hα hψ]
  have e2 : gradPair (c i) N (alphaFn N) (fun p => a p * (alphaFn N p * ψ p)) y =
      a ((c i).φ y) * (alphaFn N ((c i).φ y) * gradPair (c i) N (alphaFn N) ψ y +
        ψ ((c i).φ y) * gradPair (c i) N (alphaFn N) (alphaFn N) y) +
      (alphaFn N ((c i).φ y) * ψ ((c i).φ y)) * gradPair (c i) N (alphaFn N) a y := by
    rw [gradPair_mul_right ha hαψ, gradPair_mul_right hα hψ]
  simp only [jacDens]
  rw [e1, e2, gradPair_comm a (alphaFn N)]
  ring

end PansuC2
