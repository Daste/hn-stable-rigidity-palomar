/-
CKL-JS Proposition 2.9 on `Σ`, from the single-chart identity `chart_pairing_C2`
(`C²` hypersurfaces; originally proved under `N∘φ ∈ C²`).

* P1 `hdensP_trans`, `orient_vmix_trans`: the Hessian densities transform with `|det Dτ|`.
* P2 `hessF_eq_chart`, `jacobiForm_eq_chart`: for fields supported in one chart, `Hess_h` and `𝒥` are one
  chart integral.
* P3 localization by a smooth partition of unity: `localPairing_C2` (CKL-JS Proposition 2.9 for `C²` fields).
* P5 approximation of `C¹` fields: `localPairing` (CKL-JS Proposition 2.9, `HPerimeterData.LocalPairing`).
-/
module

public import PansuC2.ChartLocality
public import PansuC2.ChartMixed
public import PansuC2.ChartPartition
public import PansuC2.ChartTransform
public import PansuC2.DivergenceLocal
public import PansuC2.LocalPairing
public import PansuC2.NormalExtension
public import PansuC2.PairingC2
public import PansuC2.PairingChart
public import PansuC2.WeakCalculus

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff
open Matrix (vecCons)

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### P1: transformation laws of the Hessian densities -/

section Laws

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch ch' : C2Chart E S}

lemma gdens2_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hinj' : InjOn ch'.φ ch'.U)
    {U W : V × ℝ → V × ℝ} (hU : Differentiable ℝ U) (hW : Differentiable ℝ W) {y : E}
    (hy : y ∈ overlap ch ch') (r s : ℝ) :
    gdens2 ch U W b r s y = LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) •
      gdens2 ch' U W b r s (trans ch ch' y) := by
  rw [← cofG_affFam2 b hU hW hy.1 r s, ← cofG_affFam2 b hU hW (trans_mem hy) r s]
  have hev : (HPerimeterData.affFam2 U W r s ∘ ch.φ) =ᶠ[𝓝 y]
      (HPerimeterData.affFam2 U W r s ∘ ch'.φ) ∘ trans ch ch' := by
    filter_upwards [eventually_φ_trans hy] with z hz
    simp [hz]
  have hφ' : DifferentiableAt ℝ ch'.φ (trans ch ch' y) :=
    (ch'.contDiff.contDiffAt (ch'.isOpen.mem_nhds (trans_mem hy))).differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (HPerimeterData.affFam2 U W r s ∘ ch'.φ) (trans ch ch' y) := by
    have : Differentiable ℝ (HPerimeterData.affFam2 U W r s) := by
      unfold HPerimeterData.affFam2
      exact (differentiable_id.add (hU.const_smul r)).add (hW.const_smul s)
    exact (this _).comp _ hφ'
  rw [cofG_congr b hev, cofG_comp b hd (differentiableAt_trans hE hinj' hy)]

lemma gmix_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hinj' : InjOn ch'.φ ch'.U)
    {U W : V × ℝ → V × ℝ} (hU : Differentiable ℝ U) (hW : Differentiable ℝ W) {y : E}
    (hy : y ∈ overlap ch ch') :
    gmix ch b U W y = LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) •
      gmix ch' b U W (trans ch ch' y) := by
  set d := LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)
  set x := trans ch ch' y
  have hs : ∀ r, gdens2s ch U W b r 0 y = d • gdens2s ch' U W b r 0 x := by
    intro r
    have h1 := hasDerivAt_gdens2 (ch := ch) (U := U) (W := W) b r 0 y
    have h2 := (hasDerivAt_gdens2 (ch := ch') (U := U) (W := W) b r 0 x).const_smul d
    rw [funext fun s => gdens2_trans b hE hinj' hU hW hy r s] at h1
    exact h1.unique h2
  have h1 := hasDerivAt_gdens2s_zero (ch := ch) (U := U) (W := W) b 0 y
  have h2 := (hasDerivAt_gdens2s_zero (ch := ch') (U := U) (W := W) b 0 x).const_smul d
  rw [funext hs] at h1
  have := h1.unique h2
  simpa [gmixr, gmix] using this

/-- **P1, perimeter**: `b(U,W) = |det Dτ| b'(U,W) ∘ τ`. -/
lemma hdensP_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hinj' : InjOn ch'.φ ch'.U)
    {U W : V × ℝ → V × ℝ} (hU : Differentiable ℝ U) (hW : Differentiable ℝ W) {y : E}
    (hy : y ∈ overlap ch ch') :
    hdensP ch b U W y = |LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)| *
      hdensP ch' b U W (trans ch ch' y) := by
  have hφy : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy.1)).differentiableAt (by norm_num)
  have hφx : DifferentiableAt ℝ ch'.φ (trans ch ch' y) :=
    (ch'.contDiff.contDiffAt (ch'.isOpen.mem_nhds (trans_mem hy))).differentiableAt (by norm_num)
  obtain ⟨h0, hu⟩ := gdot_trans b hE hinj' hy ((hU _).comp y hφy) ((hU _).comp _ hφx)
  obtain ⟨-, hw⟩ := gdot_trans b hE hinj' hy ((hW _).comp y hφy) ((hW _).comp _ hφx)
  have hm := gmix_trans b hE hinj' hU hW hy
  set d := LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)
  have hd : d ≠ 0 := det_fderiv_trans_ne_zero hE hinj' hy
  have hd' : |d| ≠ 0 := abs_ne_zero.mpr hd
  simp only [hdensP, h0, hu, hw, hm, rip_rsmul_left, rip_rsmul_right, norm_smul, Real.norm_eq_abs]
  set G := gdens0 ch' b (trans ch ch' y)
  by_cases hG : ‖G‖ = 0
  · simp [hG]
  · have hsq : d * d = |d| * |d| := (abs_mul_abs_self d).symm
    field_simp
    rw [show d ^ 2 = |d| ^ 2 from (sq_abs d).symm]
    ring

lemma vdens2_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hinj' : InjOn ch'.φ ch'.U)
    {U W : V × ℝ → V × ℝ} (hU : Differentiable ℝ U) (hW : Differentiable ℝ W) {y : E}
    (hy : y ∈ overlap ch ch') (r s : ℝ) :
    vdens2 ch U W b r s y = LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) *
      vdens2 ch' U W b r s (trans ch ch' y) := by
  rw [← cofV_affFam2 b hU hW hy.1 r s, ← cofV_affFam2 b hU hW (trans_mem hy) r s]
  have hev : (HPerimeterData.affFam2 U W r s ∘ ch.φ) =ᶠ[𝓝 y]
      (HPerimeterData.affFam2 U W r s ∘ ch'.φ) ∘ trans ch ch' := by
    filter_upwards [eventually_φ_trans hy] with z hz
    simp [hz]
  have hφ' : DifferentiableAt ℝ ch'.φ (trans ch ch' y) :=
    (ch'.contDiff.contDiffAt (ch'.isOpen.mem_nhds (trans_mem hy))).differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (HPerimeterData.affFam2 U W r s ∘ ch'.φ) (trans ch ch' y) := by
    have : Differentiable ℝ (HPerimeterData.affFam2 U W r s) := by
      unfold HPerimeterData.affFam2
      exact (differentiable_id.add (hU.const_smul r)).add (hW.const_smul s)
    exact (this _).comp _ hφ'
  rw [cofV_congr b hev, cofV_comp b hd (differentiableAt_trans hE hinj' hy)]

/-- **P1, volume**: `ε v_{UW} = |det Dτ| ε' v'_{UW} ∘ τ`. -/
lemma orient_vmix_trans (N : V × ℝ → V × ℝ) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hinj' : InjOn ch'.φ ch'.U) {U W : V × ℝ → V × ℝ} (hU : Differentiable ℝ U)
    (hW : Differentiable ℝ W) {y : E} (hy : y ∈ overlap ch ch') :
    orientC ch N b y * vmix ch b U W y = |LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)| *
      (orientC ch' N b (trans ch ch' y) * vmix ch' b U W (trans ch ch' y)) := by
  set d := LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)
  set x := trans ch ch' y
  have hs : ∀ r, vdens2s ch U W b r 0 y = d * vdens2s ch' U W b r 0 x := by
    intro r
    have h1 := hasDerivAt_vdens2 (ch := ch) (U := U) (W := W) b r 0 y
    have h2 := (hasDerivAt_vdens2 (ch := ch') (U := U) (W := W) b r 0 x).const_mul d
    rw [funext fun s => vdens2_trans b hE hinj' hU hW hy r s] at h1
    exact h1.unique h2
  have h1 := hasDerivAt_vdens2s_zero (ch := ch) (U := U) (W := W) b 0 y
  have h2 := (hasDerivAt_vdens2s_zero (ch := ch') (U := U) (W := W) b 0 x).const_mul d
  rw [funext hs] at h1
  have hv : vmix ch b U W y = d * vmix ch' b U W x := by
    have := h1.unique h2
    simpa [vmixr, vmix] using this
  rw [orientC_trans b N hE hinj' hy, hv, ← sign_mul_self d]
  ring

end Laws

/-! ### P2: fields supported in one chart -/

section Single

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S}

/-- **A partition integral of densities supported in one chart is one chart integral.** -/
theorem sum_integral_eq_single (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : Finset ι} {w : ι → V × ℝ → ℝ}
    (hw : IsChartPartition c s w) (hinj : ∀ i ∈ s, InjOn (c i).φ (c i).U) {k : ι} (hk : k ∈ s)
    {F : ι → E → ℝ}
    (htrans : ∀ i ∈ s, ∀ y ∈ overlap (c i) (c k),
      F i y = |LinearMap.det (fderiv ℝ (trans (c i) (c k)) y : E →ₗ[ℝ] E)| *
        F k (trans (c i) (c k) y))
    (hsupp : ∀ i ∈ s, ∀ y ∈ (c i).U, F i y ≠ 0 → y ∈ overlap (c i) (c k))
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (c k).U) (hF0 : ∀ y ∈ (c k).U, y ∉ K → F k y = 0)
    (hFK : IntegrableOn (F k) K μ) :
    ∑ i ∈ s, ∫ y in (c i).U, w i ((c i).φ y) * F i y ∂μ = ∫ x in (c k).U, F k x ∂μ := by
  have hstep : ∀ i ∈ s, ∫ y in (c i).U, w i ((c i).φ y) * F i y ∂μ =
      ∫ x in (c k).U, w i ((c k).φ x) * F k x ∂μ := by
    intro i hi
    refine integral_eq_of_transition hE μ (hinj i hi) (hinj k hk) ?_ ?_ ?_
    · intro y hy h
      exact hsupp i hi y hy fun h' => h (by rw [h', mul_zero])
    · intro x hx h
      have h1 : w i ((c k).φ x) ≠ 0 := fun h' => h (by rw [h', zero_mul])
      exact ⟨hx, hw.support i hi _ ((c k).mapsTo hx) h1⟩
    · intro y hy
      rw [htrans i hi y hy, φ_trans hy]
      ring
  have hint : ∀ i ∈ s, IntegrableOn (fun x => w i ((c k).φ x) * F k x) (c k).U μ := by
    intro i _
    refine integrableOn_of_zero_off (K := K) (c k).isOpen ?_ fun y hy hyK => by simp [hF0 y hy hyK]
    exact IntegrableOn.continuousOn_mul (((hw.cont i).comp_continuousOn
      (c k).contDiff.continuousOn).mono hKU) hFK hK
  rw [Finset.sum_congr rfl hstep, ← integral_finsetSum _ hint]
  refine setIntegral_congr_fun (c k).isOpen.measurableSet fun x hx => ?_
  rw [← Finset.sum_mul, hw.sum_eq_one _ ((c k).mapsTo hx), one_mul]

/-- A field vanishing on `S` off `φ_k(K)` vanishes near every chart point mapped outside `φ_k(K)`. -/
lemma field_eventually_zero {k : ι} {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (c k).U)
    {U : V × ℝ → V × ℝ} (hU0 : ∀ p ∈ S, p ∉ (c k).φ '' K → U p = 0) {i : ι} {y : E}
    (hy : y ∈ (c i).U) (hyK : (c i).φ y ∉ (c k).φ '' K) :
    (U ∘ (c i).φ) =ᶠ[𝓝 y] ((0 : V × ℝ → V × ℝ) ∘ (c i).φ) := by
  have hc : IsClosed ((c k).φ '' K) :=
    (hK.image_of_continuousOn ((c k).contDiff.continuousOn.mono hKU)).isClosed
  have hca := (c i).contDiff.continuousOn.continuousAt ((c i).isOpen.mem_nhds hy)
  filter_upwards [hca.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hyK),
    (c i).isOpen.mem_nhds hy] with z hz hzU
  exact hU0 _ ((c i).mapsTo hzU) hz

end Single

/-! ### Speeds as functions on `Σ` -/

section SpeedReg

variable [FiniteDimensional ℝ E] {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}

lemma contDiffOn_speed_reg {ch : C2Chart E S} (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) :
    ContDiffOn ℝ 1 (fun y => speedFn N W (ch.φ y)) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  intro y hy
  have hNφ : ContDiffAt ℝ 1 (N ∘ ch.φ) y := hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy.1)
  have hφ : ContDiffAt ℝ 1 ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy.1)).of_le (by norm_num)
  have hWφ : ContDiffAt ℝ 1 (W ∘ ch.φ) y := hW.contDiffAt.comp y hφ
  have hn : ContDiffAt ℝ 1 (fun z => ‖(N (ch.φ z)).1‖) y :=
    (contDiffAt_norm ℝ hy.2).comp y hNφ.fst
  have hg : ContDiffAt ℝ 1 (fun z => g1pair (ofProd (ch.φ z)) (N (ch.φ z)) (W (ch.φ z))) y := by
    have : (fun z => g1pair (ofProd (ch.φ z)) (N (ch.φ z)) (W (ch.φ z))) = fun z =>
        inner ℝ (N (ch.φ z)).1 (W (ch.φ z)).1 + (N (ch.φ z)).2 *
          ((W (ch.φ z)).2 + inner ℝ (I • (ch.φ z).1) (W (ch.φ z)).1) := by
      funext z; rw [g1pair_eq]; simp [Θc, rip_eq_real_inner]
    rw [this]
    exact (hNφ.fst.inner ℝ hWφ.fst).add (hNφ.snd.mul (hWφ.snd.add
      ((hφ.fst.const_smul I).inner ℝ hWφ.fst)))
  have : (fun y => speedFn N W (ch.φ y)) = fun z =>
      g1pair (ofProd (ch.φ z)) (N (ch.φ z)) (W (ch.φ z)) * (‖(N (ch.φ z)).1‖)⁻¹ := by
    funext z; rw [speedFn, div_eq_mul_inv]
  rw [this]
  exact (hg.mul (hn.inv (norm_ne_zero_iff.mpr hy.2))).contDiffWithinAt

lemma isRegC1_speedFn (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    IsRegC1 c N (speedFn N W) := fun i => contDiffOn_speed_reg (hN.chart i) hW

lemma speedFn_eq_zero {W : V × ℝ → V × ℝ} {p : V × ℝ} (h : W p = 0) : speedFn N W p = 0 := by
  simp [speedFn, h, g1pair_eq, Θc]

/-- A compact noncharacteristic set has `|N_H| ≥ τ > 0`. -/
lemma exists_pos_lower {K : Set (V × ℝ)} (hK : IsCompact K) (hN : ContinuousOn N K)
    (hKreg : ∀ p ∈ K, (N p).1 ≠ 0) : ∃ τ > 0, ∀ p ∈ K, τ < ‖(N p).1‖ := by
  rcases K.eq_empty_or_nonempty with h0 | hne
  · exact ⟨1, one_pos, by simp [h0]⟩
  obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn hne (hN.fst.norm)
  have hpos : 0 < ‖(N p0).1‖ := norm_pos_iff.mpr (hKreg p0 hp0)
  exact ⟨‖(N p0).1‖ / 2, by positivity, fun p hp => by
    have := hmin hp
    simp only [Set.mem_ofPred_eq] at this
    linarith⟩

end SpeedReg

/-! ### Test functions from fields, and additivity of `𝒥` -/

section TestFn

variable [FiniteDimensional ℝ E] {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}

/-- The speed of a `C¹` field vanishing on `S` off a compact noncharacteristic `K` is a test function
(given a continuous `N̄ = N` on `S`). -/
lemma isRegTest_speedFn (hN : IsUnitNormal S c N) {Nb : V × ℝ → V × ℝ} (hNb : Continuous Nb)
    (hNbS : ∀ p ∈ S, Nb p = N p) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {K : Set (V × ℝ)}
    (hK : IsCompact K) (hKS : K ⊆ S) (hKreg : ∀ p ∈ K, (N p).1 ≠ 0)
    (hW0 : ∀ p ∈ S, p ∉ K → W p = 0) : IsRegTest c N (speedFn N W) := by
  refine ⟨fun i y hy => ?_, ?_⟩
  · by_cases hr : (N ((c i).φ y)).1 ≠ 0
    · exact ((contDiff_speed_reg_at hN hW i hy hr)).contDiffWithinAt
    · push Not at hr
      have hyK : (c i).φ y ∉ K := fun h => hKreg _ h hr
      have hev : (fun z => speedFn N W ((c i).φ z)) =ᶠ[𝓝 y] fun _ => 0 := by
        have hca := (c i).contDiff.continuousOn.continuousAt ((c i).isOpen.mem_nhds hy)
        filter_upwards [hca.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hyK),
          (c i).isOpen.mem_nhds hy] with z hz hzU
        exact speedFn_eq_zero (hW0 _ ((c i).mapsTo hzU) hz)
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hcont : ContinuousOn N K := (hNb.continuousOn.congr fun p hp => (hNbS p (hKS hp)).symm)
    obtain ⟨τ, hτ, hlow⟩ := exists_pos_lower hK hcont hKreg
    refine ⟨τ, hτ, fun p hp hle => speedFn_eq_zero (hW0 p hp fun hpK => ?_)⟩
    linarith [hlow p hpK]
where
  contDiff_speed_reg_at (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) (i : ι)
      {y : E} (hy : y ∈ (c i).U) (hr : (N ((c i).φ y)).1 ≠ 0) :
      ContDiffAt ℝ 1 (fun z => speedFn N W ((c i).φ z)) y :=
    (contDiffOn_speed_reg (hN.chart i) hW).contDiffAt ((isOpen_reg (hN.chart i)).mem_nhds ⟨hy, hr⟩)

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] (σ : HPerimeterData S c)

lemma jacDens_sum_left {κ : Type*} (t : Finset κ) {f : κ → V × ℝ → ℝ} {g : V × ℝ → ℝ} {i : ι}
    {y : E} (hf : ∀ k ∈ t, DifferentiableAt ℝ (fun z => f k ((c i).φ z)) y) :
    jacDens c N (fun p => ∑ k ∈ t, f k p) g i y = ∑ k ∈ t, jacDens c N (f k) g i y := by
  have hX : ∀ X, horDer (c i) (fun p => ∑ k ∈ t, f k p) y X = ∑ k ∈ t, horDer (c i) (f k) y X := by
    intro X
    simp only [horDer]
    rw [fderiv_fun_sum fun k hk => hf k hk, sum_apply]
  simp only [jacDens, gradPair, frameSum, hX, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

/-- **`𝒥` is additive in its first slot** (test functions). -/
lemma jacobiForm_sum_left (hV : 0 < Module.finrank ℂ V) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : IsUnitNormal S c N) {κ : Type*} (t : Finset κ) {f : κ → V × ℝ → ℝ}
    (hf : ∀ k ∈ t, IsRegTest c N (f k)) {g : V × ℝ → ℝ} (hg : IsRegC1 c N g) :
    σ.jacobiForm N (fun p => ∑ k ∈ t, f k p) g = ∑ k ∈ t, σ.jacobiForm N (f k) g := by
  simp only [jacobiForm, HPerimeterData.integral]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hint : ∀ k ∈ t, IntegrableOn (fun y => σ.weight N i y * jacDens c N (f k) g i y)
      (c i).U σ.basis.addHaar := by
    intro k hk
    have := σ.integrable_jacDens hV hE hN hg (hf k hk) i hi
    simpa only [jacDens_comm] using this
  rw [← integral_finsetSum _ hint]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  rw [← Finset.mul_sum, jacDens_sum_left t fun k hk =>
    ((hf k hk).1 i).differentiableOn one_ne_zero |>.differentiableAt ((c i).isOpen.mem_nhds hy)]

end HPerimeterData

end TestFn

/-! ### P2 for `Hess_h` and `𝒥` -/

namespace HPerimeterData

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {N : V × ℝ → V × ℝ}

lemma chart_point_mem_overlap {k : ι} {K : Set E} (hKU : K ⊆ (c k).U) {i : ι} {y : E}
    (hy : y ∈ (c i).U) (h : (c i).φ y ∈ (c k).φ '' K) : y ∈ overlap (c i) (c k) := by
  obtain ⟨x, hx, hxy⟩ := h
  exact ⟨hy, x, hKU hx, hxy⟩

lemma not_mem_image_of_not_mem {k : ι} (hk : k ∈ σ.s) {K : Set E} (hKU : K ⊆ (c k).U) {y : E}
    (hy : y ∈ (c k).U) (hyK : y ∉ K) : (c k).φ y ∉ (c k).φ '' K := by
  rintro ⟨x, hx, hxy⟩
  exact hyK (σ.injOn k hk (hKU hx) hy hxy ▸ hx)

/-- **P2 for `Hess_h`**: if `U` vanishes on `S` off `φ_k(K)` (`K ⊆ U_k` compact, noncharacteristic),
`Hess_h(U, W) = ∫_{U_k} (b(U,W) − h ε v_{UW})`. -/
theorem hessF_eq_chart (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    {k : ι} (hk : k ∈ σ.s) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (c k).U)
    (hKreg : ∀ y ∈ K, (N ((c k).φ y)).1 ≠ 0) {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U)
    (hW : ContDiff ℝ 1 W) (hU0 : ∀ p ∈ S, p ∉ (c k).φ '' K → U p = 0) (h : ℝ) :
    σ.hessF b N h U W = ∫ y in (c k).U, (hdensP (c k) b U W y -
      h * (orientC (c k) N b y * vmix (c k) b U W y)) ∂b.addHaar := by
  set μ := b.addHaar
  have hinj : ∀ i ∈ σ.s, InjOn (c i).φ (c i).U := σ.injOn
  have hUd : Differentiable ℝ U := hU.differentiable one_ne_zero
  have hWd : Differentiable ℝ W := hW.differentiable one_ne_zero
  have hzero : ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∉ (c k).φ '' K →
      hdensP (c i) b U W y = 0 ∧ vmix (c i) b U W y = 0 := by
    intro i y hy hyK
    obtain ⟨e1, e2, -, -⟩ := densities_eq_zero_of_eventually b
      (field_eventually_zero hK hKU hU0 hy hyK) W
    exact ⟨e1, e2⟩
  -- the regular part of chart `k`, where the densities are continuous
  set R := (c k).restrict {y | y ∈ (c k).U ∧ (N ((c k).φ y)).1 ≠ 0} (isOpen_reg (hN.chart k))
    fun y hy => hy.1
  have hRN : ChartNormal R N := ⟨hN.unit, fun y hy v => hN.normal k y hy.1 v,
    (hN.contDiff k).mono fun y hy => hy.1⟩
  have hKR : K ⊆ R.U := fun y hy => ⟨hKU hy, hKreg y hy⟩
  have hφU : ∀ {X : V × ℝ → V × ℝ}, ContDiff ℝ 1 X → ContDiffOn ℝ 1 (X ∘ R.φ) R.U :=
    fun hX => hX.comp_contDiffOn (R.contDiff.of_le (by norm_num))
  have hcP : ContinuousOn (hdensP (c k) b U W) R.U :=
    continuousOn_hdensP' (ch := R) b (hφU hU) (hφU hW) fun y hy =>
      gdens0_ne_zero (ch := R) b hRN hy hy.2
  have hcV : ContinuousOn (fun y => orientC (c k) N b y * vmix (c k) b U W y) (c k).U :=
    (continuousOn_orientC (hN.chart k) b).mul
      (continuousOn_vmix' (ch := c k) b (hU.comp_contDiffOn ((c k).contDiff.of_le (by norm_num)))
        (hW.comp_contDiffOn ((c k).contDiff.of_le (by norm_num))))
  have hP0 : ∀ y ∈ (c k).U, y ∉ K → hdensP (c k) b U W y = 0 := fun y hy hyK =>
    (hzero k y hy (σ.not_mem_image_of_not_mem hk hKU hy hyK)).1
  have hV0 : ∀ y ∈ (c k).U, y ∉ K → orientC (c k) N b y * vmix (c k) b U W y = 0 := fun y hy hyK => by
    rw [(hzero k y hy (σ.not_mem_image_of_not_mem hk hKU hy hyK)).2, mul_zero]
  have hPK : IntegrableOn (hdensP (c k) b U W) K μ := (hcP.mono hKR).integrableOn_compact hK
  have hVK : IntegrableOn (fun y => orientC (c k) N b y * vmix (c k) b U W y) K μ :=
    (hcV.mono hKU).integrableOn_compact hK
  have hP : σ.hessP b U W = ∫ y in (c k).U, hdensP (c k) b U W y ∂μ := by
    refine sum_integral_eq_single hE μ σ.isChartPartition hinj hk
      (fun i _ y hy => hdensP_trans b hE (hinj k hk) hUd hWd hy) (fun i _ y hy hne => ?_) hK hKU
      hP0 hPK
    by_contra hov
    exact hne (hzero i y hy fun hm => hov (chart_point_mem_overlap hKU hy hm)).1
  have hV : σ.hessV b N U W = ∫ y in (c k).U, orientC (c k) N b y * vmix (c k) b U W y ∂μ := by
    have e : σ.hessV b N U W = ∑ i ∈ σ.s, ∫ y in (c i).U,
        σ.χ i ((c i).φ y) * (orientC (c i) N b y * vmix (c i) b U W y) ∂μ := by
      refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
        fun y _ => by ring
    rw [e]
    refine sum_integral_eq_single hE μ σ.isChartPartition hinj hk
      (F := fun i y => orientC (c i) N b y * vmix (c i) b U W y)
      (fun i _ y hy => orient_vmix_trans b N hE (hinj k hk) hUd hWd hy) (fun i _ y hy hne => ?_)
      hK hKU hV0 hVK
    by_contra hov
    exact hne (by rw [(hzero i y hy fun hm => hov (chart_point_mem_overlap hKU hy hm)).2, mul_zero])
  have iP := integrableOn_of_zero_off (c k).isOpen hPK hP0
  have iV := integrableOn_of_zero_off (c k).isOpen hVK hV0
  rw [hessF, hP, hV, ← integral_const_mul, ← integral_sub iP (iV.const_mul h)]

/-- **P2 for `𝒥`**: if `f` vanishes on `S` off `φ_k(K)` (`K ⊆ U_k` compact, noncharacteristic) and
`f, g ∈ C¹(Σ_reg)`, `𝒥(f, g) = ∫_{U_k} |G| (⟨∇f,∇g⟩ − q f g)` (basis `σ.cbasis`). -/
theorem jacobiForm_eq_chart (hV : 0 < Module.finrank ℂ V) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (h : Module.finrank ℝ E = 𝔪) (hN : IsUnitNormal S c N) {k : ι} (hk : k ∈ σ.s)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (c k).U) (hKreg : ∀ y ∈ K, (N ((c k).φ y)).1 ≠ 0)
    {f g : V × ℝ → ℝ} (hf : IsRegC1 c N f) (hg : IsRegC1 c N g)
    (hf0 : ∀ p ∈ S, p ∉ (c k).φ '' K → f p = 0) :
    σ.jacobiForm N f g = ∫ y in (c k).U, sigmaHDensity (c k) N (σ.cbasis h) y *
      jacDens c N f g k y ∂(σ.cbasis h).addHaar := by
  set cb := σ.cbasis h
  set μ := cb.addHaar
  have hinj : ∀ i ∈ σ.s, InjOn (c i).φ (c i).U := σ.injOn
  have hKc : IsClosed ((c k).φ '' K) :=
    (hK.image_of_continuousOn ((c k).contDiff.continuousOn.mono hKU)).isClosed
  have hzero : ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∉ (c k).φ '' K → jacDens c N f g i y = 0 :=
    fun i y hy hyK => by
      rw [jacDens_comm]
      exact jacDens_eq_zero_of_eventually (eventually_zero_of_support hKc hf0 hy hyK)
  set F : ι → E → ℝ := fun i y => ‖cofG cb (c i).φ y‖ * jacDens c N f g i y
  have hF0 : ∀ y ∈ (c k).U, y ∉ K → F k y = 0 := fun y hy hyK => by
    simp only [F, hzero k y hy (σ.not_mem_image_of_not_mem hk hKU hy hyK), mul_zero]
  have hFK : IntegrableOn (F k) K μ := by
    have hr : K ⊆ {y | y ∈ (c k).U ∧ (N ((c k).φ y)).1 ≠ 0} := fun y hy => ⟨hKU hy, hKreg y hy⟩
    have hc1 : ContinuousOn (fun y => ‖cofG cb (c k).φ y‖) (c k).U :=
      ((continuousOn_sigmaHDensity (hN.chart k) cb)).congr fun y hy =>
        norm_cofG_chart (hN.chart k) cb hy
    have hc2 : ContinuousOn (jacDens c N f g k) {y | y ∈ (c k).U ∧ (N ((c k).φ y)).1 ≠ 0} := by
      have h1 := continuousOn_gradPair hE (hN.chart k) (hf k) (hg k)
      have h2 := continuousOn_qC hE (hN.chart k)
      exact h1.sub ((h2.mul (hf k).continuousOn).mul (hg k).continuousOn)
    exact ((hc1.mono hKU).mul (hc2.mono hr)).integrableOn_compact hK
  have htrans : ∀ i ∈ σ.s, ∀ y ∈ overlap (c i) (c k),
      F i y = |LinearMap.det (fderiv ℝ (trans (c i) (c k)) y : E →ₗ[ℝ] E)| *
        F k (trans (c i) (c k) y) := by
    intro i _ y hy
    have hx := trans_mem hy
    have hφ := φ_trans hy
    have hG : ‖cofG cb (c i).φ y‖ = |LinearMap.det (fderiv ℝ (trans (c i) (c k)) y : E →ₗ[ℝ] E)| *
        ‖cofG cb (c k).φ (trans (c i) (c k) y)‖ := by
      have hφi : DifferentiableAt ℝ (fun _ : E => (0 : V × ℝ)) y := differentiableAt_const _
      obtain ⟨h0, -⟩ := gdot_trans cb hE (hinj k hk) hy
        (W := 0) (by simpa using differentiableAt_const (0 : V × ℝ))
        (by simpa using differentiableAt_const (0 : V × ℝ))
      rw [← gdens0_eq_cofG cb hy.1, ← gdens0_eq_cofG cb hx, h0, norm_smul, Real.norm_eq_abs]
    by_cases hm : (c i).φ y ∈ (c k).φ '' K
    · obtain ⟨x, hxK, hxy⟩ := hm
      have hreg : (N ((c i).φ y)).1 ≠ 0 := by rw [← hxy]; exact hKreg x hxK
      have hreg' : (N ((c k).φ (trans (c i) (c k) y))).1 ≠ 0 := by rw [hφ]; exact hreg
      have hfd : DifferentiableAt ℝ (fun z => f ((c k).φ z)) (trans (c i) (c k) y) :=
        ((hf k).contDiffAt ((isOpen_reg (hN.chart k)).mem_nhds ⟨hx, hreg'⟩)).differentiableAt
          one_ne_zero
      have hgd : DifferentiableAt ℝ (fun z => g ((c k).φ z)) (trans (c i) (c k) y) :=
        ((hg k).contDiffAt ((isOpen_reg (hN.chart k)).mem_nhds ⟨hx, hreg'⟩)).differentiableAt
          one_ne_zero
      have hj : jacDens c N f g i y = jacDens c N f g k (trans (c i) (c k) y) := by
        simp only [jacDens, gradPair_trans hE (hN.chart k) (hinj k hk) hy hfd hgd,
          qC_trans hE (hN.chart k) (hinj k hk) hy hreg, hφ]
      simp only [F, hG, hj]
      ring
    · have h1 := hzero i y hy.1 hm
      have h2 := hzero k (trans (c i) (c k) y) hx (by rwa [hφ])
      simp only [F, h1, h2, mul_zero]
  have hsupp : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, F i y ≠ 0 → y ∈ overlap (c i) (c k) := by
    intro i _ y hy hne
    by_contra hov
    exact hne (by simp only [F, hzero i y hy fun hm => hov (chart_point_mem_overlap hKU hy hm),
      mul_zero])
  rw [jacobiForm, σ.integral_eq_cbasis hV h hN]
  rw [sum_integral_eq_single hE μ σ.isChartPartition hinj hk htrans hsupp hK hKU hF0 hFK]
  refine setIntegral_congr_fun (c k).isOpen.measurableSet fun y hy => ?_
  simp only [F, norm_cofG_chart (hN.chart k) cb hy]

end HPerimeterData

/-! ### P3: one chart of the partition -/

section OneChart

namespace HPerimeterData

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- **CKL-JS Proposition 2.9 for a field supported in one chart** (`C²` fields): if `W₁` vanishes on `S`
off `φ_k(K')`, `K' ⊆ U_k` compact with `φ_k(K') ⊆ O` noncharacteristic and `H₀ ≡ h` on `O`, then
`Hess_h(W₁, W₂) = 𝒥(φ_{W₁}, φ_{W₂})`. -/
theorem pairing_one_chart (hV : 0 < Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {k : ι} (hk : k ∈ σ.s) {K' : Set E}
    (hK' : IsCompact K') (hK'U : K' ⊆ (c k).U) {O : Set (V × ℝ)} (hO : IsOpen O)
    (hK'O : ∀ y ∈ K', (c k).φ y ∈ O ∧ (N ((c k).φ y)).1 ≠ 0) {hh : ℝ}
    (hH : ∀ y ∈ (c k).U, (c k).φ y ∈ O → (N ((c k).φ y)).1 ≠ 0 → H0C (c k) N y = hh)
    {W₁ W₂ : V × ℝ → V × ℝ} (hW₁ : ContDiff ℝ 2 W₁) (hW₂ : ContDiff ℝ 2 W₂)
    (hW₁0 : ∀ p ∈ S, p ∉ (c k).φ '' K' → W₁ p = 0) :
    σ.hessF (σ.cbasis h) N hh W₁ W₂ = σ.jacobiForm N (speedFn N W₁) (speedFn N W₂) := by
  set cb := σ.cbasis h
  set μ := cb.addHaar
  have hinj := σ.injOn k hk
  have hUm := (c k).isOpen.measurableSet
  have hW₁1 : ContDiff ℝ 1 W₁ := hW₁.of_le (by norm_num)
  have hW₂1 : ContDiff ℝ 1 W₂ := hW₂.of_le (by norm_num)
  -- P2 on both sides
  rw [σ.hessF_eq_chart cb hE hN hk hK' hK'U (fun y hy => (hK'O y hy).2) hW₁1 hW₂1 hW₁0 hh,
    σ.jacobiForm_eq_chart hV hE h hN hk hK' hK'U (fun y hy => (hK'O y hy).2)
      (isRegC1_speedFn hN hW₁1) (isRegC1_speedFn hN hW₂1)
      (fun p hp hpK => speedFn_eq_zero (hW₁0 p hp hpK))]
  -- the restricted chart
  set Ok : Set E := {y | y ∈ (c k).U ∧ (N ((c k).φ y)).1 ≠ 0} ∩ ((c k).U ∩ (c k).φ ⁻¹' O)
  have hOk : IsOpen Ok := (isOpen_reg (hN.chart k)).inter
    ((c k).contDiff.continuousOn.isOpen_inter_preimage (c k).isOpen hO)
  have hOkU : Ok ⊆ (c k).U := fun y hy => hy.1.1
  set R := (c k).restrict Ok hOk hOkU
  have hK'R : K' ⊆ R.U := fun y hy => ⟨⟨hK'U hy, (hK'O y hy).2⟩, hK'U hy, (hK'O y hy).1⟩
  have hRN : ChartNormal R N := ⟨hN.unit, fun y hy v => hN.normal k y (hOkU hy) v,
    (hN.contDiff k).mono hOkU⟩
  have hRinj : InjOn R.φ R.U := hinj.mono hOkU
  have hRreg : ∀ y ∈ R.U, (N (R.φ y)).1 ≠ 0 := fun y hy => hy.1.2
  -- the cut-off of `W₂` along the chart
  obtain ⟨θ, hθ, ⟨L, hL, hLO, hL0⟩, hθ1⟩ := exists_bump_of_compact hK' hOk hK'R
  have hK'L : K' ⊆ L := fun y hy => by
    by_contra hyL
    have := hL0 y hyL
    rw [(hθ1 y hy).eq_of_nhds] at this
    exact one_ne_zero this
  set W₂' : V × ℝ → V × ℝ := Wof R fun x => θ x • W₂ (R.φ x)
  have hW₂'φ : ∀ x ∈ R.U, W₂' (R.φ x) = θ x • W₂ (R.φ x) := fun x hx => Wof_apply hRinj _ hx
  have hW₁φ : ContDiffOn ℝ 2 (W₁ ∘ R.φ) R.U := hW₁.comp_contDiffOn R.contDiff
  have hW₂'C : ContDiffOn ℝ 2 (W₂' ∘ R.φ) R.U :=
    (hθ.contDiffOn.smul (hW₂.comp_contDiffOn R.contDiff)).congr fun x hx => hW₂'φ x hx
  have hnot : ∀ y ∈ (c k).U, y ∉ K' → (c k).φ y ∉ (c k).φ '' K' := fun y hy hyK =>
    σ.not_mem_image_of_not_mem hk hK'U hy hyK
  have hW₁R0 : ∀ y ∈ R.U, y ∉ L → W₁ (R.φ y) = 0 := fun y hy hyL =>
    hW₁0 _ ((c k).mapsTo (hOkU hy)) (hnot y (hOkU hy) fun h => hyL (hK'L h))
  have hW₂'R0 : ∀ y ∈ R.U, y ∉ L → W₂' (R.φ y) = 0 := fun y hy hyL => by
    rw [hW₂'φ y hy, hL0 y hyL, zero_smul]
  have hHL : ∀ y ∈ L, H0C R N y = hh := fun y hy =>
    hH y (hOkU (hLO hy)) (hLO hy).2.2 (hLO hy).1.2
  have hcp := chart_pairing_C2 (ch := R) cb μ hE hRN hRinj hRreg hW₁φ hW₂'C hL hLO hW₁R0 hW₂'R0 hHL
  -- comparing the integrands
  have hW₁ev : ∀ y ∈ (c k).U, y ∉ K' →
      (W₁ ∘ (c k).φ) =ᶠ[𝓝 y] ((0 : V × ℝ → V × ℝ) ∘ (c k).φ) := fun y hy hyK =>
    field_eventually_zero hK' hK'U hW₁0 hy (hnot y hy hyK)
  have hW₂ev : ∀ y ∈ K', (W₂' ∘ (c k).φ) =ᶠ[𝓝 y] (W₂ ∘ (c k).φ) := fun y hy => by
    filter_upwards [hθ1 y hy, hOk.mem_nhds (hK'R hy)] with z hz hzO
    simp only [Function.comp_apply]
    rw [show (c k).φ z = R.φ z from rfl, hW₂'φ z hzO, hz, one_smul]
  have hLHS : ∫ y in R.U, (hdensP R cb W₁ W₂' y - hh * (orientC R N cb y * vmix R cb W₁ W₂' y)) ∂μ =
      ∫ y in (c k).U, (hdensP (c k) cb W₁ W₂ y -
        hh * (orientC (c k) N cb y * vmix (c k) cb W₁ W₂ y)) ∂μ := by
    have hzero : ∀ y ∈ (c k).U, y ∉ K' → hdensP (c k) cb W₁ W₂ y -
        hh * (orientC (c k) N cb y * vmix (c k) cb W₁ W₂ y) = 0 := fun y hy hyK => by
      obtain ⟨e1, e2, -, -⟩ := densities_eq_zero_of_eventually cb (hW₁ev y hy hyK) W₂
      simp [e1, e2]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (c k).isOpen.measurableSet hOkU
      fun y hy => hzero y hy.1 fun h => hy.2 (hK'R h)]
    refine setIntegral_congr_fun hOk.measurableSet fun y hy => ?_
    by_cases hyK : y ∈ K'
    · obtain ⟨e1, e2⟩ := densities_congr cb (ch := c k) (Eventually.of_forall fun _ => rfl)
        (hW₂ev y hyK)
      show hdensP (c k) cb W₁ W₂' y - hh * (orientC (c k) N cb y * vmix (c k) cb W₁ W₂' y) = _
      rw [e1, e2]
    · obtain ⟨e1, e2, -, -⟩ := densities_eq_zero_of_eventually cb (hW₁ev y (hOkU hy) hyK) W₂'
      obtain ⟨e3, e4, -, -⟩ := densities_eq_zero_of_eventually cb (hW₁ev y (hOkU hy) hyK) W₂
      show hdensP (c k) cb W₁ W₂' y - hh * (orientC (c k) N cb y * vmix (c k) cb W₁ W₂' y) = _
      rw [e1, e2, e3, e4]
  have hspeed₁ : ∀ y ∈ (c k).U, y ∉ K' →
      (fun z => speedFn N W₁ ((c k).φ z)) =ᶠ[𝓝 y] fun _ => 0 := fun y hy hyK => by
    filter_upwards [hW₁ev y hy hyK] with z hz
    exact speedFn_eq_zero hz
  have hRHS : ∫ y in R.U, sigmaHDensity R N cb y * (gradPair R N (speedFn N W₁) (speedFn N W₂') y -
      qC R N y * speedFn N W₁ (R.φ y) * speedFn N W₂' (R.φ y)) ∂μ =
      ∫ y in (c k).U, sigmaHDensity (c k) N cb y *
        jacDens c N (speedFn N W₁) (speedFn N W₂) k y ∂μ := by
    have hzero : ∀ y ∈ (c k).U, y ∉ K' →
        sigmaHDensity (c k) N cb y * jacDens c N (speedFn N W₁) (speedFn N W₂) k y = 0 :=
      fun y hy hyK => by
        rw [jacDens_comm, jacDens_eq_zero_of_eventually (hspeed₁ y hy hyK), mul_zero]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (c k).isOpen.measurableSet hOkU
      fun y hy => hzero y hy.1 fun h => hy.2 (hK'R h)]
    refine setIntegral_congr_fun hOk.measurableSet fun y hy => ?_
    show sigmaHDensity (c k) N cb y * jacDens c N (speedFn N W₁) (speedFn N W₂') k y = _
    by_cases hyK : y ∈ K'
    · congr 1
      refine jacDens_congr_right ?_
      filter_upwards [hW₂ev y hyK] with z hz
      simp only [Function.comp_apply] at hz
      simp only [speedFn, hz]
    · rw [jacDens_comm, jacDens_eq_zero_of_eventually (hspeed₁ y (hOkU hy) hyK), jacDens_comm,
        jacDens_eq_zero_of_eventually (hspeed₁ y (hOkU hy) hyK)]
  rw [← hLHS, ← hRHS]
  exact hcp

end HPerimeterData

end OneChart

/-! ### P3: localization by the smooth partition -/

section Localize

namespace HPerimeterData

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

lemma hessF_sum_left (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) (hh : ℝ) {κ : Type*} (t : Finset κ)
    {U : κ → V × ℝ → V × ℝ} (hU : ∀ k, ContDiff ℝ 1 (U k)) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) :
    σ.hessF b N hh (fun p => ∑ k ∈ t, U k p) W = ∑ k ∈ t, σ.hessF b N hh (U k) W := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := σ.hessF_smul_left (b := b) (N := N) hh (W := W) (contDiff_const (c := (0 : V × ℝ)))
      (0 : ℝ)
    simp only [zero_smul, zero_mul] at this
    simp only [Finset.sum_empty]
    exact this
  | insert a t ha ih =>
    have hsum : ContDiff ℝ 1 (fun p => ∑ k ∈ t, U k p) := ContDiff.sum fun k _ => hU k
    have e : (fun p => ∑ k ∈ insert a t, U k p) = U a + fun p => ∑ k ∈ t, U k p := by
      funext p; simp [Finset.sum_insert ha]
    rw [e, σ.hessF_add_left hn hN hh (hU a) hsum hW, ih, Finset.sum_insert ha]

lemma jacobiForm_congr_left {f f' g : V × ℝ → ℝ} (hff : ∀ p ∈ S, f p = f' p) :
    σ.jacobiForm N f g = σ.jacobiForm N f' g := by
  simp only [jacobiForm, HPerimeterData.integral]
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  rw [jacDens_congr_left (f' := f')]
  filter_upwards [(c i).isOpen.mem_nhds hy] with z hz
  exact hff _ ((c i).mapsTo hz)

/-- **CKL-JS Proposition 2.9 for `C²` fields** (`C²` hypersurfaces). -/
theorem localPairing_C2 (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) {K : Set (V × ℝ)}
    (hK : IsCompact K) (hKS : K ⊆ S) (hKreg : ∀ p ∈ K, (N p).1 ≠ 0) {hh : ℝ}
    (hO : ∃ O : Set (V × ℝ), IsOpen O ∧ K ⊆ O ∧
      ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∈ O → (N ((c i).φ y)).1 ≠ 0 → H0C (c i) N y = hh)
    {W₁ W₂ : V × ℝ → V × ℝ} (hW₁ : ContDiff ℝ 2 W₁) (hW₂ : ContDiff ℝ 2 W₂)
    (hW₁0 : ∀ p ∈ S, p ∉ K → W₁ p = 0) :
    σ.hessF (σ.cbasis h) N hh W₁ W₂ = σ.jacobiForm N (speedFn N W₁) (speedFn N W₂) := by
  classical
  have hV : 0 < Module.finrank ℂ V := by omega
  obtain ⟨O, hOo, hKO, hHO⟩ := hO
  obtain ⟨ρ, hρ⟩ := σ.exists_smoothChartPartition
  have hW₁1 : ContDiff ℝ 1 W₁ := hW₁.of_le (by norm_num)
  have hW₂1 : ContDiff ℝ 1 W₂ := hW₂.of_le (by norm_num)
  set W₁k : ι → V × ℝ → V × ℝ := fun k p => ρ k p • W₁ p
  have hW₁k : ∀ k, ContDiff ℝ 2 (W₁k k) := fun k => (hρ.smooth2 k).smul hW₁
  -- each piece is supported in one chart
  have hpiece : ∀ k ∈ σ.s, σ.hessF (σ.cbasis h) N hh (W₁k k) W₂ =
      σ.jacobiForm N (speedFn N (W₁k k)) (speedFn N W₂) := by
    intro k hk
    obtain ⟨L, hL, hLU, hLρ⟩ := hρ.tsupp k hk
    set K' := L ∩ (c k).φ ⁻¹' K
    have hK'c : IsClosed K' := ContinuousOn.preimage_isClosed_of_isClosed
      ((c k).contDiff.continuousOn.mono hLU) hL.isClosed hK.isClosed
    have hK' : IsCompact K' := hL.of_isClosed_subset hK'c inter_subset_left
    have hK'U : K' ⊆ (c k).U := fun y hy => hLU hy.1
    refine σ.pairing_one_chart hV hE h hN hk hK' hK'U hOo
      (fun y hy => ⟨hKO hy.2, hKreg _ hy.2⟩) (fun y hy hyO hr => hHO k y hy hyO hr)
      (hW₁k k) hW₂ fun p hp hpK => ?_
    by_cases hρ0 : ρ k p = 0
    · simp [W₁k, hρ0]
    · obtain ⟨y, hyL, rfl⟩ := hLρ p (subset_tsupport _ hρ0) hp
      have hpK : (c k).φ y ∉ K := fun h' => hpK ⟨y, ⟨hyL, h'⟩, rfl⟩
      simp [W₁k, hW₁0 _ hp hpK]
  -- the sum
  have hsumS : ∀ p ∈ S, (∑ k ∈ σ.s, W₁k k p) = W₁ p := fun p hp => by
    simp only [W₁k, ← Finset.sum_smul, hρ.sum_eq_one p hp, one_smul]
  have hHess : σ.hessF (σ.cbasis h) N hh W₁ W₂ =
      σ.hessF (σ.cbasis h) N hh (fun p => ∑ k ∈ σ.s, W₁k k p) W₂ := by
    refine σ.hessF_congr_left_chart hh fun i y hy => Or.inl ?_
    filter_upwards [(c i).isOpen.mem_nhds hy] with z hz
    simp only [Function.comp_apply]
    rw [hsumS _ ((c i).mapsTo hz)]
  rw [hHess, σ.hessF_sum_left hn hN _ hh σ.s (fun k => (hW₁k k).of_le (by norm_num)) hW₂1,
    Finset.sum_congr rfl hpiece]
  -- the Jacobi side
  have hcov : ∀ p ∈ S, ∃ i, p ∈ (c i).φ '' (c i).U := fun p hp => σ.exists_chart hp
  obtain ⟨Nb, hNb, hNbS⟩ := exists_contDiff_extension hE hS c hcov hN.contDiff
  have htest : ∀ k ∈ σ.s, IsRegTest c N (speedFn N (W₁k k)) := by
    intro k _
    refine isRegTest_speedFn hN hNb.continuous hNbS ((hW₁k k).of_le (by norm_num)) hK hKS hKreg
      fun p hp hpK => ?_
    simp [W₁k, hW₁0 p hp hpK]
  rw [← σ.jacobiForm_sum_left hV hE hN σ.s htest (isRegC1_speedFn hN hW₂1)]
  refine σ.jacobiForm_congr_left fun p hp => ?_
  have hlin : speedFn N (fun q => ∑ k ∈ σ.s, W₁k k q) p = ∑ k ∈ σ.s, speedFn N (W₁k k) p := by
    simp only [speedFn, ← Finset.sum_div]
    congr 1
    rw [← g1Lin_apply, map_sum]
    rfl
  rw [← hlin]
  simp only [speedFn, hsumS p hp]

end HPerimeterData

end Localize

end PansuC2
