/-
**CKL-RIG Lemma B.1** (`n ≥ 2`), global form on a compact hypersurface: if a horizontal
tangent field `Y` on `Σ_reg` with `|Y| ≤ C/|N_H|` has weak horizontal divergence `f ∈ L¹(σ_H)` on
`Σ_reg` (tested with `C¹` functions vanishing near `Σ_char`), then the weak identity
`∫ ψ f dσ_H = −∫ ⟨Y, ∇^H_Σ ψ⟩ dσ_H` holds for every `C¹` function `ψ` on `Σ`; in particular
`∫_Σ f dσ_H = 0`.

Chart form: `⟨Y, ∇^H_Σ ψ⟩(φ(y)) = D(ψ∘φ)_y[lift(Y)]` (`dirDer`), `C¹` functions on `Σ` are ambient
functions `ψ` with `ψ ∘ φ_i ∈ C¹(U_i)` for every chart (`IsChartC1`). Proof as in the source: test with
`ψ ψ_τ`, `ψ_τ = ψ(|N_H|/τ)` the cut-off of `FirstVariation.lean`; the error term is
`O(τ⁻¹ |{|N_H| < 2τ}|) = O(τ^{n−1})` by CKL-JS Corollary 2.2 (`cut_error_bound'`, the bound of
`cut_error_bound` for an arbitrary bounded chart field), and dominated convergence removes the cut-off.
-/
module

public import PansuC2.EnergyIntegrable

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

section Cut

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ} [MeasurableSpace E] [BorelSpace E]

/-- **The cut-off error is `O(τ^{n−1})`** for any chart field `A` bounded on `K` (the proof of
`cut_error_bound`, which is the case `A = pVec`). -/
lemma cut_error_bound' (hn : 2 ≤ Module.finrank ℂ V) (hN : ChartNormal ch N) {A : E → E}
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U) {w : E → ℝ} {Bw : ℝ} (hBw : 0 ≤ Bw)
    (hw1 : ∀ z ∈ K, |w z| ≤ Bw) (hw0 : ∀ z ∈ ch.U, z ∉ K → w z = 0) {BA : ℝ} (hBA0 : 0 ≤ BA)
    (hBA : ∀ z ∈ K, ‖A z‖ ≤ BA) :
    ∃ C τ₀, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ < τ₀ →
      |∫ z in ch.U, w z * fderiv ℝ (fun z => cutoff N τ (ch.φ z)) z (A z) ∂b.addHaar| ≤
        C * τ ^ (Module.finrank ℂ V - 1) := by
  set μ := b.addHaar
  set n := Module.finrank ℂ V
  obtain ⟨L, hL0, hL⟩ := exists_fderiv_cutψ_bound
  have hNφc : ContinuousOn (fderiv ℝ (N ∘ ch.φ)) ch.U :=
    hN.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  obtain ⟨BN, hBN0, hBN⟩ := exists_nonneg_bound (F := E →L[ℝ] V × ℝ) hK (hNφc.mono hKU)
  obtain ⟨Bc, hBc0, hBc⟩ := exists_nonneg_bound hK ((continuousOn_chartDet hN b).mono hKU)
  set Bc' := Bc + 1
  have hBc' : 0 < Bc' := by positivity
  obtain ⟨δ, hδ, r₀, hr₀, Cs, hCs, hsub⟩ :=
    chart_uniform_sublevel_measure hN b (W := 0) contDiff_const hK hKU μ
  refine ⟨Bw * L * BN * BA * Cs.toReal * (3 * Bc') ^ n, r₀ / (3 * Bc'), by positivity,
    fun τ hτ hτ₀ => ?_⟩
  set r := 3 * Bc' * τ
  have hr : 0 < r := by positivity
  have hrr : r < r₀ := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * Bc')).mp hτ₀
    simp only [r]; linarith
  set B := K ∩ {y | ‖gdens0 ch b y‖ < r}
  have hBm : MeasurableSet B := by
    have ho : IsOpen (ch.U ∩ gdens0 ch b ⁻¹' {v : V | ‖v‖ < r}) :=
      (continuousOn_gdens0 (ch := ch) b).isOpen_inter_preimage ch.isOpen
        (isOpen_lt continuous_norm continuous_const)
    have : B = K ∩ (ch.U ∩ gdens0 ch b ⁻¹' {v : V | ‖v‖ < r}) := by
      ext z; constructor
      · rintro ⟨hz, hz'⟩; exact ⟨hz, hKU hz, hz'⟩
      · rintro ⟨hz, -, hz'⟩; exact ⟨hz, hz'⟩
    rw [this]; exact hK.isClosed.measurableSet.inter ho.measurableSet
  have hμB : μ B ≤ Cs * ENNReal.ofReal (r ^ n) := by
    have := hsub 0 (by simpa using hδ) r hr hrr
    simpa [B] using this
  set M := Bw * (L / τ * BN * BA)
  have hM0 : 0 ≤ M := by positivity
  have hbound : ∀ z ∈ ch.U, ‖w z * fderiv ℝ (fun z => cutoff N τ (ch.φ z)) z (A z)‖ ≤
      B.indicator (fun _ => M) z := by
    intro z hzU
    by_cases hzK : z ∈ K
    · by_cases hd : fderiv ℝ (fun z => cutoff N τ (ch.φ z)) z = 0
      · rw [hd, zero_apply, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hM0) z
      · have hle : ‖(N (ch.φ z)).1‖ ≤ 2 * τ := by
          by_contra h
          exact hd (fderiv_cutoff_eq_zero hN hτ hzU (Or.inr (not_le.mp h)))
        have hzB : z ∈ B := by
          refine ⟨hzK, ?_⟩
          show ‖gdens0 ch b z‖ < r
          rw [gdens0_chart b hN hzU, norm_smul, norm_neg]
          have h1 := hBc z hzK
          calc ‖chartDet ch N b z‖ * ‖(N (ch.φ z)).1‖ ≤ Bc * (2 * τ) :=
                mul_le_mul h1 hle (norm_nonneg _) hBc0
            _ < r := by simp only [r, Bc']; nlinarith
        rw [Set.indicator_of_mem hzB, norm_mul, Real.norm_eq_abs]
        calc |w z| * ‖fderiv ℝ (fun z => cutoff N τ (ch.φ z)) z (A z)‖
            ≤ Bw * (L / τ * BN * BA) := by
              refine mul_le_mul (hw1 z hzK) ?_ (norm_nonneg _) hBw
              refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
              refine mul_le_mul ((norm_fderiv_cutoff_le hN hτ hL hzU).trans ?_) (hBA z hzK)
                (norm_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left (hBN z hzK) (by positivity)
          _ = M := rfl
    · rw [hw0 z hzU hzK, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hM0) z
  have hint : Integrable (B.indicator fun _ => M) (μ.restrict ch.U) := by
    have hBfin : μ B < ⊤ := (measure_mono inter_subset_left).trans_lt hK.measure_lt_top
    exact ((integrableOn_const hBfin.ne).integrable_indicator hBm).restrict
  have := norm_integral_le_of_norm_le hint ((ae_restrict_mem ch.isOpen.measurableSet).mono hbound)
  rw [integral_indicator_const M hBm, Real.norm_eq_abs, smul_eq_mul] at this
  refine this.trans ?_
  have hB2 : (μ.restrict ch.U).real B ≤ Cs.toReal * r ^ n := by
    rw [measureReal_def, Measure.restrict_apply hBm]
    have hBU : B ∩ ch.U = B := Set.inter_eq_left.mpr fun z hz => hKU hz.1
    rw [hBU]
    calc (μ B).toReal ≤ (Cs * ENNReal.ofReal (r ^ n)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hCs ENNReal.ofReal_ne_top) hμB
      _ = Cs.toReal * r ^ n := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hpow : τ ^ n = τ * τ ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc (μ.restrict ch.U).real B * M ≤ (Cs.toReal * r ^ n) * M :=
        mul_le_mul_of_nonneg_right hB2 hM0
    _ = Bw * L * BN * BA * Cs.toReal * (3 * Bc') ^ n * τ ^ (n - 1) := by
        simp only [M, r]
        rw [mul_pow, hpow]
        field_simp


end Cut

/-- `⟨Y, ∇^H_Σ ψ⟩ = Yψ` at `φ(y)`, for the horizontal tangent field with horizontal part `Y`. -/
def dirDer (ch : C2Chart E S) (Y : V × ℝ → V) (ψ : V × ℝ → ℝ) (y : E) : ℝ :=
  fderiv ℝ (fun z => ψ (ch.φ z)) y (lift ch y (Y (ch.φ y)))

/-- `ψ` is a `C¹` function on `Σ`: `ψ ∘ φ_i` is `C¹` on every chart domain. -/
def IsChartC1 {ι : Type*} (c : ι → C2Chart E S) (ψ : V × ℝ → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ 1 (fun y => ψ ((c i).φ y)) (c i).U

section Bounds

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- The lift is bounded on compact parts of a chart: `|lift X| ≤ B |X|`. -/
lemma exists_lift_bound (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ ch.U) :
    ∃ B, 0 ≤ B ∧ ∀ y ∈ K, ∀ X ∈ horSpace (N (ch.φ y)), ‖lift ch y X‖ ≤ B * ‖X‖ := by
  obtain ⟨B, hB0, hB⟩ := exists_liftC_bound b hN hK hKU 1
  refine ⟨B, hB0, fun y hy X hX => ?_⟩
  rw [← liftC_eq b hE hN (hKU hy) hX]
  by_cases hX0 : X = 0
  · subst hX0
    have : liftC b ch N y 0 = 0 := (liftCL b ch N y).map_zero
    simp [this]
  · have hn : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    have h1 : liftC b ch N y X = ‖X‖ • liftC b ch N y (‖X‖⁻¹ • X) := by
      change liftCL b ch N y X = ‖X‖ • liftCL b ch N y (‖X‖⁻¹ • X)
      rw [map_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have h2 : ‖‖X‖⁻¹ • X‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    rw [h1, norm_smul, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB y hy _ h2) (norm_nonneg _)

end Bounds

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- A chart density continuous on `Σ_reg`, bounded on compact parts of the chart off `Σ_char`, and
vanishing where `χ_i = 0` is integrable on the chart. -/
lemma integrableOn_of_reg (hV : 0 < Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : IsUnitNormal S c N) {i : ι}
    (hi : i ∈ σ.s) {F : E → ℝ}
    (hFc : ContinuousOn F {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0})
    (hF0 : ∀ y ∈ (c i).U, σ.χ i ((c i).φ y) = 0 → F y = 0)
    (hFb : ∀ K, IsCompact K → K ⊆ (c i).U → ∃ C, ∀ y ∈ K, (N ((c i).φ y)).1 ≠ 0 → |F y| ≤ C) :
    IntegrableOn F (c i).U σ.basis.addHaar := by
  set μ := σ.basis.addHaar
  set U := (c i).U
  set Ur := {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0}
  have hUr : IsOpen Ur := isOpen_reg (hN.chart i)
  obtain ⟨K, hK, hKU, hK0⟩ := σ.compactSupport i hi
  have hnull := addHaar_charSet_eq_zero hV hE (hN.chart i) μ
  have hmeas : AEStronglyMeasurable F (μ.restrict Ur) := hFc.aestronglyMeasurable hUr.measurableSet
  have hUeq : μ.restrict U = μ.restrict Ur := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun y hy => ?_) hnull
      exact ⟨hy.1, by_contra fun h => hy.2 ⟨hy.1, h⟩⟩
    · convert measure_empty (μ := μ)
      ext y; simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
      intro hy; exact hy.1
  rw [← hUeq] at hmeas
  obtain ⟨C, hC⟩ := hFb K hK hKU
  have hIK : IntegrableOn F K μ := by
    refine IntegrableOn.of_bound hK.measure_lt_top (hmeas.mono_set hKU) C ?_
    filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hnull)] with y hy hyc
    rw [Real.norm_eq_abs]
    exact hC y hy fun h0 => hyc ⟨hKU hy, h0⟩
  exact integrableOn_of_zero_off (c i).isOpen hIK fun y hyU hyK => hF0 y hyU (hK0 y hyU hyK)

/-- The proof of CKL-RIG Lemma B.1 for one `C¹` function `ψ`: if `ψ f ∈ L¹(σ_H)` and the weak
identity holds for the cut-off functions `ψ ψ_τ` (`ψ_τ = cutoff N τ`, zero on `{|N_H| ≤ τ}`), then it holds
for `ψ`. -/
theorem divergence_extension_cut (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {Y : V × ℝ → V} (hYh : ∀ p ∈ S, Y p ∈ horSpace (N p))
    (hYc : ∀ i, ContinuousOn (fun y => Y ((c i).φ y)) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0})
    (hYb : ∃ C, ∀ p ∈ S, ‖Y p‖ * ‖(N p).1‖ ≤ C)
    {f : V × ℝ → ℝ} {ψ : V × ℝ → ℝ} (hψ : IsChartC1 c ψ)
    (hψf : σ.Integrable N fun i y => ψ ((c i).φ y) * f ((c i).φ y))
    (hdiv : ∀ τ > 0, σ.integral N (fun i y => dirDer (c i) Y (fun p => ψ p * cutoff N τ p) y) =
        -σ.integral N (fun i y => (ψ ((c i).φ y) * cutoff N τ ((c i).φ y)) * f ((c i).φ y))) :
    σ.integral N (fun i y => dirDer (c i) Y ψ y) =
      -σ.integral N (fun i y => ψ ((c i).φ y) * f ((c i).φ y)) := by
  classical
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  have hV : 0 < Module.finrank ℂ V := by omega
  set μ := σ.basis.addHaar
  have hμ : μ = b.addHaar := (Module.Basis.addHaar_reindex _ _).symm
  obtain ⟨CY, hCY⟩ := hYb
  set reg : ι → Set E := fun i => {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0}
  have hregU : ∀ i, reg i ⊆ (c i).U := fun i y hy => hy.1
  have hsig : ∀ i, ∀ y ∈ (c i).U, sigmaHDensity (c i) N σ.basis y =
      ‖(N ((c i).φ y)).1‖ * |chartDet (c i) N b y| := fun i y hy => by
    rw [← sigmaHDensity_reindex (c i) N σ.basis (finCongr h)]
    exact sigmaHDensity_eq_abs hN b hy
  -- continuity of the lift of `Y` and of `Yψ` on `Σ_reg`
  have hL : ∀ i, ContinuousOn (fun y => lift (c i) y (Y ((c i).φ y))) (reg i) := by
    intro i y hy
    have hop : reg i ∈ 𝓝 y := (isOpen_reg (hN.chart i)).mem_nhds hy
    have hX : ContinuousAt (fun z => Y ((c i).φ z)) y := (hYc i).continuousAt hop
    refine ((continuousAt_liftC_comp b (hN.chart i) hy.1 hX).congr ?_).continuousWithinAt
    filter_upwards [(c i).isOpen.mem_nhds hy.1] with z hz
    exact liftC_eq b hE (hN.chart i) hz (hYh _ ((c i).mapsTo hz))
  have hDc : ∀ (g : V × ℝ → ℝ), IsChartC1 c g → ∀ i,
      ContinuousOn (fderiv ℝ (fun z => g ((c i).φ z))) (c i).U := fun g hg i =>
    (hg i).continuousOn_fderiv_of_isOpen (c i).isOpen le_rfl
  have hdirc : ∀ (g : V × ℝ → ℝ), IsChartC1 c g → ∀ i,
      ContinuousOn (fun y => dirDer (c i) Y g y) (reg i) := fun g hg i =>
    ((hDc g hg i).mono (hregU i)).clm_apply (hL i)
  -- the key bound: `σ_H-density · |lift Y|` is bounded on compact parts of the charts
  have key : ∀ i ∈ σ.s, ∀ K, IsCompact K → K ⊆ (c i).U → ∃ B, 0 ≤ B ∧ ∀ y ∈ K, y ∈ reg i →
      σ.weight N i y * ‖lift (c i) y (Y ((c i).φ y))‖ ≤ B := by
    intro i _ K hK hKU
    obtain ⟨BL, hBL0, hBL⟩ := exists_lift_bound hE (hN.chart i) b hK hKU
    obtain ⟨Bχ, hBχ0, hBχ⟩ := exists_nonneg_bound hK
      (((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mono hKU)
    obtain ⟨Bc, hBc0, hBc⟩ := exists_nonneg_bound hK
      ((continuousOn_chartDet (hN.chart i) b).mono hKU)
    refine ⟨Bχ * Bc * BL * max CY 0, by positivity, fun y hy hyr => ?_⟩
    have hp : (c i).φ y ∈ S := (c i).mapsTo hyr.1
    have h1 : ‖lift (c i) y (Y ((c i).φ y))‖ ≤ BL * ‖Y ((c i).φ y)‖ := hBL y hy _ (hYh _ hp)
    have h2 : ‖Y ((c i).φ y)‖ * ‖(N ((c i).φ y)).1‖ ≤ max CY 0 :=
      (hCY _ hp).trans (le_max_left _ _)
    have hχ := hBχ y hy
    have hc := hBc y hy
    simp only [Function.comp_apply, Real.norm_eq_abs] at hχ hc
    rw [weight, hsig i y hyr.1]
    have hχ0 : 0 ≤ σ.χ i ((c i).φ y) := σ.nonneg _ _
    calc σ.χ i ((c i).φ y) * (‖(N ((c i).φ y)).1‖ * |chartDet (c i) N b y|) *
          ‖lift (c i) y (Y ((c i).φ y))‖
        ≤ σ.χ i ((c i).φ y) * (‖(N ((c i).φ y)).1‖ * |chartDet (c i) N b y|) *
          (BL * ‖Y ((c i).φ y)‖) := by gcongr
      _ = σ.χ i ((c i).φ y) * |chartDet (c i) N b y| * BL *
          (‖Y ((c i).φ y)‖ * ‖(N ((c i).φ y)).1‖) := by ring
      _ ≤ Bχ * Bc * BL * max CY 0 := by
          have : σ.χ i ((c i).φ y) ≤ Bχ := (le_abs_self _).trans hχ
          gcongr
  -- a generic integrability statement for `w · (h · Dg[lift Y])`
  have hint : ∀ i ∈ σ.s, ∀ (g : V × ℝ → ℝ), IsChartC1 c g → ∀ (k : E → ℝ),
      ContinuousOn k (c i).U →
      IntegrableOn (fun y => σ.weight N i y * (k y * dirDer (c i) Y g y)) (c i).U μ := by
    intro i hi g hg k hk
    refine σ.integrableOn_of_reg hV hE hN hi ?_ ?_ ?_
    · exact ((σ.continuousOn_weight hN i).mono (hregU i)).mul
        ((hk.mono (hregU i)).mul (hdirc g hg i))
    · intro y _ h0; simp [weight, h0]
    · intro K hK hKU
      obtain ⟨B, hB0, hB⟩ := key i hi K hK hKU
      obtain ⟨Bk, hBk0, hBk⟩ := exists_nonneg_bound hK (hk.mono hKU)
      obtain ⟨BD, hBD0, hBD⟩ := exists_nonneg_bound (F := E →L[ℝ] ℝ) hK ((hDc g hg i).mono hKU)
      refine ⟨Bk * BD * B, fun y hy hyr => ?_⟩
      have hw0 := σ.weight_nonneg (N := N) i y
      have hd : |dirDer (c i) Y g y| ≤ BD * ‖lift (c i) y (Y ((c i).φ y))‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ (fun z => g ((c i).φ z)) y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hBD y hy) (norm_nonneg _))
      have hkk : |k y| ≤ Bk := by rw [← Real.norm_eq_abs]; exact hBk y hy
      rw [abs_mul, abs_mul, abs_of_nonneg hw0]
      calc σ.weight N i y * (|k y| * |dirDer (c i) Y g y|)
          ≤ σ.weight N i y * (Bk * (BD * ‖lift (c i) y (Y ((c i).φ y))‖)) := by gcongr
        _ = Bk * BD * (σ.weight N i y * ‖lift (c i) y (Y ((c i).φ y))‖) := by ring
        _ ≤ Bk * BD * B := by gcongr; exact hB y hy ⟨hKU hy, hyr⟩
  -- the cut-off is a `C¹` function on `Σ`
  have hcutC : ∀ τ > 0, IsChartC1 c (cutoff N τ) := fun τ hτ i y hy =>
    (contDiffAt_cutoff (hN.chart i) hτ hy).contDiffWithinAt
  have hcutc : ∀ τ > 0, ∀ i, ContinuousOn (fun y => cutoff N τ ((c i).φ y)) (c i).U :=
    fun τ hτ i => (hcutC τ hτ i).continuousOn
  have hψc : ∀ i, ContinuousOn (fun y => ψ ((c i).φ y)) (c i).U := fun i => (hψ i).continuousOn
  have hI1 : ∀ i ∈ σ.s, IntegrableOn (fun y => σ.weight N i y * dirDer (c i) Y ψ y) (c i).U μ := by
    intro i hi
    have := hint i hi ψ hψ (fun _ => 1) continuousOn_const
    simpa using this
  have hI3 : ∀ i ∈ σ.s, IntegrableOn (fun y => σ.weight N i y * (ψ ((c i).φ y) * f ((c i).φ y)))
      (c i).U μ := by
    intro i hi
    exact hψf i hi
  -- the product rule
  have hprod : ∀ τ > 0, ∀ i, ∀ y ∈ (c i).U,
      dirDer (c i) Y (fun p => ψ p * cutoff N τ p) y =
        cutoff N τ ((c i).φ y) * dirDer (c i) Y ψ y +
          ψ ((c i).φ y) * dirDer (c i) Y (cutoff N τ) y := by
    intro τ hτ i y hy
    have h1 : DifferentiableAt ℝ (fun z => ψ ((c i).φ z)) y :=
      ((hψ i).contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ (fun z => cutoff N τ ((c i).φ z)) y :=
      (contDiffAt_cutoff (hN.chart i) hτ hy).differentiableAt one_ne_zero
    simp only [dirDer]
    rw [fderiv_fun_mul h1 h2]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  -- the identity for `τ > 0`
  set A1 : ℝ → ℝ := fun τ => ∑ i ∈ σ.s, ∫ y in (c i).U,
    cutoff N τ ((c i).φ y) * (σ.weight N i y * dirDer (c i) Y ψ y) ∂μ
  set A2 : ℝ → ℝ := fun τ => ∑ i ∈ σ.s, ∫ y in (c i).U,
    σ.weight N i y * (ψ ((c i).φ y) * dirDer (c i) Y (cutoff N τ) y) ∂μ
  set A3 : ℝ → ℝ := fun τ => ∑ i ∈ σ.s, ∫ y in (c i).U,
    cutoff N τ ((c i).φ y) * (σ.weight N i y * (ψ ((c i).φ y) * f ((c i).φ y))) ∂μ
  have hid : ∀ τ > 0, A1 τ + A2 τ = -A3 τ := by
    intro τ hτ
    have hd := hdiv τ hτ
    simp only [HPerimeterData.integral] at hd
    have hL : ∀ i ∈ σ.s, ∫ y in (c i).U, σ.weight N i y *
        dirDer (c i) Y (fun p => ψ p * cutoff N τ p) y ∂μ =
        ∫ y in (c i).U, cutoff N τ ((c i).φ y) * (σ.weight N i y * dirDer (c i) Y ψ y) ∂μ +
        ∫ y in (c i).U, σ.weight N i y * (ψ ((c i).φ y) * dirDer (c i) Y (cutoff N τ) y) ∂μ := by
      intro i hi
      have i1 := hint i hi ψ hψ _ (hcutc τ hτ i)
      have i2 := hint i hi (cutoff N τ) (hcutC τ hτ) _ (hψc i)
      rw [← integral_add (i1.congr_fun (fun y _ => by ring) (c i).isOpen.measurableSet) i2]
      refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
      rw [hprod τ hτ i y hy]; ring
    have hR : ∀ i ∈ σ.s, ∫ y in (c i).U, σ.weight N i y *
        ((ψ ((c i).φ y) * cutoff N τ ((c i).φ y)) * f ((c i).φ y)) ∂μ =
        ∫ y in (c i).U, cutoff N τ ((c i).φ y) *
          (σ.weight N i y * (ψ ((c i).φ y) * f ((c i).φ y))) ∂μ := by
      intro i _
      refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y _ => ?_
      ring
    rw [Finset.sum_congr rfl hL, Finset.sum_add_distrib, Finset.sum_congr rfl hR] at hd
    exact hd
  -- the limits
  have hT1 : Tendsto A1 (𝓝[>] 0) (𝓝 (σ.integral N fun i y => dirDer (c i) Y ψ y)) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    refine tendsto_cut_integral hV hE (hN.chart i) μ (hI1 i hi) fun τ hτ => ?_
    exact ((hcutc τ hτ i).aestronglyMeasurable (c i).isOpen.measurableSet).mul
      (hI1 i hi).aestronglyMeasurable
  have hT3 : Tendsto A3 (𝓝[>] 0)
      (𝓝 (σ.integral N fun i y => ψ ((c i).φ y) * f ((c i).φ y))) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    refine tendsto_cut_integral hV hE (hN.chart i) μ (hI3 i hi) fun τ hτ => ?_
    exact ((hcutc τ hτ i).aestronglyMeasurable (c i).isOpen.measurableSet).mul
      (hI3 i hi).aestronglyMeasurable
  have hT2 : Tendsto A2 (𝓝[>] 0) (𝓝 0) := by
    suffices hc : ∀ i ∈ σ.s, Tendsto (fun τ => ∫ y in (c i).U,
        σ.weight N i y * (ψ ((c i).φ y) * dirDer (c i) Y (cutoff N τ) y) ∂μ) (𝓝[>] 0) (𝓝 0) by
      simpa using tendsto_finsetSum σ.s hc
    intro i hi
    obtain ⟨K, hK, hKU, hK0⟩ := σ.compactSupport i hi
    obtain ⟨BL, hBL0, hBL⟩ := exists_lift_bound hE (hN.chart i) b hK hKU
    set w' : E → ℝ := fun y => σ.χ i ((c i).φ y) * ψ ((c i).φ y) * |chartDet (c i) N b y|
    have hw'c : ContinuousOn w' (c i).U :=
      (((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mul (hψc i)).mul
        (continuousOn_chartDet (hN.chart i) b).abs
    obtain ⟨Bw, hBw0, hBw⟩ := exists_nonneg_bound hK (hw'c.mono hKU)
    set A : E → E := fun y => ‖(N ((c i).φ y)).1‖ • lift (c i) y (Y ((c i).φ y))
    have hA : ∀ z ∈ K, ‖A z‖ ≤ BL * max CY 0 := by
      intro z hz
      have hp : (c i).φ z ∈ S := (c i).mapsTo (hKU hz)
      simp only [A, norm_smul, norm_norm]
      calc ‖(N ((c i).φ z)).1‖ * ‖lift (c i) z (Y ((c i).φ z))‖
          ≤ ‖(N ((c i).φ z)).1‖ * (BL * ‖Y ((c i).φ z)‖) :=
            mul_le_mul_of_nonneg_left (hBL z hz _ (hYh _ hp)) (norm_nonneg _)
        _ = BL * (‖Y ((c i).φ z)‖ * ‖(N ((c i).φ z)).1‖) := by ring
        _ ≤ BL * max CY 0 := mul_le_mul_of_nonneg_left
            ((hCY _ hp).trans (le_max_left _ _)) hBL0
    obtain ⟨C, τ₀, hτ₀, hCb⟩ := cut_error_bound' b hn (hN.chart i) (A := A) hK hKU (w := w')
      hBw0 (fun z hz => by rw [← Real.norm_eq_abs]; exact hBw z hz)
      (fun z hz hzK => by simp [w', hK0 z hz hzK]) (by positivity) hA
    have heq : ∀ τ, ∫ y in (c i).U,
        σ.weight N i y * (ψ ((c i).φ y) * dirDer (c i) Y (cutoff N τ) y) ∂μ =
        ∫ y in (c i).U, w' y * fderiv ℝ (fun z => cutoff N τ ((c i).φ z)) y (A y) ∂b.addHaar := by
      intro τ
      rw [hμ]
      refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
      simp only [w', A, dirDer, weight, hsig i y hy, map_smul, smul_eq_mul]
      ring
    have hpow : Tendsto (fun τ : ℝ => C * τ ^ (Module.finrank ℂ V - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ => C * τ ^ (Module.finrank ℂ V - 1)) (𝓝 0)
          (𝓝 (C * 0 ^ (Module.finrank ℂ V - 1))) :=
        ((continuous_pow _).tendsto 0).const_mul C
      rw [zero_pow (by omega), mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [Ioo_mem_nhdsGT hτ₀] with τ hτ
    rw [heq τ, Real.norm_eq_abs]
    exact hCb τ hτ.1 hτ.2
  have hlim : Tendsto (fun τ => A1 τ + A2 τ) (𝓝[>] 0)
      (𝓝 ((σ.integral N fun i y => dirDer (c i) Y ψ y) + 0)) := hT1.add hT2
  have hlim' : Tendsto (fun τ => A1 τ + A2 τ) (𝓝[>] 0)
      (𝓝 (-(σ.integral N fun i y => ψ ((c i).φ y) * f ((c i).φ y)))) := by
    refine hT3.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hid τ hτ).symm
  have := tendsto_nhds_unique hlim hlim'
  rwa [add_zero] at this

/-- **CKL-RIG Lemma B.1** (`n ≥ 2`, `𝒱 = Σ` compact): let `Y` be a horizontal tangent field
on `Σ_reg` (horizontal part `Y p ∈ ν_H^⊥`), continuous on `Σ_reg`, with `|Y| ≤ C/|N_H|`, whose weak
horizontal divergence on `Σ_reg` is `f ∈ L¹(σ_H)`:
`∫ ⟨Y, ∇^H_Σ ψ⟩ dσ_H = −∫ ψ f dσ_H` for every `C¹` function `ψ` on `Σ` vanishing where `|N_H| ≤ τ`
for some `τ > 0` (i.e. `ψ ∈ C¹_c(Σ_reg)`, `Σ` being compact). Then the identity holds for every
`C¹` function `ψ` on `Σ`. -/
theorem divergence_extension (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {Y : V × ℝ → V} (hYh : ∀ p ∈ S, Y p ∈ horSpace (N p))
    (hYc : ∀ i, ContinuousOn (fun y => Y ((c i).φ y)) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0})
    (hYb : ∃ C, ∀ p ∈ S, ‖Y p‖ * ‖(N p).1‖ ≤ C)
    {f : V × ℝ → ℝ} (hf : σ.Integrable N fun i y => f ((c i).φ y))
    (hdiv : ∀ ψ, IsChartC1 c ψ → (∃ τ > 0, ∀ p ∈ S, ‖(N p).1‖ ≤ τ → ψ p = 0) →
      σ.integral N (fun i y => dirDer (c i) Y ψ y) =
        -σ.integral N (fun i y => ψ ((c i).φ y) * f ((c i).φ y)))
    {ψ : V × ℝ → ℝ} (hψ : IsChartC1 c ψ) :
    σ.integral N (fun i y => dirDer (c i) Y ψ y) =
      -σ.integral N (fun i y => ψ ((c i).φ y) * f ((c i).φ y)) := by
  have hcutC : ∀ τ > 0, IsChartC1 c (cutoff N τ) := fun τ hτ i y hy =>
    (contDiffAt_cutoff (hN.chart i) hτ hy).contDiffWithinAt
  refine σ.divergence_extension_cut hn h hN hYh hYc hYb hψ (fun i hi => ?_) fun τ hτ => ?_
  · obtain ⟨K, hK, hKU, hK0⟩ := σ.compactSupport i hi
    have hψc : ContinuousOn (fun y => ψ ((c i).φ y)) (c i).U := (hψ i).continuousOn
    have h1 : IntegrableOn (fun y => ψ ((c i).φ y) * (σ.weight N i y * f ((c i).φ y))) K
        σ.basis.addHaar :=
      IntegrableOn.continuousOn_mul (hψc.mono hKU) ((hf i hi).mono_set hKU) hK
    refine integrableOn_of_zero_off (c i).isOpen ((h1.congr_fun (fun y _ => by ring)
      hK.measurableSet)) fun y hyU hyK => ?_
    simp [weight, hK0 y hyU hyK]
  · exact hdiv _ (fun i => (hψ i).mul (hcutC τ hτ i))
      ⟨τ, hτ, fun p _ hp => by rw [cutoff_eq_zero hτ hp, mul_zero]⟩

/-- **CKL-RIG Lemma B.1, "in particular"**: under the same hypotheses, `∫_Σ f dσ_H = 0`. -/
theorem integral_eq_zero_of_weak_div (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {Y : V × ℝ → V} (hYh : ∀ p ∈ S, Y p ∈ horSpace (N p))
    (hYc : ∀ i, ContinuousOn (fun y => Y ((c i).φ y)) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0})
    (hYb : ∃ C, ∀ p ∈ S, ‖Y p‖ * ‖(N p).1‖ ≤ C)
    {f : V × ℝ → ℝ} (hf : σ.Integrable N fun i y => f ((c i).φ y))
    (hdiv : ∀ ψ, IsChartC1 c ψ → (∃ τ > 0, ∀ p ∈ S, ‖(N p).1‖ ≤ τ → ψ p = 0) →
      σ.integral N (fun i y => dirDer (c i) Y ψ y) =
        -σ.integral N (fun i y => ψ ((c i).φ y) * f ((c i).φ y))) :
    σ.integral N (fun i y => f ((c i).φ y)) = 0 := by
  have h1 := σ.divergence_extension hn h hN hYh hYc hYb hf hdiv (ψ := fun _ => 1)
    (fun i => contDiffOn_const)
  have h0 : ∀ i y, dirDer (c i) Y (fun _ => (1 : ℝ)) y = 0 := by
    intro i y; simp [dirDer]
  simp only [h0, one_mul] at h1
  have hz : σ.integral N (fun (_ : ι) (_ : E) => (0 : ℝ)) = 0 := by
    simp [HPerimeterData.integral]
  linarith

end HPerimeterData

end PansuC2
