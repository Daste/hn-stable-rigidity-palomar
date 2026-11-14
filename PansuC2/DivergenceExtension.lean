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

public import PansuC2.CharNull
public import PansuC2.ChartPartition
public import PansuC2.EnergyIntegrable
public import PansuC2.FirstVariation
public import PansuC2.SublevelChart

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

end HPerimeterData

end PansuC2
