/-
CKL-RIG Lemma B.1 with a chart-wise right side (used in CKL-RIG Proposition 4.6, where the weak
divergence `−α LF` of `α²∇^H_Σ a` is given chart by chart): `divergence_extension_cut_chart`, the
one-function proof of CKL-RIG Lemma B.1 with `ψ f` replaced by a chart-wise integrand `F`.
-/
module

public import PansuC2.DivergenceExtension
public import PansuC2.ChartLift
public import PansuC2.FirstVariation
public import PansuC2.FluxIdentity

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

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- CKL-RIG Lemma B.1 for one `C¹` function `ψ`, with a chart-wise right side `F` (in the
source `F = ψ f`; here `f` need not be a function on the ambient space): the one-function
proof of CKL-RIG Lemma B.1: if `ψ f ∈ L¹(σ_H)` and the weak
identity holds for the cut-off functions `ψ ψ_τ` (`ψ_τ = cutoff N τ`, zero on `{|N_H| ≤ τ}`), then it holds
for `ψ`. -/
theorem divergence_extension_cut_chart (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {Y : V × ℝ → V} (hYh : ∀ p ∈ S, Y p ∈ horSpace (N p))
    (hYc : ∀ i, ContinuousOn (fun y => Y ((c i).φ y)) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0})
    (hYb : ∃ C, ∀ p ∈ S, ‖Y p‖ * ‖(N p).1‖ ≤ C)
    {F : ι → E → ℝ} {ψ : V × ℝ → ℝ} (hψ : IsChartC1 c ψ)
    (hψf : σ.Integrable N F)
    (hdiv : ∀ τ > 0, σ.integral N (fun i y => dirDer (c i) Y (fun p => ψ p * cutoff N τ p) y) =
        -σ.integral N (fun i y => cutoff N τ ((c i).φ y) * F i y)) :
    σ.integral N (fun i y => dirDer (c i) Y ψ y) = -σ.integral N F := by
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
  have hI3 : ∀ i ∈ σ.s, IntegrableOn (fun y => σ.weight N i y * F i y)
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
    cutoff N τ ((c i).φ y) * (σ.weight N i y * F i y) ∂μ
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
        (cutoff N τ ((c i).φ y) * F i y) ∂μ =
        ∫ y in (c i).U, cutoff N τ ((c i).φ y) *
          (σ.weight N i y * F i y) ∂μ := by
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
      (𝓝 (σ.integral N F)) := by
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
      (𝓝 (-(σ.integral N F))) := by
    refine hT3.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hid τ hτ).symm
  have := tendsto_nhds_unique hlim hlim'
  rwa [add_zero] at this

end HPerimeterData

end PansuC2
