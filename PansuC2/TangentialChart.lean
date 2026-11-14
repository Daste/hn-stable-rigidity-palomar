/-
tangential invariance of Hess_h in one chart, across the characteristic set.

For a `C¹` ambient field `U` tangent to `Σ` along an injective chart (`g₁(N, U) = 0`) and vanishing off a
compact `K` of the chart domain, and a `C²` ambient field `W`, with `Y = (DW)(U)`:

  `∫ (b(U, W) − h ε v_{UW}) dy = −∫ (δp[Y] − h ε δv[Y]) dy` (`integral_hd_tangent_cut`).

Proof. Write `U∘φ = Dφ ξ` (`ξ = tanCoord`, `C¹`, zero off `K`). The pointwise identities of
`PairingTangent.lean` give `b(U,W) + δp[Y] = div(δp[W] ξ)` at noncharacteristic points and
`v_{UW} + δv[Y] = div(δv[W] ξ)` everywhere. The volume flux `ε δv[W] ξ` is `C¹` on the whole chart
(Stokes). The perimeter flux `δp[W] ξ` is only defined off `Σ_char`: it is cut off by
`ψ_τ = ψ(|N_H|/τ)`, the error `∫ δp[W] Dψ_τ[ξ]` is `O(τ^{n−1})` by CKL-JS Corollary 2.2 (`cut_error_bound'`),
and dominated convergence removes the cut-off (`n ≥ 2`). This replaces the `s`-derivative argument of the
source (Steps 2–3 of the proof of tangential invariance of Hess_h) by the cut-off argument of CKL-RIG Lemma B.1;
no smoothing of the chart and no regularity beyond `C²` of the chart are needed.
-/
module

public import PansuC2.ChartLocality
public import PansuC2.ChartPartition
public import PansuC2.DivergenceExtension
public import PansuC2.PairingAlgebra
public import PansuC2.PairingChart
public import PansuC2.PairingTangent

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

section Congr

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S}

lemma pdot_congr {W W' : V × ℝ → V × ℝ} {y : E} (h : (W ∘ ch.φ) =ᶠ[𝓝 y] (W' ∘ ch.φ)) :
    pdot ch b W y = pdot ch b W' y := by
  simp only [pdot, gdot, gB_congr b h]

lemma vdot_congr {W W' : V × ℝ → V × ℝ} {y : E} (h : (W ∘ ch.φ) =ᶠ[𝓝 y] (W' ∘ ch.φ)) :
    vdot ch b W y = vdot ch b W' y := by
  have e : W (ch.φ y) = W' (ch.φ y) := h.eq_of_nhds
  simp only [vdot, vB_congr b h, e]

/-- `(W∘φ)` and `Wof (W∘φ) ∘ φ` agree near every point of an injective chart. -/
lemma comp_eventually_Wof (hinj : InjOn ch.φ ch.U) (W : V × ℝ → V × ℝ) {y : E} (hy : y ∈ ch.U) :
    (W ∘ ch.φ) =ᶠ[𝓝 y] (Wof ch (W ∘ ch.φ) ∘ ch.φ) := by
  filter_upwards [ch.isOpen.mem_nhds hy] with z hz
  simp only [Function.comp_apply, Wof_apply hinj _ hz]

end Congr

section TangentCut

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- `b(U, W)` is integrable on compact parts of a chart (`n ≥ 2`; `|b| ≤ |G_{UW}| + 2|Ġ_U||Ġ_W|/|G|`). -/
lemma integrableOn_hdensP_compact (hn : 2 ≤ Module.finrank ℂ V) (hN : ChartNormal ch N)
    {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ ch.U) : IntegrableOn (hdensP ch b U W) K b.addHaar := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hK ((continuousOn_gmix (ch := ch) b hU hW).mono hKU)
  obtain ⟨A, hA0, hA⟩ := exists_nonneg_bound hK ((continuousOn_gdot (ch := ch) b hU).mono hKU)
  obtain ⟨B, hB0, hB⟩ := exists_nonneg_bound hK ((continuousOn_gdot (ch := ch) b hW).mono hKU)
  have hinv : IntegrableOn (fun y => ‖gdens0 ch b y‖⁻¹) K b.addHaar := by
    have := integrableOn_inv_norm_gdens hn hN b (W := 0) contDiff_const hK hKU
    simpa using this
  refine ((integrableOn_const (C := M) hK.measure_lt_top.ne).add
    (hinv.const_mul (2 * (A * B)))).mono' (aestronglyMeasurable_hdensP b hKm hKU _ hU hW) ?_
  filter_upwards [ae_restrict_mem hKm] with y hy
  rw [Real.norm_eq_abs]
  refine (abs_hdensP_le b U W y).trans ?_
  simp only [Pi.add_apply]
  have h1 := hM y hy
  have h2 : 2 * (‖gdot ch b U y‖ * ‖gdot ch b W y‖) ≤ 2 * (A * B) := by
    have := mul_le_mul (hA y hy) (hB y hy) (norm_nonneg _) hA0
    linarith
  rw [div_eq_mul_inv]
  have := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (norm_nonneg (gdens0 ch b y)))
  linarith

/-- The derivative of `W` along `U`, `(DW)(U)`, as an ambient field. -/
def derAlong (W U : V × ℝ → V × ℝ) : V × ℝ → V × ℝ := fun p => fderiv ℝ W p (U p)

lemma contDiff_derAlong {W U : V × ℝ → V × ℝ} (hW : ContDiff ℝ 2 W) (hU : ContDiff ℝ 1 U) :
    ContDiff ℝ 1 (derAlong W U) :=
  (hW.fderiv_right (m := 1) (by norm_num)).clm_apply hU

/-- **tangential invariance of Hess_h in one chart** (the identity `Hess_h(U, W) = −δ𝓕_h[(DW)(U)]` of its proof, on a
`C²` hypersurface, `n ≥ 2`, no stationarity): for a `C¹` field `U` tangent along an injective chart and
vanishing off a compact `K` of the chart domain, and a `C²` field `W`,
`∫ (b(U,W) − h ε v_{UW}) = −∫ (δp[(DW)U] − h ε δv[(DW)U])`. -/
theorem integral_hd_tangent_cut (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hinj : InjOn ch.φ ch.U) {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 2 W)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U) (hU0 : ∀ y ∈ ch.U, y ∉ K → U (ch.φ y) = 0)
    (htan : ∀ y ∈ ch.U, g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (U (ch.φ y)) = 0) (h : ℝ) :
    ∫ y in ch.U, (hdensP ch b U W y - h * (orientC ch N b y * vmix ch b U W y)) ∂b.addHaar =
      -∫ y in ch.U, (pdot ch b (derAlong W U) y -
        h * (orientC ch N b y * vdot ch b (derAlong W U) y)) ∂b.addHaar := by
  classical
  set μ := b.addHaar
  have hV : 0 < Module.finrank ℂ V := by omega
  have hUm : MeasurableSet ch.U := ch.isOpen.measurableSet
  set ε := orientC ch N b
  set Y := derAlong W U
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hY1 : ContDiff ℝ 1 Y := contDiff_derAlong hW hU
  have hφ2 : ∀ y ∈ ch.U, ContDiffAt ℝ 2 ch.φ y := fun y hy =>
    ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  -- the tangential coordinates
  set ξ := tanCoord b ch N (U ∘ ch.φ)
  have hUφ : ContDiffOn ℝ 1 (U ∘ ch.φ) ch.U := hU.comp_contDiffOn (ch.contDiff.of_le (by norm_num))
  have hξ : ContDiffOn ℝ 1 ξ ch.U := contDiffOn_tanCoord b hN hUφ
  have hξA : ∀ y ∈ ch.U, ContDiffAt ℝ 1 ξ y := fun y hy => hξ.contDiffAt (ch.isOpen.mem_nhds hy)
  have hξu : ∀ y ∈ ch.U, fderiv ℝ ch.φ y (ξ y) = U (ch.φ y) := fun y hy =>
    fderiv_tanCoord b hN hy (htan y hy)
  have hξ0 : ∀ y ∈ ch.U, y ∉ K → ξ y = 0 := fun y hy hyK =>
    tanCoord_zero b (show (U ∘ ch.φ) y = 0 from hU0 y hy hyK)
  set w : E → V × ℝ := W ∘ ch.φ
  have hwA : ∀ y ∈ ch.U, ContDiffAt ℝ 2 w y := fun y hy => hW.contDiffAt.comp y (hφ2 y hy)
  set u : E → V × ℝ := fun x => fderiv ℝ ch.φ x (ξ x)
  set Yc : E → V × ℝ := fun x => fderiv ℝ w x (ξ x)
  -- the ambient fields agree with the chart-level ones near every point
  have hUev : ∀ y ∈ ch.U, (U ∘ ch.φ) =ᶠ[𝓝 y] (Wof ch u ∘ ch.φ) := by
    intro y hy
    filter_upwards [ch.isOpen.mem_nhds hy] with z hz
    simp only [Function.comp_apply, Wof_apply hinj _ hz, u, hξu z hz]
  have hYev : ∀ y ∈ ch.U, (Y ∘ ch.φ) =ᶠ[𝓝 y] (Wof ch Yc ∘ ch.φ) := by
    intro y hy
    filter_upwards [ch.isOpen.mem_nhds hy] with z hz
    simp only [Function.comp_apply, Wof_apply hinj _ hz, Yc, Y, derAlong, w]
    have hφd : DifferentiableAt ℝ ch.φ z := ((hφ2 z hz).differentiableAt (by norm_num))
    rw [fderiv_comp z ((hW.differentiable (by norm_num)) _) hφd, ContinuousLinearMap.comp_apply,
      hξu z hz]
  have hWev : ∀ y ∈ ch.U, (W ∘ ch.φ) =ᶠ[𝓝 y] (Wof ch w ∘ ch.φ) := fun y hy =>
    comp_eventually_Wof hinj W hy
  -- `pdot W`, `vdot W` near a point are those of the chart-level field
  have hpev : ∀ y ∈ ch.U, pdot ch b W =ᶠ[𝓝 y] pdot ch b (Wof ch w) := by
    intro y hy
    filter_upwards [ch.isOpen.mem_nhds hy] with z hz
    exact pdot_congr b (hWev z hz)
  have hvev : ∀ y ∈ ch.U, vdot ch b W =ᶠ[𝓝 y] vdot ch b (Wof ch w) := by
    intro y hy
    filter_upwards [ch.isOpen.mem_nhds hy] with z hz
    exact vdot_congr b (hWev z hz)
  have hpA : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0 → ContDiffAt ℝ 1 (pdot ch b W) y := fun y hy hr =>
    (contDiffAt_pdot_Wof b hinj hy (hwA y hy) (gdens0_ne_zero b hN hy hr)).congr_of_eventuallyEq
      (hpev y hy)
  have hvA : ∀ y ∈ ch.U, ContDiffAt ℝ 1 (vdot ch b W) y := fun y hy =>
    (contDiffAt_vdot_Wof b hinj hy (hwA y hy)).congr_of_eventuallyEq (hvev y hy)
  -- the pointwise identities
  have hT1 : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0 →
      hdensP ch b U W y + pdot ch b Y y = divB b (fun x => pdot ch b W x • ξ x) y := by
    intro y hy hr
    have h1 := hdensP_tangent b hinj hy (gdens0_ne_zero b hN hy hr) (hwA y hy) (hξA y hy)
    have e1 : hdensP ch b U W y = hdensP ch b (Wof ch u) (Wof ch w) y :=
      (densities_congr b (hUev y hy) (hWev y hy)).1
    have e2 : pdot ch b Y y = pdot ch b (Wof ch Yc) y := pdot_congr b (hYev y hy)
    have e3 : divB b (fun x => pdot ch b W x • ξ x) y =
        divB b (fun x => pdot ch b (Wof ch w) x • ξ x) y := by
      refine divB_congr b ?_
      filter_upwards [hpev y hy] with z hz
      rw [hz]
    rw [e1, e2, e3]
    exact h1
  have hT2 : ∀ y ∈ ch.U,
      vmix ch b U W y + vdot ch b Y y = divB b (fun x => vdot ch b W x • ξ x) y := by
    intro y hy
    have h1 := vmix_tangent b hinj hy (hwA y hy) (hξA y hy)
    have e1 : vmix ch b U W y = vmix ch b (Wof ch u) (Wof ch w) y :=
      (densities_congr b (hUev y hy) (hWev y hy)).2
    have e2 : vdot ch b Y y = vdot ch b (Wof ch Yc) y := vdot_congr b (hYev y hy)
    have e3 : divB b (fun x => vdot ch b W x • ξ x) y =
        divB b (fun x => vdot ch b (Wof ch w) x • ξ x) y := by
      refine divB_congr b ?_
      filter_upwards [hvev y hy] with z hz
      rw [hz]
    rw [e1, e2, e3]
    exact h1
  -- vanishing off `K`
  have hUnear : ∀ y ∈ ch.U, y ∉ K → (U ∘ ch.φ) =ᶠ[𝓝 y] ((0 : V × ℝ → V × ℝ) ∘ ch.φ) := by
    intro y hy hyK
    filter_upwards [(ch.isOpen.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
    simp [hU0 z hz.1 hz.2]
  have hYnear : ∀ y ∈ ch.U, y ∉ K → (Y ∘ ch.φ) =ᶠ[𝓝 y] ((0 : V × ℝ → V × ℝ) ∘ ch.φ) := by
    intro y hy hyK
    filter_upwards [(ch.isOpen.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
    simp [Y, derAlong, hU0 z hz.1 hz.2]
  have hd0 : ∀ y ∈ ch.U, y ∉ K → hdensP ch b U W y = 0 ∧ vmix ch b U W y = 0 := fun y hy hyK =>
    ⟨(densities_eq_zero_of_eventually b (hUnear y hy hyK) W).1,
      (densities_eq_zero_of_eventually b (hUnear y hy hyK) W).2.1⟩
  have hY0 : ∀ y ∈ ch.U, y ∉ K → pdot ch b Y y = 0 ∧ vdot ch b Y y = 0 := fun y hy hyK =>
    ⟨(densities_eq_zero_of_eventually b (hYnear y hy hyK) W).2.2.1,
      (densities_eq_zero_of_eventually b (hYnear y hy hyK) W).2.2.2⟩
  -- integrability
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have iP : IntegrableOn (hdensP ch b U W) ch.U μ :=
    integrableOn_of_zero_off ch.isOpen (integrableOn_hdensP_compact b hn hN hU hW1 hK hKU)
      fun y hy hyK => (hd0 y hy hyK).1
  have iPY : IntegrableOn (pdot ch b Y) ch.U μ :=
    integrableOn_of_zero_off ch.isOpen (integrableOn_pdot_compact b hY1 hK hKU)
      fun y hy hyK => (hY0 y hy hyK).1
  have hεc : ContinuousOn ε ch.U := continuousOn_orientC hN b
  have iV : IntegrableOn (fun y => ε y * vmix ch b U W y) ch.U μ := by
    refine integrableOn_of_zero_off ch.isOpen ?_ fun y hy hyK => by rw [(hd0 y hy hyK).2, mul_zero]
    exact ((hεc.mul (continuousOn_vmix (ch := ch) b hU hW1)).mono hKU).integrableOn_compact hK
  have iVY : IntegrableOn (fun y => ε y * vdot ch b Y y) ch.U μ := by
    refine integrableOn_of_zero_off ch.isOpen ?_ fun y hy hyK => by rw [(hY0 y hy hyK).2, mul_zero]
    exact ((hεc.mul (continuousOn_vdot (ch := ch) b hY1)).mono hKU).integrableOn_compact hK
  -- the volume part: `∫ ε (v_{UW} + δv[Y]) = 0`
  have hvol : ∫ y in ch.U, (ε y * vmix ch b U W y + ε y * vdot ch b Y y) ∂μ = 0 := by
    set Fv : E → E := fun x => (ε x * vdot ch b W x) • ξ x
    have hFv : ContDiffOn ℝ 1 Fv ch.U := by
      intro y hy
      have hev : Fv =ᶠ[𝓝 y] fun x => (ε y * vdot ch b W x) • ξ x := by
        filter_upwards [orientC_eventually_eq b hN hy] with x hx
        simp only [Fv, ε] at hx ⊢
        rw [hx]
      have hc : ContDiffAt ℝ 1 (fun x => (ε y * vdot ch b W x) • ξ x) y :=
        (contDiffAt_const.mul (hvA y hy)).smul (hξA y hy)
      exact (hc.congr_of_eventuallyEq hev).contDiffWithinAt
    have hFv0 : ∀ y ∈ ch.U, y ∉ K → Fv y = 0 := fun y hy hyK => by simp [Fv, hξ0 y hy hyK]
    have hpt : ∀ y ∈ ch.U, ε y * vmix ch b U W y + ε y * vdot ch b Y y = divB b Fv y := by
      intro y hy
      have hev : Fv =ᶠ[𝓝 y] fun x => ε y • (vdot ch b W x • ξ x) := by
        filter_upwards [orientC_eventually_eq b hN hy] with x hx
        simp only [Fv, ε] at hx ⊢
        rw [hx, smul_smul]
      rw [divB_congr b hev, divB_const_smul b (A := fun x => vdot ch b W x • ξ x)
        (((hvA y hy).differentiableAt one_ne_zero).smul
        ((hξA y hy).differentiableAt one_ne_zero)), ← hT2 y hy]
      ring
    rw [setIntegral_congr_fun hUm hpt]
    exact integral_divB_eq_zero b μ ch.isOpen hK hKU hFv hFv0
  -- the perimeter part: `∫ (b(U,W) + δp[Y]) = 0`, by the cut-off argument
  have hper : ∫ y in ch.U, (hdensP ch b U W y + pdot ch b Y y) ∂μ = 0 := by
    set f : E → ℝ := fun y => hdensP ch b U W y + pdot ch b Y y
    have hfi : IntegrableOn f ch.U μ := iP.add iPY
    -- continuity of the cut-off integrands
    have hcutc : ∀ τ > 0, ContinuousOn (fun y => cutoff N τ (ch.φ y) * f y) ch.U := by
      intro τ hτ
      refine continuousOn_of_char_zero hN (fun y hy hr => ?_) fun y hy hc => ?_
      · have hr' : {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} ∈ 𝓝 y :=
          (isOpen_reg hN).mem_nhds ⟨hy, hr⟩
        set R := ch.restrict {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} (isOpen_reg hN) fun y hy => hy.1
        have hRc : ContinuousOn (hdensP ch b U W) R.U :=
          continuousOn_hdensP' (ch := R) b (hU.comp_contDiffOn (R.contDiff.of_le (by norm_num)))
            (hW1.comp_contDiffOn (R.contDiff.of_le (by norm_num))) fun z hz =>
              gdens0_ne_zero (ch := R) b ⟨hN.unit, fun z hz v => hN.normal z hz.1 v,
                hN.contDiff.mono fun z hz => hz.1⟩ hz hz.2
        have h1 : ContinuousAt (hdensP ch b U W) y := hRc.continuousAt hr'
        have h2 : ContinuousAt (pdot ch b Y) y := continuousAt_pdot b hY1 hN hy hr
        exact (((contDiffAt_cutoff hN hτ hy).continuousAt).mul (h1.add h2))
      · filter_upwards [eventually_cutoff_zero hN hτ hy (by rw [hc, norm_zero]; exact hτ)] with z hz
        simp [hz]
    -- the flux `ψ_τ δp[W] ξ`
    set A : ℝ → E → E := fun τ x => cutoff N τ (ch.φ x) • (pdot ch b W x • ξ x)
    have hA : ∀ τ > 0, ContDiffOn ℝ 1 (A τ) ch.U := by
      intro τ hτ y hy
      refine ContDiffAt.contDiffWithinAt ?_
      by_cases hr : (N (ch.φ y)).1 = 0
      · refine contDiffAt_const (c := (0 : E)).congr_of_eventuallyEq ?_
        filter_upwards [eventually_cutoff_zero hN hτ hy (by rw [hr, norm_zero]; exact hτ)] with z hz
        simp [A, hz]
      · exact (contDiffAt_cutoff hN hτ hy).smul ((hpA y hy hr).smul (hξA y hy))
    have hA0 : ∀ τ, ∀ y ∈ ch.U, y ∉ K → A τ y = 0 := fun τ y hy hyK => by
      simp [A, hξ0 y hy hyK]
    have hcut : ∀ τ > 0, ∀ y ∈ ch.U, cutoff N τ (ch.φ y) * f y =
        divB b (A τ) y - pdot ch b W y * fderiv ℝ (fun z => cutoff N τ (ch.φ z)) y (ξ y) := by
      intro τ hτ y hy
      by_cases hr : (N (ch.φ y)).1 = 0
      · have hlt : ‖(N (ch.φ y)).1‖ < τ := by rw [hr, norm_zero]; exact hτ
        have h0 : cutoff N τ (ch.φ y) = 0 := cutoff_eq_zero hτ hlt.le
        have hev : A τ =ᶠ[𝓝 y] fun _ => (0 : E) := by
          filter_upwards [eventually_cutoff_zero hN hτ hy hlt] with z hz
          simp [A, hz]
        have hdiv : divB b (A τ) y = 0 := by simp [divB, hev.fderiv_eq]
        rw [h0, hdiv, fderiv_cutoff_eq_zero hN hτ hy (Or.inl hlt)]
        simp
      · have hB : DifferentiableAt ℝ (fun x => pdot ch b W x • ξ x) y :=
          ((hpA y hy hr).differentiableAt one_ne_zero).smul ((hξA y hy).differentiableAt one_ne_zero)
        have h2 := divB_smul b ((contDiffAt_cutoff hN hτ hy).differentiableAt one_ne_zero) hB
        have : A τ = fun x => cutoff N τ (ch.φ x) • (pdot ch b W x • ξ x) := rfl
        rw [this, h2, ← hT1 y hy hr, map_smul, smul_eq_mul]
        simp only [f]
        ring
    -- the error term
    obtain ⟨Bp, hBp0, hBp⟩ := exists_nonneg_bound hK ((continuousOn_gdot (ch := ch) b hW1).mono hKU)
    obtain ⟨Bξ, hBξ0, hBξ⟩ := exists_nonneg_bound hK (hξ.continuousOn.mono hKU)
    set wK : E → ℝ := fun z => if z ∈ K then pdot ch b W z else 0
    obtain ⟨C, τ₀, hτ₀, hC⟩ := cut_error_bound' b hn hN (A := ξ) hK hKU (w := wK) hBp0
      (fun z hz => by
        simp only [wK, ite_eq_left hz]
        exact (abs_pdot_le b W z).trans (hBp z hz))
      (fun z _ hz => by simp [wK, hz]) hBξ0 hBξ
    have herr : ∀ τ, ∫ y in ch.U, pdot ch b W y *
        fderiv ℝ (fun z => cutoff N τ (ch.φ z)) y (ξ y) ∂μ =
        ∫ y in ch.U, wK y * fderiv ℝ (fun z => cutoff N τ (ch.φ z)) y (ξ y) ∂μ := by
      intro τ
      refine setIntegral_congr_fun hUm fun y hy => ?_
      by_cases hyK : y ∈ K
      · simp [wK, hyK]
      · simp [wK, hyK, hξ0 y hy hyK]
    -- integrated identity
    have hkey : ∀ τ > 0, ∫ y in ch.U, cutoff N τ (ch.φ y) * f y ∂μ =
        -∫ y in ch.U, wK y * fderiv ℝ (fun z => cutoff N τ (ch.φ z)) y (ξ y) ∂μ := by
      intro τ hτ
      have hdA : ContinuousOn (divB b (A τ)) ch.U := by
        have hD := (hA τ hτ).continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
        exact continuousOn_finsetSum _ fun k _ =>
          (LinearMap.continuous_of_finiteDimensional (b.coord k)).comp_continuousOn (hD.clm_apply continuousOn_const)
      have iA : IntegrableOn (divB b (A τ)) ch.U μ := by
        refine integrableOn_of_zero_off ch.isOpen ((hdA.mono hKU).integrableOn_compact hK)
          fun y hy hyK => ?_
        have hev : A τ =ᶠ[𝓝 y] fun _ => (0 : E) := by
          filter_upwards [(ch.isOpen.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
          exact hA0 τ z hz.1 hz.2
        simp [divB, hev.fderiv_eq]
      have iC : IntegrableOn (fun y => cutoff N τ (ch.φ y) * f y) ch.U μ := by
        refine integrableOn_of_zero_off ch.isOpen (((hcutc τ hτ).mono hKU).integrableOn_compact hK)
          fun y hy hyK => ?_
        simp [f, (hd0 y hy hyK).1, (hY0 y hy hyK).1]
      have e := setIntegral_congr_fun (μ := μ) hUm (hcut τ hτ)
      rw [integral_sub iA (by
        refine (iA.sub iC).congr_fun (fun y hy => ?_) hUm
        simp only [Pi.sub_apply]
        rw [hcut τ hτ y hy]; ring)] at e
      rw [e, integral_divB_eq_zero b μ ch.isOpen hK hKU (hA τ hτ) (hA0 τ), zero_sub, herr]
    have hpow : Tendsto (fun τ : ℝ => C * τ ^ (Module.finrank ℂ V - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun τ : ℝ => C * τ ^ (Module.finrank ℂ V - 1)) :=
        continuous_const.mul (continuous_pow _)
      have h1 := (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have h0 : Module.finrank ℂ V - 1 ≠ 0 := by omega
      simpa [zero_pow h0] using h1
    have hlim0 : Tendsto (fun τ => ∫ y in ch.U, cutoff N τ (ch.φ y) * f y ∂μ) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hpow
      filter_upwards [Ioo_mem_nhdsGT hτ₀] with τ hτ
      rw [hkey τ hτ.1, norm_neg, Real.norm_eq_abs]
      exact hC τ hτ.1 hτ.2
    have hlim := tendsto_cut_integral hV hE hN μ hfi fun τ hτ =>
      (hcutc τ hτ).aestronglyMeasurable hUm
    exact tendsto_nhds_unique hlim hlim0
  -- conclusion
  have e1 : ∫ y in ch.U, (hdensP ch b U W y - h * (ε y * vmix ch b U W y)) ∂μ =
      ∫ y in ch.U, hdensP ch b U W y ∂μ - h * ∫ y in ch.U, ε y * vmix ch b U W y ∂μ := by
    rw [integral_sub iP (iV.const_mul h), integral_const_mul]
  have e2 : ∫ y in ch.U, (pdot ch b Y y - h * (ε y * vdot ch b Y y)) ∂μ =
      ∫ y in ch.U, pdot ch b Y y ∂μ - h * ∫ y in ch.U, ε y * vdot ch b Y y ∂μ := by
    rw [integral_sub iPY (iVY.const_mul h), integral_const_mul]
  rw [integral_add iP iPY] at hper
  rw [integral_add iV iVY] at hvol
  rw [e1, e2]
  have : ∫ y in ch.U, ε y * vmix ch b U W y ∂μ = -∫ y in ch.U, ε y * vdot ch b Y y ∂μ := by
    linarith
  rw [this]
  linarith

end TangentCut

end PansuC2
