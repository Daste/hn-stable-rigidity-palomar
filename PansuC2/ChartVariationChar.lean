/-
(V1) for the chart perimeter functional across the characteristic set (CKL-JS §2,
CKL-JS Proposition 2.6, first derivative of the perimeter part): for every `C¹` field `W`,
`s ↦ P_c(Id + sW)` is differentiable at `0`, and the derivative is obtained by differentiating
`|G_{(Id+sW)∘φ_ℓ}|` under the integral sign, the derivative density `⟨Ĝ, ∂_s G⟩` being defined off
the null set `{G = 0}` (set to `0` there).

Proof: dominated convergence in the Lipschitz form (`hasDerivAt_integral_of_dominated_loc_of_lip`).
`s ↦ |G_s(y)|` is Lipschitz with constant `sup |∂_s G|` on `[−1,1] × spt υ_ℓ` (mean value theorem; no
regularization `(|G|² + ε²)^{1/2}` is needed for the first derivative), and it is differentiable at `0`
for every `y` off the characteristic set, which is null in every chart (`addHaar_cofG_zero_eq_zero`,
`CharNull.lean`). The quantitative sublevel bounds (CKL-JS Corollary 2.2, CKL-JS Lemma 2.5) are only
needed for second derivatives.
-/
module

public import PansuC2.ChartVariation
public import PansuC2.CharNull

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-- `|∂_s|G_s|| ≤ |∂_s G_s|` (Cauchy–Schwarz). -/
lemma abs_pdensDeriv_le (ch : C2Chart E S) (W : V × ℝ → V × ℝ)
    (b : Module.Basis (Fin 𝔪) ℝ E) (s : ℝ) (y : E) :
    |pdensDeriv ch W b s y| ≤ ‖gdensDeriv ch W b s y‖ := by
  rw [pdensDeriv, abs_div, abs_norm]
  rcases eq_or_ne (gdens ch W b s y) 0 with h | h
  · simp [h]
  · rw [div_le_iff₀ (norm_pos_iff.mpr h), rip_eq_real_inner, mul_comm]
    exact abs_real_inner_le_norm _ _

/-- One chart of `hasDerivAt_Pc_affFam`: no assumption on the support of `W`. -/
theorem hasDerivAt_chart_Pc_char (hV : 0 < Module.finrank ℂ V)
    (b : Module.Basis (Fin 𝔪) ℝ E) {ch : C2Chart E S} {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {χ : V × ℝ → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ p, 0 ≤ χ p) {K : Set E} (hKc : IsCompact K) (hKU : K ⊆ ch.U)
    (hK0 : ∀ y ∈ ch.U, y ∉ K → χ (ch.φ y) = 0) :
    HasDerivAt (fun s => ∫ y in ch.U, χ (ch.φ y) * ‖gdens ch W b s y‖ ∂b.addHaar)
      (∫ y in ch.U, χ (ch.φ y) * pdensDeriv ch W b 0 y ∂b.addHaar) 0 := by
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  set μ := b.addHaar
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hU : MeasurableSet ch.U := ch.isOpen.measurableSet
  -- reduce the integrals over `U` to integrals over `K`
  have hred : ∀ F : E → ℝ, (∀ y ∈ ch.U, y ∉ K → F y = 0) →
      ∫ y in ch.U, F y ∂μ = ∫ y in K, F y ∂μ := fun F hF =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hKU fun y hy => hF y hy.1 hy.2
  rw [hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]]
  have hfun : (fun s => ∫ y in ch.U, χ (ch.φ y) * ‖gdens ch W b s y‖ ∂μ) =
      fun s => ∫ y in K, χ (ch.φ y) * ‖gdens ch W b s y‖ ∂μ := by
    funext s; exact hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]
  rw [hfun]
  obtain ⟨hgc, hgc'⟩ := continuousOn_gdens_gdensDeriv (ch := ch) b hW
  have hw : ContinuousOn (fun y => χ (ch.φ y)) K :=
    (hχ.comp_continuousOn ch.contDiff.continuousOn).mono hKU
  have hslice : ∀ s, ContinuousOn (fun y => gdens ch W b s y) K := fun s => by
    have h1 : ContinuousOn (fun y : E => ((s, y) : ℝ × E)) ch.U :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h2 := hgc.comp h1 (fun y hy => (⟨mem_univ _, hy⟩ : (s, y) ∈ univ ×ˢ ch.U))
    have h3 : ContinuousOn (fun y => gdens ch W b s y) ch.U := h2
    exact h3.mono hKU
  have hslice' : ∀ s, ContinuousOn (fun y => gdensDeriv ch W b s y) K := fun s => by
    have h1 : ContinuousOn (fun y : E => ((s, y) : ℝ × E)) ch.U :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h2 := hgc'.comp h1 (fun y hy => (⟨mem_univ _, hy⟩ : (s, y) ∈ univ ×ˢ ch.U))
    have h3 : ContinuousOn (fun y => gdensDeriv ch W b s y) ch.U := h2
    exact h3.mono hKU
  -- the uniform bound of the `s`-derivative on `[−1, 1] × K`
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ K) := (isCompact_closedBall 0 1).prod hKc
  have hcont : ContinuousOn (fun q : ℝ × E => χ (ch.φ q.2) * ‖gdensDeriv ch W b q.1 q.2‖)
      (Metric.closedBall (0 : ℝ) 1 ×ˢ K) :=
    (hw.comp continuousOn_snd fun q hq => hq.2).mul
      ((hgc'.mono (prod_mono (subset_univ _) hKU)).norm)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
  haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
  -- the null characteristic set
  have hnull := addHaar_cofG_zero_eq_zero hV hE hN b μ
  have hae : ∀ᵐ y ∂(μ.restrict K), y ∈ K ∧ gdens ch W b 0 y ≠ 0 := by
    have h1 : ∀ᵐ y ∂μ, y ∉ {y | y ∈ ch.U ∧ cofG b ch.φ y = 0} :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [ae_restrict_mem hKm, ae_restrict_of_ae h1] with y hyK hy
    refine ⟨hyK, fun h0 => hy ⟨hKU hyK, ?_⟩⟩
    rw [← cofG_affFam b hWd (hKU hyK) 0, affFam_zero, Function.id_comp] at h0
    exact h0
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ.restrict K)
    (bound := fun _ => C) (F' := fun y => χ (ch.φ y) * pdensDeriv ch W b 0 y) hball ?_ ?_ ?_ ?_
    (integrable_const C) ?_).2
  · exact Eventually.of_forall fun s => (hw.mul (hslice s).norm).aestronglyMeasurable hKm
  · exact (hw.mul (hslice 0).norm).integrableOn_compact hKc
  · have hnum : ContinuousOn (fun y => rip (gdens ch W b 0 y) (gdensDeriv ch W b 0 y)) K :=
      ContinuousOn.rip_left (hslice 0) (hslice' 0)
    refine (hw.aestronglyMeasurable hKm).mul ?_
    exact ((hnum.aestronglyMeasurable hKm).aemeasurable.div
      ((hslice 0).norm.aestronglyMeasurable hKm).aemeasurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hKm] with y hyK
    -- `s ↦ χ(φ y) G_s(y)` is `C`-Lipschitz on the ball, hence so is its norm
    have hL : LipschitzOnWith (Real.nnabs C) (fun s => χ (ch.φ y) • gdens ch W b s y)
        (Metric.ball (0 : ℝ) 1) := by
      refine (convex_ball (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := fun s => χ (ch.φ y) • gdensDeriv ch W b s y)
        (fun s _ => ((hasDerivAt_gdens b s y).const_smul (χ (ch.φ y))).hasDerivWithinAt) ?_
      intro s hs
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs]
      have := hC (s, y) ⟨Metric.ball_subset_closedBall hs, hyK⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ0 _)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ0 _) (norm_nonneg _))] at this
      exact this.trans (le_abs_self C)
    have h1 : LipschitzOnWith (1 * Real.nnabs C)
        (norm ∘ fun s => χ (ch.φ y) • gdens ch W b s y) (Metric.ball (0 : ℝ) 1) :=
      LipschitzWith.comp_lipschitzOnWith lipschitzWith_one_norm hL
    rw [one_mul] at h1
    have e : (fun s => χ (ch.φ y) * ‖gdens ch W b s y‖) =
        (norm ∘ fun s => χ (ch.φ y) • gdens ch W b s y) := by
      funext s
      simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ0 _)]
    rw [e]; exact h1
  · filter_upwards [hae] with y hy
    exact (hasDerivAt_norm_gdens b hy.2).const_mul _

namespace HPerimeterData

variable {ι : Type*} {c : ι → C2Chart E S} (σ : HPerimeterData S c)

/-- **(V1) for the perimeter, first derivative, across the characteristic set**
(CKL-JS Proposition 2.6, perimeter part, first derivative at `s = 0` along `Id + sW`): for every
`C¹` field `W` (no support condition), `s ↦ P_c(Id + sW)` is differentiable at `0`, with derivative
`Σ_ℓ ∫ υ_ℓ ⟨Ĝ, ∂_s G⟩ dx` (the density defined off the null set `{G = 0}`, set to `0` there).
`n ≥ 1`. -/
theorem hasDerivAt_Pc_affFam (hV : 0 < Module.finrank ℂ V)
    (b : Module.Basis (Fin 𝔪) ℝ E) {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    HasDerivAt (fun s => σ.Pc b (affFam W s))
      (∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * pdensDeriv (c i) W b 0 y ∂b.addHaar) 0 := by
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hfun : (fun s => σ.Pc b (affFam W s)) = fun s => ∑ i ∈ σ.s, ∫ y in (c i).U,
      σ.χ i ((c i).φ y) * ‖gdens (c i) W b s y‖ ∂b.addHaar := by
    funext s
    refine Finset.sum_congr rfl fun i _ => ?_
    refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
    rw [cofG_affFam b hWd hy]
  rw [hfun]
  refine HasDerivAt.fun_sum fun i hi => ?_
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  exact hasDerivAt_chart_Pc_char hV b (hN.chart i) hW (σ.continuous i) (σ.nonneg i) hKc hKU hK0

/-- `δP₀[W]` is the integral of the derivative density (so `deltaP` is a genuine derivative). -/
theorem deltaP_eq (hV : 0 < Module.finrank ℂ V) (b : Module.Basis (Fin 𝔪) ℝ E)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    σ.deltaP b W =
      ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * pdensDeriv (c i) W b 0 y ∂b.addHaar :=
  (σ.hasDerivAt_Pc_affFam hV b hN hW).deriv

/-- `λ(s) = (V_c(Id)/V_c(Id + sU))^{1/(2n+2)}` has derivative `−δV[U]/((2n+2) V_c(Id))` at `0`. -/
theorem hasDerivAt_volCorr {N : V × ℝ → V × ℝ} (b : Module.Basis (Fin 𝔪) ℝ E)
    {U : V × ℝ → V × ℝ} {d : ℝ} (h0 : 0 < σ.Vc b N id)
    (hd : HasDerivAt (fun s => σ.Vc b N (affFam U s)) d 0) :
    HasDerivAt (σ.volCorr b N U) (-(d / (((𝔪 : ℝ) + 2) * σ.Vc b N id))) 0 := by
  set V0 := σ.Vc b N id
  set k : ℝ := 1 / ((𝔪 : ℝ) + 2)
  have hV0 : σ.Vc b N (affFam U 0) = V0 := by rw [affFam_zero]
  have hq : HasDerivAt (fun s => V0 / σ.Vc b N (affFam U s)) (-(V0 * d) / V0 ^ 2) 0 := by
    have := (hd.inv (by rw [hV0]; exact h0.ne')).const_mul V0
    have e : (fun s => V0 / σ.Vc b N (affFam U s)) =
        fun y => V0 * (fun s => σ.Vc b N (affFam U s))⁻¹ y := by
      funext s; simp [div_eq_mul_inv]
    rw [e]
    exact this.congr_deriv (by rw [hV0]; field_simp)
  have hq0 : V0 / σ.Vc b N (affFam U 0) = 1 := by rw [hV0, div_self h0.ne']
  show HasDerivAt (fun s => (V0 / σ.Vc b N (affFam U s)) ^ k) _ 0
  have := hq.rpow_const (p := k) (Or.inl (by rw [hq0]; norm_num))
  convert this using 1
  rw [hq0, Real.one_rpow]; simp only [k]; field_simp

lemma volCorr_zero {N : V × ℝ → V × ℝ} (b : Module.Basis (Fin 𝔪) ℝ E) {U : V × ℝ → V × ℝ}
    (h0 : 0 < σ.Vc b N id) : σ.volCorr b N U 0 = 1 := by
  simp [volCorr, div_self h0.ne']

/-- **First variation along the volume-preserving family** `Ψ_s = δ_{λ(s)} ∘ (Id + sU)` (proof of
CKL-RIG Lemma 3.1): `s ↦ P_c(Ψ_s)` is differentiable at `0` with derivative
`δP₀[U] − (2n+1)/(2n+2) · δV[U]/|Ω| · P₀(Σ)` (`|Ω| = V_c(Id)`, `P₀(Σ) = P_c(Id)`). -/
theorem hasDerivAt_Pc_vpFamily (hV : 0 < Module.finrank ℂ V) (b : Module.Basis (Fin 𝔪) ℝ E)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U)
    (h0 : 0 < σ.Vc b N id) :
    HasDerivAt (fun s => σ.Pc b (σ.vpFamily b N U s))
      (σ.deltaP b U - ((𝔪 : ℝ) + 1) / ((𝔪 : ℝ) + 2) * (σ.deltaV b N U / σ.Vc b N id) *
        σ.Pc b id) 0 := by
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hVd := σ.hasDerivAt_Vc_affFam b hN hU 0
  have hPd := σ.hasDerivAt_Pc_affFam hV b hN hU
  have hlam := σ.hasDerivAt_volCorr b h0 hVd
  -- near `0`, `V_c(Id + sU) > 0`, so `P_c(Ψ_s) = λ(s)^{2n+1} P_c(Id + sU)`
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < σ.Vc b N (affFam U s) := by
    have := hVd.continuousAt.eventually (lt_mem_nhds (show 0 < σ.Vc b N (affFam U 0) by
      rw [affFam_zero]; exact h0))
    exact this
  have hev : (fun s => σ.Pc b (σ.vpFamily b N U s)) =ᶠ[𝓝 0]
      fun s => σ.volCorr b N U s ^ (𝔪 + 1) * σ.Pc b (affFam U s) := by
    filter_upwards [hpos] with s hs
    exact σ.Pc_vpFamily b N hUd h0 hs
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun s => σ.volCorr b N U s ^ (𝔪 + 1)) _ 0 := hlam.pow (𝔪 + 1)
  have h := h1.mul hPd
  rw [σ.volCorr_zero b h0, affFam_zero, one_pow] at h
  rw [σ.deltaP_eq hV b hN hU, σ.deltaV_eq b hN hU]
  refine HasDerivAt.congr_deriv h ?_
  push_cast
  field_simp
  ring

/-- **Stationarity from `VPStable`** (CKL-RIG Lemma 3.1, first step of the proof: "stationarity gives
`δP₀[U] = 0` whenever `δV[U] = 0`"): if `Σ` is volume-preserving stable in the sense of `VPStable`
and `|Ω| = V_c(Id) > 0`, then `δP₀[U] = 0` for every smooth compactly supported `U` with `δV[U] = 0`.
(Here `deltaP` is a genuine derivative: `hasDerivAt_Pc_affFam`.) -/
theorem VPStable.deltaP_eq_zero (hV : 0 < Module.finrank ℂ V) {b : Module.Basis (Fin 𝔪) ℝ E}
    {N : V × ℝ → V × ℝ} (hst : σ.VPStable b N) (hN : IsUnitNormal S c N) (h0 : 0 < σ.Vc b N id)
    {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hδ : σ.deltaV b N U = 0) : σ.deltaP b U = 0 := by
  have h := (σ.hasDerivAt_Pc_vpFamily hV b hN (hU.of_le (by norm_num)) h0).deriv
  rw [(hst U hU hc hδ).1, hδ, zero_div, mul_zero, zero_mul, sub_zero] at h
  exact h.symm

end HPerimeterData

end PansuC2
