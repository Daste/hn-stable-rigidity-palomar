/-
**tangential invariance of Hess_h**: for a `C¹` field `U` tangent to `Σ` (`g₁(N, U) = 0` on `Σ`)
and a `C²` field `W`, on every compact atlas hypersurface with `C¹` unit normal and `n ≥ 2`,

  `Hess_h(U, W) = −δ𝓕_h[(DW)(U)]` (`hessF_tangent_eq`),

and, if `H₀ ≡ h` on `Σ_reg`, `Hess_h(U, W) = 0` for every `C¹` field `W` (`hessF_tangent`).
Consequently `Hess_h(W₁, W₂)` depends only on the normal components `g₁(N, W_i)` on `Σ`
(`hessF_congr_normal`).

Proof: a smooth partition of unity (which preserves tangency) reduces to `U` supported in one chart;
there `integral_hd_tangent_cut` (cut-off argument across `Σ_char`) gives the identity in chart form, and
the single-chart formulas for `Hess_h`, `δP₀`, `δV` (`hessF_eq_chart_char`, `deltaP_eq_chart`,
`deltaV_eq_chart`) identify both sides. At a stationary boundary `δ𝓕_h = 0` (CKL-JS Proposition 2.7,
`firstVariation`). For `C¹` fields `W`, approximation in `C¹` near `Σ` (`exists_smooth_near`) and the
bound `|Hess_h(U, W)| ≤ C sup jet(U) sup jet(W)` (`exists_hessF_bound`).

No regularity beyond `C²` of the charts (and `C¹` of the normal) is used: tangential invariance of Hess_h is proved for
every `C²` atlas hypersurface, as in the source.
-/
module

public import PansuC2.ChartLocality
public import PansuC2.LocalPairing
public import PansuC2.PairingChart
public import PansuC2.PairingGlobal
public import PansuC2.TangentialChart

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

namespace HPerimeterData

variable {ι : Type*} {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- **P2 for `Hess_h` across `Σ_char`** (`n ≥ 2`): if `U` vanishes on `S` off `φ_k(K)` (`K ⊆ U_k`
compact, characteristic points allowed), `Hess_h(U, W) = ∫_{U_k} (b(U,W) − h ε v_{UW})`. -/
theorem hessF_eq_chart_char (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    {k : ι} (hk : k ∈ σ.s) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (c k).U)
    {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U)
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
  have hcV : ContinuousOn (fun y => orientC (c k) N b y * vmix (c k) b U W y) (c k).U :=
    (continuousOn_orientC (hN.chart k) b).mul
      (continuousOn_vmix' (ch := c k) b (hU.comp_contDiffOn ((c k).contDiff.of_le (by norm_num)))
        (hW.comp_contDiffOn ((c k).contDiff.of_le (by norm_num))))
  have hP0 : ∀ y ∈ (c k).U, y ∉ K → hdensP (c k) b U W y = 0 := fun y hy hyK =>
    (hzero k y hy (σ.not_mem_image_of_not_mem hk hKU hy hyK)).1
  have hV0 : ∀ y ∈ (c k).U, y ∉ K → orientC (c k) N b y * vmix (c k) b U W y = 0 := fun y hy hyK => by
    rw [(hzero k y hy (σ.not_mem_image_of_not_mem hk hKU hy hyK)).2, mul_zero]
  have hPK : IntegrableOn (hdensP (c k) b U W) K μ :=
    integrableOn_hdensP_compact b hn (hN.chart k) hU hW hK hKU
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

/-- **P2 for `δP₀`**: for `Y ∈ C¹` vanishing on `S` off `φ_k(K)`, `δP₀[Y] = ∫_{U_k} δp[Y]`. -/
theorem deltaP_eq_chart (hV : 0 < Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    {k : ι} (hk : k ∈ σ.s) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (c k).U)
    {Y : V × ℝ → V × ℝ} (hY : ContDiff ℝ 1 Y) (hY0 : ∀ p ∈ S, p ∉ (c k).φ '' K → Y p = 0) :
    σ.deltaP b Y = ∫ y in (c k).U, pdot (c k) b Y y ∂b.addHaar := by
  have hinj : ∀ i ∈ σ.s, InjOn (c i).φ (c i).U := σ.injOn
  have hzero : ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∉ (c k).φ '' K → pdot (c i) b Y y = 0 :=
    fun i y hy hyK => (densities_eq_zero_of_eventually b (field_eventually_zero hK hKU hY0 hy hyK)
      Y).2.2.1
  rw [σ.deltaP_eq' hV hN hY]
  refine sum_integral_eq_single hE b.addHaar σ.isChartPartition hinj hk
    (fun i _ y hy => pdot_trans b hE (hinj k hk) hy (differentiableAt_comp_chart hY hy.1)
      (differentiableAt_comp_chart hY (trans_mem hy))) (fun i _ y hy hne => ?_) hK hKU
    (fun y hy hyK => hzero k y hy (σ.not_mem_image_of_not_mem hk hKU hy hyK))
    (integrableOn_pdot_compact b hY hK hKU)
  by_contra hov
  exact hne (hzero i y hy fun hm => hov (chart_point_mem_overlap hKU hy hm))

/-- **P2 for `δV`**: for `Y ∈ C¹` vanishing on `S` off `φ_k(K)`, `δV[Y] = ∫_{U_k} ε δv[Y]`. -/
theorem deltaV_eq_chart (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    {k : ι} (hk : k ∈ σ.s) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (c k).U)
    {Y : V × ℝ → V × ℝ} (hY : ContDiff ℝ 1 Y) (hY0 : ∀ p ∈ S, p ∉ (c k).φ '' K → Y p = 0) :
    σ.deltaV b N Y = ∫ y in (c k).U, orientC (c k) N b y * vdot (c k) b Y y ∂b.addHaar := by
  have hinj : ∀ i ∈ σ.s, InjOn (c i).φ (c i).U := σ.injOn
  have hzero : ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∉ (c k).φ '' K → vdot (c i) b Y y = 0 :=
    fun i y hy hyK => (densities_eq_zero_of_eventually b (field_eventually_zero hK hKU hY0 hy hyK)
      Y).2.2.2
  rw [σ.deltaV_eq' hN hY]
  have e : ∑ i ∈ σ.s, ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) *
      vdot (c i) b Y y ∂b.addHaar = ∑ i ∈ σ.s, ∫ y in (c i).U,
      σ.χ i ((c i).φ y) * (orientC (c i) N b y * vdot (c i) b Y y) ∂b.addHaar :=
    Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
      fun y _ => by ring
  rw [e]
  refine sum_integral_eq_single hE b.addHaar σ.isChartPartition hinj hk
    (F := fun i y => orientC (c i) N b y * vdot (c i) b Y y)
    (fun i _ y hy => orient_vdot_trans b N hE (hinj k hk) hy (differentiableAt_comp_chart hY hy.1)
      (differentiableAt_comp_chart hY (trans_mem hy))) (fun i _ y hy hne => ?_) hK hKU
    (fun y hy hyK => by rw [hzero k y hy (σ.not_mem_image_of_not_mem hk hKU hy hyK), mul_zero])
    (((continuousOn_orientC (hN.chart k) b).mul (continuousOn_vdot (ch := c k) b hY)).mono
      hKU |>.integrableOn_compact hK)
  by_contra hov
  exact hne (by rw [hzero i y hy fun hm => hov (chart_point_mem_overlap hKU hy hm), mul_zero])

/-- `δP₀[Y]` depends only on `Y` along `Σ`. -/
lemma deltaP_congr_S (hV : 0 < Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    {Y Y' : V × ℝ → V × ℝ} (hY : ContDiff ℝ 1 Y) (hY' : ContDiff ℝ 1 Y')
    (hS : ∀ p ∈ S, Y p = Y' p) : σ.deltaP b Y = σ.deltaP b Y' := by
  rw [σ.deltaP_eq' hV hN hY, σ.deltaP_eq' hV hN hY']
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  congr 1
  refine pdot_congr b ?_
  filter_upwards [(c i).isOpen.mem_nhds hy] with z hz
  exact hS _ ((c i).mapsTo hz)

/-- `δV[Y]` depends only on `Y` along `Σ`. -/
lemma deltaV_congr_S (hN : IsUnitNormal S c N)
    {Y Y' : V × ℝ → V × ℝ} (hY : ContDiff ℝ 1 Y) (hY' : ContDiff ℝ 1 Y')
    (hS : ∀ p ∈ S, Y p = Y' p) : σ.deltaV b N Y = σ.deltaV b N Y' := by
  rw [σ.deltaV_eq' hN hY, σ.deltaV_eq' hN hY']
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  congr 1
  refine vdot_congr b ?_
  filter_upwards [(c i).isOpen.mem_nhds hy] with z hz
  exact hS _ ((c i).mapsTo hz)

lemma deltaF_sum (hV : 0 < Module.finrank ℂ V) (hN : IsUnitNormal S c N) (hh : ℝ) {κ : Type*}
    (t : Finset κ) {Y : κ → V × ℝ → V × ℝ} (hY : ∀ k, ContDiff ℝ 1 (Y k)) :
    σ.deltaP b (fun p => ∑ k ∈ t, Y k p) - hh * σ.deltaV b N (fun p => ∑ k ∈ t, Y k p) =
      ∑ k ∈ t, (σ.deltaP b (Y k) - hh * σ.deltaV b N (Y k)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h1 := σ.deltaP_smul (b := b) hV hN (W := (0 : V × ℝ → V × ℝ)) contDiff_const 0
    have h2 := σ.deltaV_smul (b := b) hN (W := (0 : V × ℝ → V × ℝ)) contDiff_const 0
    simp only [zero_smul, zero_mul] at h1 h2
    simp only [Finset.sum_empty]
    have e : (fun _ : V × ℝ => (0 : V × ℝ)) = (0 : V × ℝ → V × ℝ) := rfl
    rw [e, h1, h2]; ring
  | insert a t ha ih =>
    have hsum : ContDiff ℝ 1 (fun p => ∑ k ∈ t, Y k p) := ContDiff.sum fun k _ => hY k
    have e : (fun p => ∑ k ∈ insert a t, Y k p) = Y a + fun p => ∑ k ∈ t, Y k p := by
      funext p; simp [Finset.sum_insert ha]
    rw [e, σ.deltaP_add (b := b) hV hN (hY a) hsum, σ.deltaV_add (b := b) hN (hY a) hsum, Finset.sum_insert ha,
      ← ih]
    ring

/-- **tangential invariance of Hess_h, the identity of its proof** (`n ≥ 2`, every compact atlas hypersurface with `C¹`
unit normal, no stationarity): for a `C¹` field `U` tangent to `Σ` (`g₁(N, U) = 0` on `Σ`) and a `C²` field
`W`, `Hess_h(U, W) = −δ𝓕_h[(DW)(U)] = −(δP₀[(DW)U] − h δV[(DW)U])`. -/
theorem hessF_tangent_eq (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 2 W)
    (htan : ∀ p ∈ S, g1pair (ofProd p) (N p) (U p) = 0) (hh : ℝ) :
    σ.hessF (σ.cbasis h) N hh U W =
      -(σ.deltaP (σ.cbasis h) (derAlong W U) - hh * σ.deltaV (σ.cbasis h) N (derAlong W U)) := by
  classical
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  have hV : 0 < Module.finrank ℂ V := by omega
  obtain ⟨ρ, hρ⟩ := σ.exists_smoothChartPartition
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  set Uk : ι → V × ℝ → V × ℝ := fun k p => ρ k p • U p
  have hUk : ∀ k, ContDiff ℝ 1 (Uk k) := fun k => (hρ.smooth k).smul hU
  set Yk : ι → V × ℝ → V × ℝ := fun k => derAlong W (Uk k)
  have hYk : ∀ k, ContDiff ℝ 1 (Yk k) := fun k => contDiff_derAlong hW (hUk k)
  -- each piece
  have hpiece : ∀ k ∈ σ.s, σ.hessF b N hh (Uk k) W =
      -(σ.deltaP b (Yk k) - hh * σ.deltaV b N (Yk k)) := by
    intro k hk
    obtain ⟨L, hL, hLU, hLρ⟩ := hρ.tsupp k hk
    have hU0 : ∀ p ∈ S, p ∉ (c k).φ '' L → Uk k p = 0 := by
      intro p hp hpL
      by_cases hρ0 : ρ k p = 0
      · simp [Uk, hρ0]
      · exact absurd (hLρ p (subset_tsupport _ hρ0) hp) hpL
    have hY0 : ∀ p ∈ S, p ∉ (c k).φ '' L → Yk k p = 0 := by
      intro p hp hpL
      simp [Yk, derAlong, hU0 p hp hpL]
    have hU0c : ∀ y ∈ (c k).U, y ∉ L → Uk k ((c k).φ y) = 0 := fun y hy hyL =>
      hU0 _ ((c k).mapsTo hy) (σ.not_mem_image_of_not_mem hk hLU hy hyL)
    have htank : ∀ y ∈ (c k).U, g1pair (ofProd ((c k).φ y)) (N ((c k).φ y)) (Uk k ((c k).φ y)) = 0 := by
      intro y hy
      simp only [Uk]
      rw [← g1Lin_apply, map_smul, g1Lin_apply, htan _ ((c k).mapsTo hy), smul_zero]
    rw [σ.hessF_eq_chart_char b hn hE hN hk hL hLU (hUk k) hW1 hU0 hh,
      integral_hd_tangent_cut b hn hE (hN.chart k) (σ.injOn k hk) (hUk k) hW hL hLU hU0c htank hh,
      σ.deltaP_eq_chart b hV hE hN hk hL hLU (hYk k) hY0,
      σ.deltaV_eq_chart b hE hN hk hL hLU (hYk k) hY0]
    congr 1
    rw [integral_sub, integral_const_mul]
    · exact integrableOn_of_zero_off (c k).isOpen (integrableOn_pdot_compact b (hYk k) hL hLU)
        fun y hy hyL => (densities_eq_zero_of_eventually b (field_eventually_zero hL hLU hY0 hy
          (σ.not_mem_image_of_not_mem hk hLU hy hyL)) W).2.2.1
    · refine (integrableOn_of_zero_off (c k).isOpen ((((continuousOn_orientC (hN.chart k) b).mul
        (continuousOn_vdot (ch := c k) b (hYk k))).mono hLU).integrableOn_compact hL)
        fun y hy hyL => ?_).const_mul hh
      show orientC (c k) N b y * vdot (c k) b (Yk k) y = 0
      rw [(densities_eq_zero_of_eventually b (field_eventually_zero hL hLU hY0 hy
        (σ.not_mem_image_of_not_mem hk hLU hy hyL)) W).2.2.2, mul_zero]
  -- the sum
  have hsumS : ∀ p ∈ S, (∑ k ∈ σ.s, Uk k p) = U p := fun p hp => by
    simp only [Uk, ← Finset.sum_smul, hρ.sum_eq_one p hp, one_smul]
  have hHess : σ.hessF b N hh U W = σ.hessF b N hh (fun p => ∑ k ∈ σ.s, Uk k p) W := by
    refine σ.hessF_congr_left_chart hh fun i y hy => Or.inl ?_
    filter_upwards [(c i).isOpen.mem_nhds hy] with z hz
    simp only [Function.comp_apply]
    rw [hsumS _ ((c i).mapsTo hz)]
  rw [hHess, σ.hessF_sum_left hn hN _ hh σ.s hUk hW1, Finset.sum_congr rfl hpiece,
    Finset.sum_neg_distrib, ← σ.deltaF_sum b hV hN hh σ.s hYk]
  have hYS : ∀ p ∈ S, derAlong W U p = ∑ k ∈ σ.s, Yk k p := by
    intro p hp
    have e : ∑ k ∈ σ.s, Yk k p = fderiv ℝ W p (∑ k ∈ σ.s, Uk k p) := by
      simp only [Yk, derAlong, map_sum]
    rw [e, hsumS p hp]
    rfl
  have hYsum : ContDiff ℝ 1 (fun p => ∑ k ∈ σ.s, Yk k p) := ContDiff.sum fun k _ => hYk k
  rw [σ.deltaP_congr_S b hV hN (contDiff_derAlong hW hU) hYsum hYS,
    σ.deltaV_congr_S b hN (contDiff_derAlong hW hU) hYsum hYS]

/-- **tangential invariance of Hess_h** (`n ≥ 2`): if `H₀ ≡ h` on `Σ_reg` and `U` is a `C¹` field tangent to `Σ`, then
`Hess_h(U, W) = 0` for every `C¹` field `W`. -/
theorem hessF_tangent (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) {hh : ℝ} (hH : HZeroEq c N hh)
    {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W)
    (htan : ∀ p ∈ S, g1pair (ofProd p) (N p) (U p) = 0) :
    σ.hessF (σ.cbasis h) N hh U W = 0 := by
  set b := σ.cbasis h
  have hFV := σ.firstVariation hn h hN
  -- `C²` (smooth) fields first
  have hsm : ∀ g : V × ℝ → V × ℝ, ContDiff ℝ 2 g → σ.hessF b N hh U g = 0 := by
    intro g hg
    rw [σ.hessF_tangent_eq hn h hN hU hg htan hh,
      hFV.deltaP_eq hH (contDiff_derAlong hg hU), sub_self, neg_zero]
  -- approximation
  obtain ⟨C, hC0, hC⟩ := σ.exists_hessF_bound (b := b) hn hN hh
  obtain ⟨a, ha0, ha⟩ := exists_jetNorm_bound hS hU
  refine eq_of_abs_sub_le_all (fun ε hε => ?_)
  -- `|Hess(U,W)| ≤ ε` for all `ε > 0`
  set δ := ε / (C * a + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g, hg, -, hgε⟩ := exists_smooth_near hS hW hδ
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hgW : ContDiff ℝ 1 (g - W) := hg1.sub hW
  have hlin : σ.hessF b N hh U W = σ.hessF b N hh U g - σ.hessF b N hh U (g - W) := by
    rw [σ.hessF_comm, σ.hessF_comm (U := U) (W := g), σ.hessF_comm (U := U) (W := g - W)]
    have e : g = (g - W) + W := by abel
    conv_rhs => rw [show σ.hessF b N hh g U = σ.hessF b N hh ((g - W) + W) U by rw [← e]]
    rw [σ.hessF_add_left hn hN hh hgW hW hU]
    ring
  rw [hlin, hsm g (hg.of_le (WithTop.coe_le_coe.mpr le_top)), zero_sub, sub_zero, abs_neg]
  have hb := hC U (g - W) hU hgW a δ ha0 hδ.le ha hgε
  calc |σ.hessF b N hh U (g - W)| ≤ C * (a * δ) := hb
    _ = (C * a) * δ := by ring
    _ ≤ (C * a + 1) * δ := by nlinarith
    _ = ε := by simp only [δ]; field_simp

/-- **tangential invariance of Hess_h, consequence**: `Hess_h(W₁, W₂)` depends only on the normal components
`g₁(N, W_i)` on `Σ` (`H₀ ≡ h` on `Σ_reg`, `n ≥ 2`). -/
theorem hessF_congr_normal (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) {hh : ℝ} (hH : HZeroEq c N hh)
    {W₁ W₁' W₂ W₂' : V × ℝ → V × ℝ} (hW₁ : ContDiff ℝ 1 W₁) (hW₁' : ContDiff ℝ 1 W₁')
    (hW₂ : ContDiff ℝ 1 W₂) (hW₂' : ContDiff ℝ 1 W₂')
    (h₁ : ∀ p ∈ S, g1pair (ofProd p) (N p) (W₁ p) = g1pair (ofProd p) (N p) (W₁' p))
    (h₂ : ∀ p ∈ S, g1pair (ofProd p) (N p) (W₂ p) = g1pair (ofProd p) (N p) (W₂' p)) :
    σ.hessF (σ.cbasis h) N hh W₁ W₂ = σ.hessF (σ.cbasis h) N hh W₁' W₂' := by
  set b := σ.cbasis h
  have htan : ∀ {A A' : V × ℝ → V × ℝ}, (∀ p ∈ S, g1pair (ofProd p) (N p) (A p) =
      g1pair (ofProd p) (N p) (A' p)) → ∀ p ∈ S, g1pair (ofProd p) (N p) ((A - A') p) = 0 := by
    intro A A' hA p hp
    rw [Pi.sub_apply, ← g1Lin_apply, map_sub, g1Lin_apply, g1Lin_apply, hA p hp, sub_self]
  have e1 : σ.hessF b N hh W₁ W₂ = σ.hessF b N hh W₁' W₂ := by
    have hW₁d : ContDiff ℝ 1 (W₁ - W₁') := hW₁.sub hW₁'
    have hd := σ.hessF_tangent hn h hS hN hH hW₁d hW₂ (htan h₁)
    have e : W₁ = (W₁ - W₁') + W₁' := by abel
    rw [show σ.hessF b N hh W₁ W₂ = σ.hessF b N hh ((W₁ - W₁') + W₁') W₂ by rw [← e],
      σ.hessF_add_left hn hN hh hW₁d hW₁' hW₂, hd, zero_add]
  have e2 : σ.hessF b N hh W₁' W₂ = σ.hessF b N hh W₁' W₂' := by
    have hW₂d : ContDiff ℝ 1 (W₂ - W₂') := hW₂.sub hW₂'
    have hd := σ.hessF_tangent hn h hS hN hH hW₂d hW₁' (htan h₂)
    have e : W₂ = (W₂ - W₂') + W₂' := by abel
    rw [σ.hessF_comm, show σ.hessF b N hh W₂ W₁' = σ.hessF b N hh ((W₂ - W₂') + W₂') W₁' by
      rw [← e], σ.hessF_add_left hn hN hh hW₂d hW₂' hW₁', hd, zero_add, σ.hessF_comm]
  rw [e1, e2]

end HPerimeterData

end PansuC2
