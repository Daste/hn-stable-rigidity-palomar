/-
T2, step R4a: **pole cut-offs.**

`cutχ t p = s(|z|²/t² − 1)` (`s` the smooth transition) is a smooth function equal to `0` on
`{|z| ≤ t}` and to `1` on `{|z|² ≥ 2t²}`, with `|Dχ_t(p)| ≤ B/|z|` uniformly in `t > 0`. For a
smooth field `W` the fields `χ_t W` agree with `W` near every point off the `t`-axis for small `t`,
and their jets on a compact set are bounded by `A(1 + 1/|z|)` uniformly in `t`.

`tendsto_hessF_cut`: on the unit Pansu sphere (`n ≥ 2`, any partition of unity on `ballAtlas n`),
`Hess_h(χ_t W, χ_t W) → Hess_h(W, W)` and `δV[χ_t W] → δV[W]` as `t → 0⁺` (dominated convergence;
the domination `C(1 + |z|⁻¹)³` is integrable on the cap charts because `2n ≥ 4 > 3`, and bounded
on the meridian chart). This is CKL-JS Proposition 5.1 (cap estimate), used through the
weaker statement that the cut-off error tends to `0`.
-/
module

public import PansuC2.ChartForms
public import PansuC2.ChartLocality
public import PansuC2.T1.GaussGreenAux
public import PansuC2.T2.MeridExt
public import PansuC2.T2.ModelBall
public import PansuC2.T2.ModelHessian

@[expose] public section

open Complex Filter Topology Set Function MeasureTheory
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

namespace MB

/-! ### The smooth transition -/

lemma deriv_smoothTransition_eq_zero {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hopen : ∀ y, y < 0 ∨ 1 < y → deriv Real.smoothTransition y = 0 := by
    intro y hy
    rcases hy with hy | hy
    · have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [gt_mem_nhds hy] with z hz using Real.smoothTransition.zero_of_nonpos hz.le
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [lt_mem_nhds hy] with z hz using Real.smoothTransition.one_of_one_le hz.le
      rw [this.deriv_eq, deriv_const]
  rcases hx with hx | hx
  · have h := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Iio x))
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hopen y (Or.inl (lt_of_lt_of_le hy hx))).symm
  · have h := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Ioi x))
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hopen y (Or.inr (lt_of_le_of_lt hx hy))).symm

lemma exists_bound_deriv_smoothTransition :
    ∃ B, 0 ≤ B ∧ ∀ x, |deriv Real.smoothTransition x| ≤ B := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 1))
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hB x hx).trans (le_max_left _ _)
  · have : x ≤ 0 ∨ 1 ≤ x := by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h
      · left; exact h.le
      · right; exact h.le
    rw [deriv_smoothTransition_eq_zero this, abs_zero]; exact le_max_right _ _

/-! ### The cut-off -/

section Cut

variable {n : ℕ}

attribute [local instance] InnerProductSpace.complexToReal

/-- The pole cut-off `χ_t(z, t') = s(|z|²/t² − 1)`. -/
def cutχ (t : ℝ) (p : StableRigidity.Heis n) : ℝ := Real.smoothTransition (‖p.1‖ ^ 2 / t ^ 2 - 1)

lemma contDiff_normSq_fst : ContDiff ℝ ∞ (fun p : StableRigidity.Heis n => ‖p.1‖ ^ 2) :=
  ContDiff.norm_sq ℂ contDiff_fst

lemma contDiff_cutχ (t : ℝ) : ContDiff ℝ ∞ (cutχ (n := n) t) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_normSq_fst.div_const _).sub
    contDiff_const)

lemma cutχ_eq_one {t : ℝ} (ht : 0 < t) {p : StableRigidity.Heis n} (h : 2 * t ^ 2 ≤ ‖p.1‖ ^ 2) :
    cutχ t p = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith)

lemma cutχ_eq_zero {t : ℝ} (ht : 0 < t) {p : StableRigidity.Heis n} (h : ‖p.1‖ ≤ t) :
    cutχ t p = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_one (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma cutχ_nonneg (t : ℝ) (p : StableRigidity.Heis n) : 0 ≤ cutχ t p :=
  Real.smoothTransition.nonneg _

lemma cutχ_le_one (t : ℝ) (p : StableRigidity.Heis n) : cutχ t p ≤ 1 :=
  Real.smoothTransition.le_one _

lemma hasFDerivAt_normSq_fst (p : StableRigidity.Heis n) :
    HasFDerivAt (fun p : StableRigidity.Heis n => ‖p.1‖ ^ 2)
      ((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ)) p :=
  (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst

lemma norm_fderiv_cutχ_le {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    {t : ℝ} (ht : 0 < t) {p : StableRigidity.Heis n} (hp : p.1 ≠ 0) :
    ‖fderiv ℝ (cutχ t) p‖ ≤ 4 * B / ‖p.1‖ := by
  have hz : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
  set q := ‖p.1‖ ^ 2 / t ^ 2 - 1
  have hq : HasFDerivAt (fun p : StableRigidity.Heis n => ‖p.1‖ ^ 2 / t ^ 2 - 1)
      ((t ^ 2)⁻¹ • (2 • innerSL ℝ p.1).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ)) p := by
    have := (HasFDerivAt.mul_const (hasFDerivAt_normSq_fst p) ((t ^ 2)⁻¹)).sub_const 1
    convert this using 1
    · funext q; rw [div_eq_mul_inv]
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition q) q :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero q).hasDerivAt
  have hc := hs.comp_hasFDerivAt p hq
  rw [show cutχ (n := n) t = Real.smoothTransition ∘ fun p : StableRigidity.Heis n =>
    ‖p.1‖ ^ 2 / t ^ 2 - 1 from rfl, hc.fderiv]
  have hn1 : ‖(2 • innerSL ℝ p.1).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ)‖ ≤ 2 * ‖p.1‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖(2 : ℕ) • innerSL ℝ p.1‖ ≤ 2 * ‖p.1‖ := by
      rw [two_nsmul]
      refine (norm_add_le _ _).trans ?_
      rw [innerSL_apply_norm]; linarith
    have h2 := ContinuousLinearMap.norm_fst_le ℝ (EuclideanSpace ℂ (Fin n)) ℝ
    calc _ ≤ 2 * ‖p.1‖ * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos ht 2))]
  by_cases hcase : 2 * t ^ 2 ≤ ‖p.1‖ ^ 2
  · rw [deriv_smoothTransition_eq_zero (Or.inr (by
      show 1 ≤ ‖p.1‖ ^ 2 / t ^ 2 - 1
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith)), abs_zero, zero_mul]
    positivity
  · push Not at hcase
    have hinv : (t ^ 2)⁻¹ ≤ 2 / ‖p.1‖ ^ 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      linarith
    calc |deriv Real.smoothTransition q| * ((t ^ 2)⁻¹ * ‖(2 • innerSL ℝ p.1).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ)‖)
        ≤ B * (2 / ‖p.1‖ ^ 2 * (2 * ‖p.1‖)) :=
          mul_le_mul (hB q) (mul_le_mul hinv hn1 (norm_nonneg _) (by positivity))
            (by positivity) hB0
      _ = 4 * B / ‖p.1‖ := by field_simp; ring

/-- The cut field `χ_t W`. -/
def cutField (t : ℝ) (W : StableRigidity.Heis n → StableRigidity.Heis n) (p : StableRigidity.Heis n) :
    StableRigidity.Heis n := cutχ t p • W p

lemma contDiff_cutField (t : ℝ) {W : StableRigidity.Heis n → StableRigidity.Heis n}
    (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (cutField t W) :=
  (contDiff_cutχ t).smul hW

lemma cutField_eq_zero {t : ℝ} (ht : 0 < t) (W : StableRigidity.Heis n → StableRigidity.Heis n)
    {p : StableRigidity.Heis n} (h : ‖p.1‖ < t) : cutField t W p = 0 := by
  simp [cutField, cutχ_eq_zero ht h.le]

/-- `χ_t W = W` near every point `p` with `2t² < |z|²`. -/
lemma cutField_eventuallyEq {t : ℝ} (ht : 0 < t) (W : StableRigidity.Heis n → StableRigidity.Heis n)
    {p : StableRigidity.Heis n} (h : 2 * t ^ 2 < ‖p.1‖ ^ 2) : cutField t W =ᶠ[𝓝 p] W := by
  have hc : Continuous fun p : StableRigidity.Heis n => ‖p.1‖ ^ 2 := contDiff_normSq_fst.continuous
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with q hq
  simp [cutField, cutχ_eq_one ht hq.le]

/-- The jet of `χ_t W`: `|χ_t W| + |D(χ_t W)| ≤ |W| + |DW| + (4B/|z|)|W|`. -/
lemma jetNorm_cutField_le {W : StableRigidity.Heis n → StableRigidity.Heis n} (hW : ContDiff ℝ 1 W)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) {t : ℝ} (ht : 0 < t)
    {p : StableRigidity.Heis n} (hp : p.1 ≠ 0) :
    jetNorm (cutField t W) p ≤ jetNorm W p + 4 * B / ‖p.1‖ * ‖W p‖ := by
  have hχ := (contDiff_cutχ (n := n) t).differentiable (by simp) p
  have hWd := hW.differentiable one_ne_zero p
  have hd : fderiv ℝ (cutField t W) p =
      cutχ t p • fderiv ℝ W p + (fderiv ℝ (cutχ t) p).smulRight (W p) := fderiv_smul hχ hWd
  have h0 := cutχ_nonneg t p
  have h1 := cutχ_le_one t p
  have hDχ := norm_fderiv_cutχ_le hB0 hB ht hp
  simp only [jetNorm]
  rw [hd]
  have e1 : ‖cutField t W p‖ ≤ ‖W p‖ := by
    rw [cutField, norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have e2 : ‖cutχ t p • fderiv ℝ W p + (fderiv ℝ (cutχ t) p).smulRight (W p)‖ ≤
      ‖fderiv ℝ W p‖ + 4 * B / ‖p.1‖ * ‖W p‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right hDχ (norm_nonneg _)
  linarith

end Cut

/-! ### Integrability of `|z|⁻³` in the charts of `∂𝔅` -/

section Integrable

variable {n : ℕ}

attribute [local instance] InnerProductSpace.complexToReal

lemma ballAtlas_fst_eq_zero {i : Option Bool} {y : EuclideanSpace ℂ (Fin n)}
    (hy : y ∈ (ballAtlas n i).U) (h0 : ((ballAtlas n i).φ y).1 = 0) : y = 0 := by
  rcases i with _ | _ | _
  · exfalso
    have hy' : y ∈ bigDom := hy
    rw [ballAtlas_none_φ] at h0
    have := norm_meridB_fst hy'
    rw [h0, norm_zero] at this
    exact (cos_pos_of_abs_lt (abs_polarB_fst_lt hy')).ne' this.symm
  · change ((capChartP (-1) (Or.inr rfl)).φ y).1 = 0 at h0
    rwa [capChartP_φ] at h0
  · change ((capChartP 1 (Or.inl rfl)).φ y).1 = 0 at h0
    rwa [capChartP_φ] at h0

lemma integrableOn_norm_inv_cube_ball [MeasurableSpace (EuclideanSpace ℂ (Fin n))]
    [BorelSpace (EuclideanSpace ℂ (Fin n))] (hn : 2 ≤ n)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure] :
    IntegrableOn (fun y : EuclideanSpace ℂ (Fin n) => ‖y‖⁻¹ ^ 3) (Metric.ball 0 2) μ := by
  haveI : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hd : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  rw [integrableOn_fun_norm_addHaar μ (f := fun r : ℝ => r⁻¹ ^ 3)]
  have hc : IntegrableOn (fun y : ℝ => y ^ (2 * n - 4)) (Ioo 0 2) :=
    (continuous_pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine hc.congr_fun (fun y hy => ?_) measurableSet_Ioo
  have hy0 : 0 < y := hy.1
  simp only [smul_eq_mul, hd]
  have e : 2 * n - 1 = (2 * n - 4) + 3 := by omega
  rw [e, pow_add, inv_pow]
  field_simp

/-- `|z|⁻³` is integrable on compact subsets of every chart of `∂𝔅` (`n ≥ 2`). -/
lemma integrableOn_inv_cube_chart [MeasurableSpace (EuclideanSpace ℂ (Fin n))]
    [BorelSpace (EuclideanSpace ℂ (Fin n))] (hn : 2 ≤ n)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure] (i : Option Bool)
    {K : Set (EuclideanSpace ℂ (Fin n))} (hKc : IsCompact K) (hKU : K ⊆ (ballAtlas n i).U) :
    IntegrableOn (fun y => ‖((ballAtlas n i).φ y).1‖⁻¹ ^ 3) K μ := by
  rcases i with _ | _ | _
  · have hcont : ContinuousOn (fun y => ‖((ballAtlas n none).φ y).1‖⁻¹ ^ 3) (ballAtlas n none).U := by
      refine ((((ballAtlas n none).contDiff.continuousOn.fst).norm).inv₀ fun y hy => ?_).pow 3
      intro h0
      exact (ne_zero_of_mem_bigDom hy) (ballAtlas_fst_eq_zero hy (norm_eq_zero.mp h0))
    exact (hcont.mono hKU).integrableOn_compact hKc
  · have hK : K ⊆ Metric.ball 0 2 := fun y hy => by
      have := hKU hy
      change y ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 at this
      exact Metric.ball_subset_ball (by norm_num) this
    refine ((integrableOn_norm_inv_cube_ball hn μ).mono_set hK).congr_fun (fun y _ => ?_)
      hKc.isClosed.measurableSet
    change ‖y‖⁻¹ ^ 3 = ‖((capChartP (-1) (Or.inr rfl)).φ y).1‖⁻¹ ^ 3
    rw [capChartP_φ]
  · have hK : K ⊆ Metric.ball 0 2 := fun y hy => by
      have := hKU hy
      change y ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 at this
      exact Metric.ball_subset_ball (by norm_num) this
    refine ((integrableOn_norm_inv_cube_ball hn μ).mono_set hK).congr_fun (fun y _ => ?_)
      hKc.isClosed.measurableSet
    change ‖y‖⁻¹ ^ 3 = ‖((capChartP 1 (Or.inl rfl)).φ y).1‖⁻¹ ^ 3
    rw [capChartP_φ]

end Integrable

/-! ### Dominated convergence on one chart -/

section Dominated

variable {X : Type*} [MeasurableSpace X]

lemma tendsto_setIntegral_compact {μ : Measure X} {U K : Set X} (hKm : MeasurableSet K)
    (hUm : MeasurableSet U) (hKU : K ⊆ U) {F : ℝ → X → ℝ} {f : X → ℝ}
    (hF0 : ∀ t, ∀ y ∈ U, y ∉ K → F t y = 0) (hf0 : ∀ y ∈ U, y ∉ K → f y = 0)
    (hmeas : ∀ t, 0 < t → AEStronglyMeasurable (F t) (μ.restrict K)) {g : X → ℝ}
    (hg : IntegrableOn g K μ) (hbound : ∀ t, 0 < t → ∀ᵐ y ∂(μ.restrict K), ‖F t y‖ ≤ g y)
    (hlim : ∀ᵐ y ∂(μ.restrict K), Tendsto (fun t => F t y) (𝓝[>] 0) (𝓝 (f y))) :
    Tendsto (fun t => ∫ y in U, F t y ∂μ) (𝓝[>] 0) (𝓝 (∫ y in U, f y ∂μ)) := by
  have e : ∀ t, ∫ y in U, F t y ∂μ = ∫ y in K, F t y ∂μ := fun t =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUm hKU fun y hy => hF0 t y hy.1 hy.2
  have e' : ∫ y in U, f y ∂μ = ∫ y in K, f y ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUm hKU fun y hy => hf0 y hy.1 hy.2
  simp_rw [e, e']
  exact tendsto_integral_filter_of_dominated_convergence g
    (eventually_nhdsWithin_of_forall fun t ht => hmeas t ht) 
    (eventually_nhdsWithin_of_forall fun t ht => hbound t ht) hg hlim

end Dominated

lemma one_add_pow_le {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : k ≤ 3) : (1 + a) ^ k ≤ 4 * (1 + a ^ 3) := by
  have h3 : (1 + a) ^ 3 ≤ 4 * (1 + a ^ 3) := by
    linear_combination 3 * sq_nonneg (a - 1) + 3 * mul_nonneg ha (sq_nonneg (a - 1))
  calc (1 + a) ^ k ≤ (1 + a) ^ 3 := pow_le_pow_right₀ (by linarith) hk
    _ ≤ _ := h3

/-! ### The cut-off limit on `∂𝔅` -/

section Limit

variable {n : ℕ}

attribute [local instance] InnerProductSpace.complexToReal

variable {ρ : StableRigidity.Heis n → ℝ} {O : Set (StableRigidity.Heis n)}

/-- Uniform jet bound for `χ_t W` on `∂𝔅`: `|χ_t W|_{C¹}(p) ≤ A (1 + |z|⁻¹)`. -/
lemma exists_jet_bound {W : StableRigidity.Heis n → StableRigidity.Heis n} (hW : ContDiff ℝ 1 W) :
    ∃ A, 0 ≤ A ∧ ∀ t, 0 < t → ∀ p ∈ frontier (StableRigidity.pansuBall n), p.1 ≠ 0 →
      jetNorm (cutField t W) p ≤ A * (1 + ‖p.1‖⁻¹) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_deriv_smoothTransition
  have hc : Continuous fun p : StableRigidity.Heis n => jetNorm W p + 4 * B * ‖W p‖ :=
    (hW.continuous.norm.add (hW.continuous_fderiv one_ne_zero).norm).add
      (continuous_const.mul hW.continuous.norm)
  obtain ⟨A, hA⟩ := (isCompact_frontier_pansuBall n).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A 0, le_max_right _ _, fun t ht p hp hp0 => ?_⟩
  have h1 := jetNorm_cutField_le hW hB0 hB ht hp0
  have h2 := (Real.le_norm_self _).trans (hA p hp)
  have hj := jetNorm_nonneg W p
  have hw := norm_nonneg (W p)
  have hz : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
  have hz' : 0 ≤ ‖p.1‖⁻¹ := inv_nonneg.mpr hz.le
  have e : 4 * B / ‖p.1‖ * ‖W p‖ = 4 * B * ‖W p‖ * ‖p.1‖⁻¹ := by field_simp
  rw [e] at h1
  have hX : jetNorm W p + 4 * B * ‖W p‖ ≤ max A 0 := h2.trans (le_max_left _ _)
  have hBW : 0 ≤ 4 * B * ‖W p‖ := mul_nonneg (mul_nonneg (by norm_num) hB0) hw
  have hA1 : jetNorm W p ≤ max A 0 := by linarith
  have hA2 : 4 * B * ‖W p‖ * ‖p.1‖⁻¹ ≤ max A 0 * ‖p.1‖⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) hz'
  linear_combination h1 + hA1 + hA2

/-- `χ_t W ∘ φ = W ∘ φ` near every chart point off the poles, for small `t`. -/
lemma eventually_cutField_comp {W : StableRigidity.Heis n → StableRigidity.Heis n} {i : Option Bool}
    {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ (ballAtlas n i).U) (h0 : ((ballAtlas n i).φ y).1 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), cutField t W ∘ (ballAtlas n i).φ =ᶠ[𝓝 y] W ∘ (ballAtlas n i).φ := by
  have hz : 0 < ‖((ballAtlas n i).φ y).1‖ ^ 2 := by have := norm_pos_iff.mpr h0; positivity
  have hct : ContinuousAt (fun t : ℝ => 2 * t ^ 2) 0 := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * t ^ 2 < ‖((ballAtlas n i).φ y).1‖ ^ 2 :=
    hct.eventually (gt_mem_nhds (by simpa using hz))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
  have hφ : ContinuousAt (ballAtlas n i).φ y :=
    (ballAtlas n i).contDiff.continuousOn.continuousAt ((ballAtlas n i).isOpen.mem_nhds hy)
  exact (cutField_eventuallyEq ht0 W ht).comp_tendsto hφ

lemma chi_le_one {S : Set (StableRigidity.Heis n)} {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ι → C2Chart E S} (σ : HPerimeterData S c) {i : ι} (hi : i ∈ σ.s)
    {p : StableRigidity.Heis n} (hp : p ∈ S) : σ.χ i p ≤ 1 := by
  rw [← σ.sum_eq_one p hp]
  exact Finset.single_le_sum (fun j _ => σ.nonneg j p) hi

/-- **Chart bounds**: on the compact support `K` of a chart weight, the three densities of
`χ_t W` are bounded by `M (1 + |z|⁻³)` uniformly in `t > 0`. -/
lemma chart_bounds (hD : IsDefFun (StableRigidity.pansuBall n) ρ O)
    (σ : HPerimeterData (frontier (StableRigidity.pansuBall n)) (ballAtlas n))
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ (EuclideanSpace ℂ (Fin n)))
    {W : StableRigidity.Heis n → StableRigidity.Heis n} (hW : ContDiff ℝ 1 W) {i : Option Bool}
    (hi : i ∈ σ.s) :
    ∃ K, IsCompact K ∧ K ⊆ (ballAtlas n i).U ∧
      (∀ y ∈ (ballAtlas n i).U, y ∉ K → σ.χ i ((ballAtlas n i).φ y) = 0) ∧
      ∃ M, 0 ≤ M ∧ ∀ t, 0 < t → ∀ y ∈ K, ((ballAtlas n i).φ y).1 ≠ 0 →
        |σ.χ i ((ballAtlas n i).φ y) * hdensP (ballAtlas n i) b (cutField t W) (cutField t W) y|
          ≤ M * (1 + ‖((ballAtlas n i).φ y).1‖⁻¹ ^ 3) ∧
        |(σ.χ i ((ballAtlas n i).φ y) * orientC (ballAtlas n i) (unitN ρ) b y) *
            vmix (ballAtlas n i) b (cutField t W) (cutField t W) y|
          ≤ M * (1 + ‖((ballAtlas n i).φ y).1‖⁻¹ ^ 3) ∧
        |(σ.χ i ((ballAtlas n i).φ y) * orientC (ballAtlas n i) (unitN ρ) b y) *
            vdot (ballAtlas n i) b (cutField t W) y|
          ≤ M * (1 + ‖((ballAtlas n i).φ y).1‖⁻¹ ^ 3) := by
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  refine ⟨K, hKc, hKU, hK0, ?_⟩
  have hN := isUnitNormal_unitN hD (ballAtlas n)
  have hNS := unitN_eq_Nmod hD
  obtain ⟨C, hC0, hC⟩ := exists_chart_bound (ch := ballAtlas n i) b hKc hKU
  obtain ⟨A, hA0, hA⟩ := exists_jet_bound hW
  -- `|chartDet|⁻¹` is bounded on `K`
  have hcd : ContinuousOn (fun y => |chartDet (ballAtlas n i) (unitN ρ) b y|⁻¹) K :=
    ((continuousOn_chartDet (hN.chart i) b).mono hKU).abs.inv₀ fun y hy =>
      abs_ne_zero.mpr (chartDet_ne_zero (hN.chart i) b (hKU hy))
  obtain ⟨D, hD'⟩ := hKc.exists_bound_of_continuousOn hcd
  set D' := max D 0
  have hD0 : 0 ≤ D' := le_max_right _ _
  set M := 4 * ((C + 2 * C ^ 2 * D') * A ^ 2 + C * A ^ 2 + C * A)
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, hM0, fun t ht y hy hz => ?_⟩
  have hyU := hKU hy
  have hpS := (ballAtlas n i).mapsTo hyU
  set z := ((ballAtlas n i).φ y).1
  set a := ‖z‖⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (norm_nonneg _)
  have hU1 : ContDiff ℝ 1 (cutField t W) := ((contDiff_cutχ t).of_le (by simp)).smul hW
  have hdU := hU1.differentiable one_ne_zero ((ballAtlas n i).φ y)
  obtain ⟨hg1, hg2, hv1, hv2⟩ := hC y hy _ _ hdU hdU
  set J := jetNorm (cutField t W) ((ballAtlas n i).φ y)
  have hJ0 : 0 ≤ J := jetNorm_nonneg _ _
  have hJ : J ≤ A * (1 + a) := hA t ht _ hpS hz
  set X := 1 + a
  have hX1 : 1 ≤ X := by simp only [X]; linarith
  have hX0 : 0 ≤ X := by linarith
  have hP3 := one_add_pow_le ha (k := 3) le_rfl
  have hP2 := one_add_pow_le ha (k := 2) (by norm_num)
  have hP1 := one_add_pow_le ha (k := 1) (by norm_num)
  rw [pow_one] at hP1
  set P := 1 + a ^ 3
  have hJ2 : J ^ 2 ≤ A ^ 2 * X ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hJ0 hJ 2
  -- `|G|⁻¹ ≤ D' a`
  have hG : ‖gdens0 (ballAtlas n i) b y‖⁻¹ ≤ D' * a := by
    rw [gdens0_chart b (hN.chart i) hyU, norm_smul, norm_neg, Real.norm_eq_abs,
      hNS _ hpS]
    have hnz : ‖(Nmod ((ballAtlas n i).φ y)).1‖ = ‖z‖ := by simp [Nmod, norm_eJ_smul, z]
    rw [hnz, mul_inv]
    have h1 : |chartDet (ballAtlas n i) (unitN ρ) b y|⁻¹ ≤ D' := by
      have := hD' y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg _))] at this
      exact this.trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right h1 ha
  have hχ0 := σ.nonneg i ((ballAtlas n i).φ y)
  have hχ1 := chi_le_one σ hi hpS
  have hor : |orientC (ballAtlas n i) (unitN ρ) b y| ≤ 1 := HPerimeterData.abs_orientC_le (N := unitN ρ) (b := b) (ch := ballAtlas n i) y
  have hwt : |σ.χ i ((ballAtlas n i).φ y) * orientC (ballAtlas n i) (unitN ρ) b y| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hχ0]
    calc _ ≤ 1 * 1 := mul_le_mul hχ1 hor (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hχ0]
    have hd := abs_hdensP_le b (cutField t W) (cutField t W) y (ch := ballAtlas n i)
    have e1 : ‖gmix (ballAtlas n i) b (cutField t W) (cutField t W) y‖ ≤ C * (A ^ 2 * X ^ 2) := by
      refine hg2.trans ?_
      rw [← sq]; exact mul_le_mul_of_nonneg_left hJ2 hC0
    have e2 : 2 * (‖gdot (ballAtlas n i) b (cutField t W) y‖ * ‖gdot (ballAtlas n i) b (cutField t W) y‖) /
        ‖gdens0 (ballAtlas n i) b y‖ ≤ 2 * (C ^ 2 * (A ^ 2 * X ^ 2)) * (D' * X) := by
      rw [div_eq_mul_inv]
      have hgg : ‖gdot (ballAtlas n i) b (cutField t W) y‖ * ‖gdot (ballAtlas n i) b (cutField t W) y‖ ≤
          C ^ 2 * (A ^ 2 * X ^ 2) := by
        have := mul_le_mul hg1 hg1 (norm_nonneg _) (by positivity)
        calc _ ≤ C * J * (C * J) := this
          _ = C ^ 2 * J ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hJ2 (by positivity)
      have hGX : ‖gdens0 (ballAtlas n i) b y‖⁻¹ ≤ D' * X :=
        hG.trans (mul_le_mul_of_nonneg_left (by simp only [X]; linarith) hD0)
      exact mul_le_mul (by linarith) hGX (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    have e3 : C * (A ^ 2 * X ^ 2) + 2 * (C ^ 2 * (A ^ 2 * X ^ 2)) * (D' * X) ≤
        (C * A ^ 2 + 2 * C ^ 2 * D' * A ^ 2) * (4 * P) := by
      have h2 : C * A ^ 2 * X ^ 2 ≤ C * A ^ 2 * (4 * P) :=
        mul_le_mul_of_nonneg_left hP2 (by positivity)
      have h3 : 2 * C ^ 2 * D' * A ^ 2 * X ^ 3 ≤ 2 * C ^ 2 * D' * A ^ 2 * (4 * P) :=
        mul_le_mul_of_nonneg_left hP3 (by positivity)
      linear_combination h2 + h3
    have hfin : (C * A ^ 2 + 2 * C ^ 2 * D' * A ^ 2) * (4 * P) ≤ M * P := by
      have hP0 : 0 ≤ P := by positivity
      have k1 : 0 ≤ C * A ^ 2 * P := by positivity
      have k2 : 0 ≤ C * A * P := by positivity
      simp only [M]; linear_combination 4 * k1 + 4 * k2
    calc σ.χ i ((ballAtlas n i).φ y) * |hdensP (ballAtlas n i) b (cutField t W) (cutField t W) y|
        ≤ 1 * |hdensP (ballAtlas n i) b (cutField t W) (cutField t W) y| :=
          mul_le_mul_of_nonneg_right hχ1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; linarith
  · rw [abs_mul]
    have e1 : |vmix (ballAtlas n i) b (cutField t W) (cutField t W) y| ≤ C * (A ^ 2 * (4 * P)) := by
      refine hv2.trans ?_
      rw [← sq]
      refine mul_le_mul_of_nonneg_left (hJ2.trans ?_) hC0
      exact mul_le_mul_of_nonneg_left hP2 (by positivity)
    have hfin : C * (A ^ 2 * (4 * P)) ≤ M * P := by
      have hP0 : 0 ≤ P := by positivity
      have k1 : 0 ≤ C * A ^ 2 * P := by positivity
      have k2 : 0 ≤ C * A * P := by positivity
      have k3 : 0 ≤ C ^ 2 * D' * A ^ 2 * P := by positivity
      simp only [M]; linear_combination 4 * k1 + 4 * k2 + 8 * k3
    calc _ ≤ 1 * |vmix (ballAtlas n i) b (cutField t W) (cutField t W) y| :=
          mul_le_mul_of_nonneg_right hwt (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; linarith
  · rw [abs_mul]
    have e1 : |vdot (ballAtlas n i) b (cutField t W) y| ≤ C * (A * (4 * P)) := by
      refine hv1.trans ?_
      refine mul_le_mul_of_nonneg_left (hJ.trans ?_) hC0
      exact mul_le_mul_of_nonneg_left hP1 hA0
    have hfin : C * (A * (4 * P)) ≤ M * P := by
      have hP0 : 0 ≤ P := by positivity
      have k1 : 0 ≤ C * A ^ 2 * P := by positivity
      have k2 : 0 ≤ C * A * P := by positivity
      have k3 : 0 ≤ C ^ 2 * D' * A ^ 2 * P := by positivity
      simp only [M]; linear_combination 8 * k1 + 8 * k3
    calc _ ≤ 1 * |vdot (ballAtlas n i) b (cutField t W) y| :=
          mul_le_mul_of_nonneg_right hwt (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; linarith

/-- **R4a: the cut-off limit.** On the unit Pansu sphere (`n ≥ 2`, any partition of unity on
`ballAtlas n`, any basis), for a smooth field `W`:
`Hess_h(χ_t W, χ_t W) → Hess_h(W, W)` and `δV[χ_t W] → δV[W]` as `t → 0⁺`. -/
theorem tendsto_cut (hn : 2 ≤ n) (hD : IsDefFun (StableRigidity.pansuBall n) ρ O)
    (σ : HPerimeterData (frontier (StableRigidity.pansuBall n)) (ballAtlas n))
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ (EuclideanSpace ℂ (Fin n)))
    {W : StableRigidity.Heis n → StableRigidity.Heis n} (hW : ContDiff ℝ ∞ W) (h : ℝ) :
    Tendsto (fun t => σ.hessF b (unitN ρ) h (cutField t W) (cutField t W)) (𝓝[>] 0)
        (𝓝 (σ.hessF b (unitN ρ) h W W)) ∧
      Tendsto (fun t => σ.deltaV b (unitN ρ) (cutField t W)) (𝓝[>] 0)
        (𝓝 (σ.deltaV b (unitN ρ) W)) := by
  haveI : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by simp)
  have hU1 : ∀ t, ContDiff ℝ 1 (cutField t W) := fun t => (contDiff_cutField t hW).of_le (by simp)
  have hN := isUnitNormal_unitN hD (ballAtlas n)
  set μ := b.addHaar
  -- the three chart limits
  have key : ∀ i ∈ σ.s,
      Tendsto (fun t => ∫ y in (ballAtlas n i).U, σ.χ i ((ballAtlas n i).φ y) *
          hdensP (ballAtlas n i) b (cutField t W) (cutField t W) y ∂μ) (𝓝[>] 0)
        (𝓝 (∫ y in (ballAtlas n i).U, σ.χ i ((ballAtlas n i).φ y) *
          hdensP (ballAtlas n i) b W W y ∂μ)) ∧
      Tendsto (fun t => ∫ y in (ballAtlas n i).U,
          (σ.χ i ((ballAtlas n i).φ y) * orientC (ballAtlas n i) (unitN ρ) b y) *
          vmix (ballAtlas n i) b (cutField t W) (cutField t W) y ∂μ) (𝓝[>] 0)
        (𝓝 (∫ y in (ballAtlas n i).U,
          (σ.χ i ((ballAtlas n i).φ y) * orientC (ballAtlas n i) (unitN ρ) b y) *
          vmix (ballAtlas n i) b W W y ∂μ)) ∧
      Tendsto (fun t => ∫ y in (ballAtlas n i).U,
          (σ.χ i ((ballAtlas n i).φ y) * orientC (ballAtlas n i) (unitN ρ) b y) *
          vdot (ballAtlas n i) b (cutField t W) y ∂μ) (𝓝[>] 0)
        (𝓝 (∫ y in (ballAtlas n i).U,
          (σ.χ i ((ballAtlas n i).φ y) * orientC (ballAtlas n i) (unitN ρ) b y) *
          vdot (ballAtlas n i) b W y ∂μ)) := by
    intro i hi
    obtain ⟨K, hKc, hKU, hK0, M, hM0, hM⟩ := chart_bounds hD σ b hW1 hi
    have hKm := hKc.isClosed.measurableSet
    have hUm := (ballAtlas n i).isOpen.measurableSet
    set g : EuclideanSpace ℂ (Fin n) → ℝ := fun y => M * (1 + ‖((ballAtlas n i).φ y).1‖⁻¹ ^ 3)
    have hg : IntegrableOn g K μ :=
      ((integrableOn_const hKc.measure_lt_top.ne).add
        (integrableOn_inv_cube_chart hn μ i hKc hKU)).const_mul M
    have hχc : ContinuousOn (fun y => σ.χ i ((ballAtlas n i).φ y)) K :=
      ((σ.continuous i).comp_continuousOn (ballAtlas n i).contDiff.continuousOn).mono hKU
    have hwc : ContinuousOn (fun y => σ.χ i ((ballAtlas n i).φ y) *
        orientC (ballAtlas n i) (unitN ρ) b y) K :=
      ((((σ.continuous i).comp_continuousOn (ballAtlas n i).contDiff.continuousOn).mul
        (continuousOn_orientC (hN.chart i) b))).mono hKU
    -- almost every point of `K` is off the poles
    have hae : ∀ᵐ y ∂(μ.restrict K), y ∈ K ∧ ((ballAtlas n i).φ y).1 ≠ 0 := by
      have h0 : ∀ᵐ y ∂(μ.restrict K), y ≠ 0 := by
        refine ae_restrict_of_ae ?_
        rw [ae_iff]; simp only [ne_eq, not_not, setOf_eq_eq_singleton]; exact measure_singleton 0
      filter_upwards [ae_restrict_mem hKm, h0] with y hy hy0
      exact ⟨hy, fun hz => hy0 (ballAtlas_fst_eq_zero (hKU hy) hz)⟩
    have hgerm : ∀ y ∈ K, ((ballAtlas n i).φ y).1 ≠ 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
        cutField t W ∘ (ballAtlas n i).φ =ᶠ[𝓝 y] W ∘ (ballAtlas n i).φ :=
      fun y hy hz => eventually_cutField_comp (hKU hy) hz
    refine ⟨?_, ?_, ?_⟩
    · refine tendsto_setIntegral_compact hKm hUm hKU (fun t y hy hyK => by rw [hK0 y hy hyK, zero_mul])
        (fun y hy hyK => by rw [hK0 y hy hyK, zero_mul])
        (fun t _ => (hχc.aestronglyMeasurable hKm).mul
          (aestronglyMeasurable_hdensP b hKm hKU _ (hU1 t) (hU1 t))) hg
        (fun t ht => ?_) ?_
      · filter_upwards [hae] with y hy
        rw [Real.norm_eq_abs]; exact (hM t ht y hy.1 hy.2).1
      · filter_upwards [hae] with y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hgerm y hy.1 hy.2] with t ht
        simp only [hdensP, gdot, gmix, gB_congr b ht]
    · refine tendsto_setIntegral_compact hKm hUm hKU
        (fun t y hy hyK => by rw [hK0 y hy hyK, zero_mul, zero_mul])
        (fun y hy hyK => by rw [hK0 y hy hyK, zero_mul, zero_mul])
        (fun t _ => (hwc.aestronglyMeasurable hKm).mul
          (((continuousOn_vmix (ch := ballAtlas n i) b (hU1 t) (hU1 t)).mono hKU).aestronglyMeasurable
            hKm)) hg
        (fun t ht => ?_) ?_
      · filter_upwards [hae] with y hy
        rw [Real.norm_eq_abs]; exact (hM t ht y hy.1 hy.2).2.1
      · filter_upwards [hae] with y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hgerm y hy.1 hy.2] with t ht
        have e1 : cutField t W ((ballAtlas n i).φ y) = W ((ballAtlas n i).φ y) := ht.eq_of_nhds
        simp only [vmix, vB_congr b ht, e1]
    · refine tendsto_setIntegral_compact hKm hUm hKU
        (fun t y hy hyK => by rw [hK0 y hy hyK, zero_mul, zero_mul])
        (fun y hy hyK => by rw [hK0 y hy hyK, zero_mul, zero_mul])
        (fun t _ => (hwc.aestronglyMeasurable hKm).mul
          (((continuousOn_vdot (ch := ballAtlas n i) b (hU1 t)).mono hKU).aestronglyMeasurable
            hKm)) hg
        (fun t ht => ?_) ?_
      · filter_upwards [hae] with y hy
        rw [Real.norm_eq_abs]; exact (hM t ht y hy.1 hy.2).2.2
      · filter_upwards [hae] with y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hgerm y hy.1 hy.2] with t ht
        have e1 : cutField t W ((ballAtlas n i).φ y) = W ((ballAtlas n i).φ y) := ht.eq_of_nhds
        simp only [vdot, vB_congr b ht, e1]
  refine ⟨?_, ?_⟩
  · simp only [HPerimeterData.hessF, HPerimeterData.hessP, HPerimeterData.hessV]
    exact (tendsto_finset_sum _ fun i hi => (key i hi).1).sub
      ((tendsto_finset_sum _ fun i hi => (key i hi).2.1).const_mul h)
  · have e : ∀ t, σ.deltaV b (unitN ρ) (cutField t W) = ∑ i ∈ σ.s, ∫ y in (ballAtlas n i).U,
        (σ.χ i ((ballAtlas n i).φ y) * orientC (ballAtlas n i) (unitN ρ) b y) *
          vdot (ballAtlas n i) b (cutField t W) y ∂μ := fun t => σ.deltaV_eq' hN (hU1 t)
    simp_rw [e]
    rw [σ.deltaV_eq' hN hW1]
    exact tendsto_finset_sum _ fun i hi => (key i hi).2.2

end Limit

end MB

end PansuC2
