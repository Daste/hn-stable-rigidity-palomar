/-
(V2) for two-parameter affine families: for `C²` fields `U`, `W` (`n ≥ 2`), the mixed second derivative
`∂_r∂_s|₀ 𝓕_h((Id + rU + sW)Ω)` (`affHess`) exists and equals `Hess_h(U,W)` (`hessF`).

Abstract part: differentiation under the integral sign of `∫_K w |G_s|` (first derivative where the zero
set of `G_{s₀}` is null; Lipschitz form of dominated convergence) and of `∫_K w ⟨G_r, H_r⟩/|G_r|`
(at `r = 0`, given `|G_0|^{-1} ∈ L¹(K)` and the sublevel bound `|K ∩ {|G_0| < τ}| ≤ Cτⁿ`, `n ≥ 2`; the same
argument as `hasDerivAt_chart_Pc_deriv`, now with a second family `H`).
-/
module

public import PansuC2.ChartStationary

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

/-! ### Abstract differentiation lemmas -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

lemma hasDerivAt_norm_of_ne {f : ℝ → V} {f' : V} {s : ℝ} (hf : HasDerivAt f f' s)
    (h0 : f s ≠ 0) : HasDerivAt (fun s => ‖f s‖) (rip (f s) f' / ‖f s‖) s := by
  have hsq : HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * rip (f s) f') s := by
    have := hf.norm_sq
    simpa [rip_eq_real_inner] using this
  have hpos : ‖f s‖ ^ 2 ≠ 0 := by positivity
  have := hsq.sqrt hpos
  have e : (fun s => Real.sqrt (‖f s‖ ^ 2)) = fun s => ‖f s‖ := by
    funext s; exact Real.sqrt_sq (norm_nonneg _)
  rw [e] at this
  convert this using 1
  rw [Real.sqrt_sq (norm_nonneg _)]
  field_simp

/-- First derivative of `s ↦ ∫_K w |G_s|` at `s₀`, when `{G_{s₀} = 0}` is null in `K`. -/
theorem hasDerivAt_integral_weight_norm {K : Set E} (hK : IsCompact K) {w : E → ℝ}
    (hw : ContinuousOn w K) (hw0 : ∀ y, 0 ≤ w y) {G G' : ℝ → E → V} {s₀ : ℝ}
    (hG : ∀ s y, HasDerivAt (fun s => G s y) (G' s y) s)
    (hGc : ∀ s, ContinuousOn (G s) K)
    (hG'c : ContinuousOn (fun q : ℝ × E => G' q.1 q.2) (Metric.closedBall s₀ 1 ×ˢ K))
    (hnull : ∀ᵐ y ∂(μ.restrict K), G s₀ y ≠ 0) :
    HasDerivAt (fun s => ∫ y in K, w y * ‖G s y‖ ∂μ)
      (∫ y in K, w y * (rip (G s₀ y) (G' s₀ y) / ‖G s₀ y‖) ∂μ) s₀ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hcomp : IsCompact (Metric.closedBall s₀ 1 ×ˢ K) := (isCompact_closedBall s₀ 1).prod hK
  have hcont : ContinuousOn (fun q : ℝ × E => w q.2 * ‖G' q.1 q.2‖)
      (Metric.closedBall s₀ 1 ×ˢ K) := (hw.comp continuousOn_snd fun q hq => hq.2).mul hG'c.norm
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
  haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hG's : ContinuousOn (G' s₀) K := by
    have := hG'c.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
      (⟨Metric.mem_closedBall_self zero_le_one, hy⟩ : (s₀, y) ∈ Metric.closedBall s₀ 1 ×ˢ K)
    exact this
  have hball : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ one_pos
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ.restrict K)
    (bound := fun _ => C) (F' := fun y => w y * (rip (G s₀ y) (G' s₀ y) / ‖G s₀ y‖)) hball ?_ ?_ ?_
    ?_ (integrable_const C) ?_).2
  · exact Eventually.of_forall fun s => (hw.mul (hGc s).norm).aestronglyMeasurable hKm
  · exact (hw.mul (hGc s₀).norm).integrableOn_compact hK
  · have hnum : ContinuousOn (fun y => rip (G s₀ y) (G' s₀ y)) K :=
      ContinuousOn.rip_left (hGc s₀) hG's
    refine (hw.aestronglyMeasurable hKm).mul ?_
    exact ((hnum.aestronglyMeasurable hKm).aemeasurable.div
      ((hGc s₀).norm.aestronglyMeasurable hKm).aemeasurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hKm] with y hyK
    have hL : LipschitzOnWith (Real.nnabs C) (fun s => w y • G s y) (Metric.ball s₀ 1) := by
      refine (convex_ball s₀ 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := fun s => w y • G' s y)
        (fun s _ => ((hG s y).const_smul (w y)).hasDerivWithinAt) ?_
      intro s hs
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs]
      have := hC (s, y) ⟨Metric.ball_subset_closedBall hs, hyK⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 _) (norm_nonneg _))] at this
      exact this.trans (le_abs_self C)
    have h1 : LipschitzOnWith (1 * Real.nnabs C) (norm ∘ fun s => w y • G s y)
        (Metric.ball s₀ 1) := LipschitzWith.comp_lipschitzOnWith lipschitzWith_one_norm hL
    rw [one_mul] at h1
    have e : (fun s => w y * ‖G s y‖) = (norm ∘ fun s => w y • G s y) := by
      funext s
      simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
    rw [e]; exact h1
  · filter_upwards [hnull] with y hy
    exact (hasDerivAt_norm_of_ne (hG s₀ y) hy).const_mul _

/-- The derivative density of `⟨G_r, H_r⟩/|G_r|`. -/
def ripDivDeriv (G G' H H' : V) : ℝ :=
  (rip G' H + rip G H') / ‖G‖ - rip G G' * rip G H / ‖G‖ ^ 3

lemma hasDerivAt_rip_div_norm {f g : ℝ → V} {f' g' : V} {s : ℝ} (hf : HasDerivAt f f' s)
    (hg : HasDerivAt g g' s) (h0 : f s ≠ 0) :
    HasDerivAt (fun s => rip (f s) (g s) / ‖f s‖) (ripDivDeriv (f s) f' (g s) g') s := by
  have hnum := hasDerivAt_rip hf hg
  have hden := hasDerivAt_norm_of_ne hf h0
  have hpos : ‖f s‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  refine (hnum.div hden hpos).congr_deriv ?_
  unfold ripDivDeriv
  field_simp
  ring

lemma abs_rip_div_norm_le (G H : V) : |rip G H / ‖G‖| ≤ ‖H‖ := by
  rcases eq_or_ne G 0 with h | h
  · simp [h]
  have hp : 0 < ‖G‖ := norm_pos_iff.mpr h
  rw [abs_div, abs_norm, div_le_iff₀ hp]
  have := abs_rip_le G H
  linarith

lemma abs_ripDivDeriv_le (G G' H H' : V) :
    |ripDivDeriv G G' H H'| ≤ ‖H'‖ + 2 * (‖G'‖ * ‖H‖) / ‖G‖ := by
  rcases eq_or_ne G 0 with h | h
  · simp [ripDivDeriv, h]
  have hp : 0 < ‖G‖ := norm_pos_iff.mpr h
  have c1 := abs_rip_le G' H
  have c2 := abs_rip_le G H'
  have c3 := abs_rip_le G G'
  have c4 := abs_rip_le G H
  have e : ripDivDeriv G G' H H' = rip G' H / ‖G‖ + rip G H' / ‖G‖ - rip G G' * rip G H / ‖G‖ ^ 3 := by
    unfold ripDivDeriv; ring
  rw [e]
  have h1 : |rip G H' / ‖G‖| ≤ ‖H'‖ := by
    rw [abs_div, abs_norm, div_le_iff₀ hp]; linarith
  have h2 : |rip G' H / ‖G‖| ≤ ‖G'‖ * ‖H‖ / ‖G‖ := by
    rw [abs_div, abs_norm]; exact div_le_div_of_nonneg_right c1 hp.le
  have h3 : |rip G G' * rip G H / ‖G‖ ^ 3| ≤ ‖G'‖ * ‖H‖ / ‖G‖ := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hp 3), div_le_div_iff₀ (pow_pos hp 3) hp]
    have := mul_le_mul c3 c4 (abs_nonneg _) (by positivity)
    nlinarith [norm_nonneg G', norm_nonneg H]
  have : 2 * (‖G'‖ * ‖H‖) / ‖G‖ = ‖G'‖ * ‖H‖ / ‖G‖ + ‖G'‖ * ‖H‖ / ‖G‖ := by ring
  rw [this]
  calc |rip G' H / ‖G‖ + rip G H' / ‖G‖ - rip G G' * rip G H / ‖G‖ ^ 3|
      ≤ |rip G' H / ‖G‖| + |rip G H' / ‖G‖| + |rip G G' * rip G H / ‖G‖ ^ 3| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by linarith

/-- The slope bound: where `|G_0| ≥ 2M|t|`, `|f_t − f_0| ≤ (M₂ + 4M²/|G_0|)|t|` for
`f_t = ⟨G_t, H_t⟩/|G_t|` (`M` bounds `|∂G|`, `|H|`; `M₂` bounds `|∂H|` on `[−1, 1]`). -/
lemma abs_ripDiv_sub_le {G G' H H' : ℝ → V} (hG : ∀ s, HasDerivAt G (G' s) s)
    (hH : ∀ s, HasDerivAt H (H' s) s) {M M₂ : ℝ}
    (hM : ∀ σ ∈ Icc (-1 : ℝ) 1, ‖G' σ‖ ≤ M ∧ ‖H σ‖ ≤ M)
    (hM₂ : ∀ σ ∈ Icc (-1 : ℝ) 1, ‖H' σ‖ ≤ M₂) {t : ℝ} (ht : |t| ≤ 1)
    (hL : 2 * M * |t| ≤ ‖G 0‖) (h0 : G 0 ≠ 0) :
    |rip (G t) (H t) / ‖G t‖ - rip (G 0) (H 0) / ‖G 0‖| ≤ (M₂ + 4 * M ^ 2 / ‖G 0‖) * |t| := by
  set g0 := ‖G 0‖
  have hg0 : 0 < g0 := norm_pos_iff.mpr h0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩).1
  have hI : uIcc 0 t ⊆ Icc (-1 : ℝ) 1 := by
    intro σ hσ
    rw [mem_uIcc] at hσ
    rw [abs_le] at ht
    constructor <;> rcases hσ with h | h <;> linarith [h.1, h.2]
  have hσs : ∀ σ ∈ uIcc 0 t, |σ| ≤ |t| := by
    intro σ hσ
    rw [mem_uIcc] at hσ
    rcases hσ with h | h
    · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
    · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]
  have hGb : ∀ σ ∈ uIcc 0 t, g0 / 2 ≤ ‖G σ‖ := by
    intro σ hσ
    have hmv := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G) (f' := G') (fun x _ => (hG x).hasDerivWithinAt) (fun x hx => (hM x (hI hx)).1)
      left_mem_uIcc hσ
    simp only [sub_zero, Real.norm_eq_abs] at hmv
    have h1 : ‖G 0‖ - ‖G σ‖ ≤ M * |σ| := by
      have := norm_sub_norm_le (G 0) (G σ)
      rw [norm_sub_rev] at this
      linarith
    have h2 : M * |σ| ≤ M * |t| := mul_le_mul_of_nonneg_left (hσs σ hσ) hM0
    linarith
  have hne : ∀ σ ∈ uIcc 0 t, G σ ≠ 0 := fun σ hσ h => by
    have := hGb σ hσ; rw [h, norm_zero] at this; linarith
  have hbound : ∀ σ ∈ uIcc 0 t, ‖ripDivDeriv (G σ) (G' σ) (H σ) (H' σ)‖ ≤ M₂ + 4 * M ^ 2 / g0 := by
    intro σ hσ
    rw [Real.norm_eq_abs]
    refine (abs_ripDivDeriv_le _ _ _ _).trans ?_
    have h1 := hM₂ σ (hI hσ)
    obtain ⟨h2, h2'⟩ := hM σ (hI hσ)
    have h3 := hGb σ hσ
    have hpos : 0 < ‖G σ‖ := by linarith
    have h4 : 2 * (‖G' σ‖ * ‖H σ‖) / ‖G σ‖ ≤ 4 * M ^ 2 / g0 := by
      rw [div_le_div_iff₀ hpos hg0]
      have : ‖G' σ‖ * ‖H σ‖ ≤ M ^ 2 := by
        rw [sq]; exact mul_le_mul h2 h2' (norm_nonneg _) hM0
      nlinarith [norm_nonneg (G' σ), norm_nonneg (H σ)]
    linarith
  have hmv := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ => rip (G σ) (H σ) / ‖G σ‖)
    (f' := fun σ => ripDivDeriv (G σ) (G' σ) (H σ) (H' σ))
    (fun x hx => (hasDerivAt_rip_div_norm (hG x) (hH x) (hne x hx)).hasDerivWithinAt) hbound
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using hmv

/-- Derivative at `0` of `t ↦ ∫_K w ⟨G_t, H_t⟩/|G_t|` (the mixed second derivative of the perimeter in one
chart), given `|G_0|^{-1} ∈ L¹(K)` and `|K ∩ {|G_0| < r}| ≤ C rⁿ`, `n ≥ 2` (CKL-JS Corollary 2.2). -/
theorem hasDerivAt_integral_weight_ripDiv {K : Set E} (hK : IsCompact K) {w : E → ℝ}
    (hw : ContinuousOn w K) {G G' H H' : ℝ → E → V}
    (hG : ∀ s y, HasDerivAt (fun s => G s y) (G' s y) s)
    (hH : ∀ s y, HasDerivAt (fun s => H s y) (H' s y) s)
    (hGc : ∀ s, ContinuousOn (G s) K) (hHc : ∀ s, ContinuousOn (H s) K)
    {M M₂ : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y ∈ K, ∀ σ ∈ Icc (-1 : ℝ) 1, ‖G' σ y‖ ≤ M ∧ ‖H σ y‖ ≤ M)
    (hM₂ : ∀ y ∈ K, ∀ σ ∈ Icc (-1 : ℝ) 1, ‖H' σ y‖ ≤ M₂)
    (hnull : ∀ᵐ y ∂(μ.restrict K), G 0 y ≠ 0) (hinv : IntegrableOn (fun y => ‖G 0 y‖⁻¹) K μ)
    {n : ℕ} (hn : 2 ≤ n) {r₀ : ℝ} (hr₀ : 0 < r₀) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hsub : ∀ r, 0 < r → r < r₀ → μ (K ∩ {y | ‖G 0 y‖ < r}) ≤ C * ENNReal.ofReal (r ^ n)) :
    HasDerivAt (fun t => ∫ y in K, w y * (rip (G t y) (H t y) / ‖G t y‖) ∂μ)
      (∫ y in K, w y * ripDivDeriv (G 0 y) (G' 0 y) (H 0 y) (H' 0 y) ∂μ) 0 := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨Cχ0, hCχ0⟩ := hK.exists_bound_of_continuousOn hw
  set Cχ := max Cχ0 0
  have hCχ' : 0 ≤ Cχ := le_max_right _ _
  have hCχy : ∀ y ∈ K, |w y| ≤ Cχ := fun y hy =>
    (by simpa using hCχ0 y hy : |w y| ≤ Cχ0).trans (le_max_left _ _)
  set L := 2 * M + 1
  have hL : 0 < L := by positivity
  haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  set f : ℝ → E → ℝ := fun t y => rip (G t y) (H t y) / ‖G t y‖
  have hfm : ∀ t, AEStronglyMeasurable (f t) (μ.restrict K) := fun t => by
    have hnum : ContinuousOn (fun y => rip (G t y) (H t y)) K :=
      ContinuousOn.rip_left (hGc t) (hHc t)
    exact ((hnum.aestronglyMeasurable hKm).aemeasurable.div
      (((hGc t).norm).aestronglyMeasurable hKm).aemeasurable).aestronglyMeasurable
  have hint : ∀ t, |t| ≤ 1 → IntegrableOn (fun y => w y * f t y) K μ := by
    intro t ht
    refine Integrable.mono' (integrable_const (Cχ * M)) ((hw.aestronglyMeasurable hKm).mul (hfm t)) ?_
    filter_upwards [ae_restrict_mem hKm] with y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hCχy y hy) ((abs_rip_div_norm_le _ _).trans
      (hM y hy t (abs_le.mp ht)).2) (abs_nonneg _) hCχ'
  set q : ℝ → E → ℝ := fun t y => t⁻¹ * (w y * f t y - w y * f 0 y)
  have hqint : ∀ t, |t| ≤ 1 → IntegrableOn (q t) K μ := fun t ht =>
    ((hint t ht).sub (hint 0 (by simp))).const_mul t⁻¹
  have hIccn : Icc (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ∫ y in K, q t y ∂μ = t⁻¹ • ((fun s => ∫ y in K, w y * f s y ∂μ) (0 + t) -
        (fun s => ∫ y in K, w y * f s y ∂μ) 0) := by
    filter_upwards [hIccn] with t ht
    simp only [zero_add, smul_eq_mul, q]
    rw [← integral_sub (hint t (abs_le.mpr ht)) (hint 0 (by simp)), ← integral_const_mul]
  refine Tendsto.congr' hslope ?_
  set A : ℝ → Set E := fun t => K ∩ {y | L * |t| ≤ ‖G 0 y‖}
  have hG0c : ContinuousOn (fun y => ‖G 0 y‖) K := (hGc 0).norm
  have hAm : ∀ t, MeasurableSet (A t) := fun t =>
    (hG0c.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici).measurableSet
  have hAK : ∀ t, A t ⊆ K := fun t => inter_subset_left
  have hsplit : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∫ y in K, (A t).indicator (q t) y ∂μ +
      ∫ y in K \ A t, q t y ∂μ = ∫ y in K, q t y ∂μ := by
    filter_upwards [hIccn] with t ht
    rw [integral_indicator (hAm t), Measure.restrict_restrict (hAm t),
      inter_eq_left.mpr (hAK t)]
    have := integral_inter_add_sdiff (hAm t) (hqint t (abs_le.mpr ht))
    rwa [inter_eq_right.mpr (hAK t)] at this
  refine Tendsto.congr' hsplit ?_
  rw [← add_zero (∫ y in K, w y * ripDivDeriv (G 0 y) (G' 0 y) (H 0 y) (H' 0 y) ∂μ)]
  refine Tendsto.add ?_ ?_
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun y => Cχ * (M₂ + 4 * M ^ 2 * ‖G 0 y‖⁻¹)) ?_ ?_ ?_ ?_
    · filter_upwards [hIccn] with t ht
      exact (((hint t (abs_le.mpr ht)).sub (hint 0 (by simp))).const_mul
        t⁻¹).aestronglyMeasurable.indicator (hAm t)
    · filter_upwards [hIccn, self_mem_nhdsWithin] with t ht ht0
      filter_upwards [ae_restrict_mem hKm, hnull] with y hyK hy
      by_cases hyA : y ∈ A t
      · rw [indicator_of_mem hyA, Real.norm_eq_abs]
        have h1 := abs_ripDiv_sub_le (G := fun s => G s y) (G' := fun s => G' s y)
          (H := fun s => H s y) (H' := fun s => H' s y) (fun s => hG s y) (fun s => hH s y)
          (hM y hyK) (hM₂ y hyK) (abs_le.mpr ht)
          (by have := hyA.2; simp only [mem_ofPred_eq] at this; nlinarith [abs_nonneg t]) hy
        have ht0' : 0 < |t| := abs_pos.mpr ht0
        simp only [q]
        rw [← mul_sub, abs_mul, abs_mul, abs_inv]
        calc |t|⁻¹ * (|w y| * |f t y - f 0 y|)
            ≤ |t|⁻¹ * (Cχ * ((M₂ + 4 * M ^ 2 / ‖G 0 y‖) * |t|)) := by
              gcongr
              exact hCχy y hyK
          _ = Cχ * (M₂ + 4 * M ^ 2 * ‖G 0 y‖⁻¹) := by
              field_simp
      · rw [indicator_of_notMem hyA, norm_zero]
        have := norm_nonneg (G 0 y)
        have hM2 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ y hyK 0 ⟨by norm_num, by norm_num⟩)
        positivity
    · refine Integrable.const_mul ?_ _
      exact (integrable_const M₂).add (hinv.const_mul _)
    · filter_upwards [ae_restrict_mem hKm, hnull] with y hyK hy
      have hd := ((hasDerivAt_rip_div_norm (hG 0 y) (hH 0 y) hy).const_mul (w y)).tendsto_slope_zero
      have hpos : 0 < ‖G 0 y‖ := norm_pos_iff.mpr hy
      have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), y ∈ A t := by
        have : ∀ᶠ t in 𝓝 (0 : ℝ), L * |t| < ‖G 0 y‖ := by
          have hc : Continuous fun t : ℝ => L * |t| := continuous_const.mul continuous_abs
          exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hpos))
        filter_upwards [nhdsWithin_le_nhds this] with t ht
        exact ⟨hyK, le_of_lt ht⟩
      refine Tendsto.congr' ?_ hd
      filter_upwards [hev] with t ht
      rw [indicator_of_mem ht]
      simp only [q, f, zero_add, smul_eq_mul]
  · have hr : Metric.ball (0 : ℝ) (r₀ / L) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (div_pos hr₀ hL)
    refine squeeze_zero_norm' (a := fun t => Cχ * (2 * M) * C.toReal * L ^ n * |t| ^ (n - 1)) ?_ ?_
    · filter_upwards [hIccn, self_mem_nhdsWithin, nhdsWithin_le_nhds hr] with t ht ht0 htr
      have ht0' : 0 < |t| := abs_pos.mpr ht0
      have hLt : L * |t| < r₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ hL] at htr; linarith
      have hset : K \ A t ⊆ K ∩ {y | ‖G 0 y‖ < L * |t|} := by
        rintro y ⟨hyK, hyA⟩
        refine ⟨hyK, ?_⟩
        show ‖G 0 y‖ < L * |t|
        by_contra hc
        exact hyA ⟨hyK, (not_lt.mp hc : L * |t| ≤ ‖G 0 y‖)⟩
      have hmeas : μ (K \ A t) ≤ C * ENNReal.ofReal ((L * |t|) ^ n) :=
        (measure_mono hset).trans (hsub _ (by positivity) hLt)
      have hfin : μ (K \ A t) < ⊤ := (measure_mono sdiff_subset).trans_lt hK.measure_lt_top
      have hqb : ∀ y ∈ K \ A t, ‖q t y‖ ≤ |t|⁻¹ * (Cχ * (2 * M)) := by
        intro y hy
        simp only [q, Real.norm_eq_abs]
        rw [← mul_sub, abs_mul, abs_mul, abs_inv]
        gcongr
        · exact hCχy y hy.1
        · calc |f t y - f 0 y| ≤ |f t y| + |f 0 y| := abs_sub _ _
            _ ≤ M + M := add_le_add ((abs_rip_div_norm_le _ _).trans
                  (hM y hy.1 t (abs_le.mp (abs_le.mpr ht))).2)
                ((abs_rip_div_norm_le _ _).trans (hM y hy.1 0 (by norm_num)).2)
            _ = 2 * M := by ring
      have h1 := norm_setIntegral_le_of_norm_le_const hfin hqb
      refine h1.trans ?_
      have h2 : μ.real (K \ A t) ≤ C.toReal * (L * |t|) ^ n := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hmeas
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
      have hn1 : n = (n - 1) + 1 := by omega
      calc |t|⁻¹ * (Cχ * (2 * M)) * μ.real (K \ A t)
          ≤ |t|⁻¹ * (Cχ * (2 * M)) * (C.toReal * (L * |t|) ^ n) := by gcongr
        _ = Cχ * (2 * M) * C.toReal * L ^ n * |t| ^ (n - 1) := by
            have e1 : (L * |t|) ^ n = L ^ n * |t| ^ (n - 1) * |t| := by
              rw [mul_pow, mul_assoc, ← pow_succ, ← hn1]
            rw [e1]
            field_simp
    · have hc : Continuous fun t : ℝ => Cχ * (2 * M) * C.toReal * L ^ n * |t| ^ (n - 1) := by
        fun_prop
      have := hc.tendsto (0 : ℝ)
      have hz : (0 : ℝ) ^ (n - 1) = 0 := zero_pow (by omega)
      simp only [abs_zero, hz, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds

end Abstract

/-! ### The two-parameter family in one chart -/

section TwoParam

variable [FiniteDimensional ℂ V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set (V × ℝ)} (ch : C2Chart E S) (U W : V × ℝ → V × ℝ)
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

local notation "𝔪" => Module.finrank ℝ V

/-- The cofactor vector of `(Id + rU + sW)∘φ`. -/
def gdens2 (r s : ℝ) (y : E) : V :=
  ∑ a, (-detP (gA ch b a y + r • gB ch U b a y + s • gB ch W b a y)) • eV a

/-- Its `s`-derivative. -/
def gdens2s (r s : ℝ) (y : E) : V :=
  ∑ a, (-(fderiv ℝ detP (gA ch b a y + r • gB ch U b a y + s • gB ch W b a y)
    (gB ch W b a y))) • eV a

/-- The `r`-derivative of `gdens2s r 0`. -/
def gmixr (r : ℝ) (y : E) : V :=
  ∑ a, (-(fderiv ℝ (fderiv ℝ detP) (gA ch b a y + r • gB ch U b a y) (gB ch U b a y)
    (gB ch W b a y))) • eV a

/-- The volume density of `(Id + rU + sW)∘φ`. -/
def vdens2 (r s : ℝ) (y : E) : ℝ :=
  ((ch.φ y).2 + r * (U (ch.φ y)).2 + s * (W (ch.φ y)).2) *
    detP (vA ch b y + r • vB ch U b y + s • vB ch W b y)

/-- Its `s`-derivative. -/
def vdens2s (r s : ℝ) (y : E) : ℝ :=
  (W (ch.φ y)).2 * detP (vA ch b y + r • vB ch U b y + s • vB ch W b y) +
    ((ch.φ y).2 + r * (U (ch.φ y)).2 + s * (W (ch.φ y)).2) *
      fderiv ℝ detP (vA ch b y + r • vB ch U b y + s • vB ch W b y) (vB ch W b y)

/-- The `r`-derivative of `vdens2s r 0`. -/
def vmixr (r : ℝ) (y : E) : ℝ :=
  (U (ch.φ y)).2 * fderiv ℝ detP (vA ch b y + r • vB ch U b y) (vB ch W b y) +
    (W (ch.φ y)).2 * fderiv ℝ detP (vA ch b y + r • vB ch U b y) (vB ch U b y) +
    ((ch.φ y).2 + r * (U (ch.φ y)).2) *
      fderiv ℝ (fderiv ℝ detP) (vA ch b y + r • vB ch U b y) (vB ch U b y) (vB ch W b y)

variable {ch U W}

lemma affFam2_eq (r s : ℝ) : HPerimeterData.affFam2 U W r s = affFam (r • U + s • W) 1 := by
  funext p; simp [HPerimeterData.affFam2, affFam, add_assoc]

lemma cofG_affFam2 (hU : Differentiable ℝ U) (hW : Differentiable ℝ W) {y : E} (hy : y ∈ ch.U)
    (r s : ℝ) : cofG b (HPerimeterData.affFam2 U W r s ∘ ch.φ) y = gdens2 ch U W b r s y := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hUφ : DifferentiableAt ℝ (U ∘ ch.φ) y := (hU _).comp y hφ
  have hWφ : DifferentiableAt ℝ (W ∘ ch.φ) y := (hW _).comp y hφ
  have hd : Differentiable ℝ (r • U + s • W) := (hU.const_smul r).add (hW.const_smul s)
  rw [affFam2_eq, cofG_affFam b hd hy 1]
  have hrU : DifferentiableAt ℝ ((r • U) ∘ ch.φ) y := hUφ.const_smul r
  have hsW : DifferentiableAt ℝ ((s • W) ∘ ch.φ) y := hWφ.const_smul s
  simp only [gdens, gdens2, one_smul, gB_add hrU hsW, gB_smul hUφ, gB_smul hWφ, add_assoc]

lemma cofV_affFam2 (hU : Differentiable ℝ U) (hW : Differentiable ℝ W) {y : E} (hy : y ∈ ch.U)
    (r s : ℝ) : cofV b (HPerimeterData.affFam2 U W r s ∘ ch.φ) y = vdens2 ch U W b r s y := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hUφ : DifferentiableAt ℝ (U ∘ ch.φ) y := (hU _).comp y hφ
  have hWφ : DifferentiableAt ℝ (W ∘ ch.φ) y := (hW _).comp y hφ
  have hd : Differentiable ℝ (r • U + s • W) := (hU.const_smul r).add (hW.const_smul s)
  rw [affFam2_eq, cofV_affFam b hd hy 1]
  have hrU : DifferentiableAt ℝ ((r • U) ∘ ch.φ) y := hUφ.const_smul r
  have hsW : DifferentiableAt ℝ ((s • W) ∘ ch.φ) y := hWφ.const_smul s
  simp only [vdens, vdens2, one_smul, one_mul, vB_add hrU hsW, vB_smul hUφ, vB_smul hWφ,
    Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_assoc]

lemma hasDerivAt_gdens2 (r s : ℝ) (y : E) :
    HasDerivAt (fun s => gdens2 ch U W b r s y) (gdens2s ch U W b r s y) s := by
  unfold gdens2 gdens2s
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hlin : HasDerivAt (fun s : ℝ => gA ch b a y + r • gB ch U b a y + s • gB ch W b a y)
      (gB ch W b a y) s := by
    simpa using ((hasDerivAt_id s).smul_const (gB ch W b a y)).const_add
      (gA ch b a y + r • gB ch U b a y)
  exact ((((contDiff_detP (n := 1)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s
    hlin).neg).smul_const (eV a)

lemma hasDerivAt_gdens2s_zero (r : ℝ) (y : E) :
    HasDerivAt (fun r => gdens2s ch U W b r 0 y) (gmixr ch U W b r y) r := by
  unfold gdens2s gmixr
  simp only [zero_smul, add_zero]
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hlin : HasDerivAt (fun r : ℝ => gA ch b a y + r • gB ch U b a y) (gB ch U b a y) r := by
    simpa using ((hasDerivAt_id r).smul_const (gB ch U b a y)).const_add (gA ch b a y)
  have hD : Differentiable ℝ (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 := ((hD _).hasFDerivAt.comp_hasDerivAt r hlin).clm_apply
    (hasDerivAt_const r (gB ch W b a y))
  simp only [map_zero, add_zero] at h2
  exact h2.neg.smul_const (eV a)

lemma gdens2_zero_right (r : ℝ) (y : E) : gdens2 ch U W b r 0 y = gdens ch U b r y := by
  simp [gdens2, gdens]

lemma hasDerivAt_vdens2 (r s : ℝ) (y : E) :
    HasDerivAt (fun s => vdens2 ch U W b r s y) (vdens2s ch U W b r s y) s := by
  have h1 : HasDerivAt (fun s => (ch.φ y).2 + r * (U (ch.φ y)).2 + s * (W (ch.φ y)).2)
      (W (ch.φ y)).2 s := by
    simpa using ((hasDerivAt_id s).mul_const (W (ch.φ y)).2).const_add
      ((ch.φ y).2 + r * (U (ch.φ y)).2)
  have hlin : HasDerivAt (fun s : ℝ => vA ch b y + r • vB ch U b y + s • vB ch W b y)
      (vB ch W b y) s := by
    simpa using ((hasDerivAt_id s).smul_const (vB ch W b y)).const_add
      (vA ch b y + r • vB ch U b y)
  have h2 := ((contDiff_detP (n := 1)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt
    s hlin
  exact (h1.mul h2).congr_deriv (by simp [vdens2s])

lemma hasDerivAt_vdens2s_zero (r : ℝ) (y : E) :
    HasDerivAt (fun r => vdens2s ch U W b r 0 y) (vmixr ch U W b r y) r := by
  unfold vdens2s vmixr
  simp only [zero_smul, add_zero, zero_mul]
  have h1 : HasDerivAt (fun r => (ch.φ y).2 + r * (U (ch.φ y)).2) (U (ch.φ y)).2 r := by
    simpa using ((hasDerivAt_id r).mul_const (U (ch.φ y)).2).const_add (ch.φ y).2
  have hlin : HasDerivAt (fun r : ℝ => vA ch b y + r • vB ch U b y) (vB ch U b y) r := by
    simpa using ((hasDerivAt_id r).smul_const (vB ch U b y)).const_add (vA ch b y)
  have hdet := ((contDiff_detP (n := 1)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt
    r hlin
  have hD : Differentiable ℝ (fderiv ℝ (detP (k := 𝔪))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDd := ((hD _).hasFDerivAt.comp_hasDerivAt r hlin).clm_apply
    (hasDerivAt_const r (vB ch W b y))
  simp only [map_zero, add_zero] at hDd
  have := (hdet.const_mul (W (ch.φ y)).2).add (h1.mul hDd)
  refine this.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-! #### Continuity -/

lemma continuousOn_mat2 (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β) (a : Fin 𝔪) :
    ContinuousOn (fun q : ℝ × E => gA ch b a q.2 + α q.1 • gB ch U b a q.2 + β q.1 • gB ch W b a q.2)
      (univ ×ˢ ch.U) := by
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  exact (((continuousOn_gA b a).comp h2 hmap).add
    ((hα.comp continuous_fst).continuousOn.smul ((continuousOn_gB b hU a).comp h2 hmap))).add
    ((hβ.comp continuous_fst).continuousOn.smul ((continuousOn_gB b hW a).comp h2 hmap))

lemma continuousOn_vmat2 (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β) :
    ContinuousOn (fun q : ℝ × E => vA ch b q.2 + α q.1 • vB ch U b q.2 + β q.1 • vB ch W b q.2)
      (univ ×ˢ ch.U) := by
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  exact (((continuousOn_vA b).comp h2 hmap).add
    ((hα.comp continuous_fst).continuousOn.smul ((continuousOn_vB b hU).comp h2 hmap))).add
    ((hβ.comp continuous_fst).continuousOn.smul ((continuousOn_vB b hW).comp h2 hmap))

lemma continuousOn_gdens2 (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) (r : ℝ) :
    ContinuousOn (fun q : ℝ × E => gdens2 ch U W b r q.1 q.2) (univ ×ˢ ch.U) :=
  continuousOn_finsetSum _ fun a _ =>
    ((contDiff_detP (n := 0)).continuous.comp_continuousOn
      (continuousOn_mat2 b hU hW continuous_const continuous_id a)).neg.smul continuousOn_const

lemma continuousOn_gdens2s (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) (r : ℝ) :
    ContinuousOn (fun q : ℝ × E => gdens2s ch U W b r q.1 q.2) (univ ×ˢ ch.U) := by
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  exact continuousOn_finsetSum _ fun a _ =>
    ((hD.comp_continuousOn (continuousOn_mat2 b hU hW continuous_const continuous_id a)).clm_apply
      ((continuousOn_gB b hW a).comp h2 hmap)).neg.smul continuousOn_const

lemma continuousOn_gdens2s_zero (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) :
    ContinuousOn (fun q : ℝ × E => gdens2s ch U W b q.1 0 q.2) (univ ×ˢ ch.U) := by
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  exact continuousOn_finsetSum _ fun a _ =>
    ((hD.comp_continuousOn (continuousOn_mat2 b hU hW continuous_id
      (continuous_const (y := (0 : ℝ))) a)).clm_apply
      ((continuousOn_gB b hW a).comp h2 hmap)).neg.smul continuousOn_const

lemma continuousOn_gmixr (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) :
    ContinuousOn (fun q : ℝ × E => gmixr ch U W b q.1 q.2) (univ ×ˢ ch.U) := by
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (detP (k := 𝔪 + 1)))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  have hM : ∀ a, ContinuousOn (fun q : ℝ × E => gA ch b a q.2 + q.1 • gB ch U b a q.2)
      (univ ×ˢ ch.U) := fun a =>
    ((continuousOn_gA b a).comp h2 hmap).add
      (continuousOn_fst.smul ((continuousOn_gB b hU a).comp h2 hmap))
  exact continuousOn_finsetSum _ fun a _ =>
    (((hDD.comp_continuousOn (hM a)).clm_apply ((continuousOn_gB b hU a).comp h2 hmap)).clm_apply
      ((continuousOn_gB b hW a).comp h2 hmap)).neg.smul continuousOn_const

lemma continuousOn_vdens2 (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) (r : ℝ) :
    ContinuousOn (fun q : ℝ × E => vdens2 ch U W b r q.1 q.2) (univ ×ˢ ch.U) := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  have hφ2 := hφ.comp h2 hmap
  have hU2 := (hU.continuous.comp_continuousOn hφ).comp h2 hmap
  have hW2 := (hW.continuous.comp_continuousOn hφ).comp h2 hmap
  exact ((hφ2.snd.add (continuousOn_const.mul hU2.snd)).add (continuousOn_fst.mul hW2.snd)).mul
    ((contDiff_detP (n := 0)).continuous.comp_continuousOn
      (continuousOn_vmat2 b hU hW continuous_const continuous_id))

lemma continuousOn_vdens2s (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) (r : ℝ) :
    ContinuousOn (fun q : ℝ × E => vdens2s ch U W b r q.1 q.2) (univ ×ˢ ch.U) := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  have hφ2 := hφ.comp h2 hmap
  have hU2 := (hU.continuous.comp_continuousOn hφ).comp h2 hmap
  have hW2 := (hW.continuous.comp_continuousOn hφ).comp h2 hmap
  have hM := continuousOn_vmat2 (ch := ch) b hU hW continuous_const (continuous_id (X := ℝ))
    (α := fun _ => r)
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  exact (hW2.snd.mul ((contDiff_detP (n := 0)).continuous.comp_continuousOn hM)).add
    (((hφ2.snd.add (continuousOn_const.mul hU2.snd)).add (continuousOn_fst.mul hW2.snd)).mul
      ((hD.comp_continuousOn hM).clm_apply ((continuousOn_vB b hW).comp h2 hmap)))

lemma continuousOn_vdens2s_zero (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) :
    ContinuousOn (fun q : ℝ × E => vdens2s ch U W b q.1 0 q.2) (univ ×ˢ ch.U) := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  have hφ2 := hφ.comp h2 hmap
  have hU2 := (hU.continuous.comp_continuousOn hφ).comp h2 hmap
  have hW2 := (hW.continuous.comp_continuousOn hφ).comp h2 hmap
  have hM := continuousOn_vmat2 (ch := ch) b hU hW (continuous_id (X := ℝ))
    (continuous_const (y := (0 : ℝ)))
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  exact (hW2.snd.mul ((contDiff_detP (n := 0)).continuous.comp_continuousOn hM)).add
    (((hφ2.snd.add (continuousOn_fst.mul hU2.snd)).add (continuousOn_const.mul hW2.snd)).mul
      ((hD.comp_continuousOn hM).clm_apply ((continuousOn_vB b hW).comp h2 hmap)))

lemma continuousOn_vmixr (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) :
    ContinuousOn (fun q : ℝ × E => vmixr ch U W b q.1 q.2) (univ ×ˢ ch.U) := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  have hφ2 := hφ.comp h2 hmap
  have hU2 := (hU.continuous.comp_continuousOn hφ).comp h2 hmap
  have hW2 := (hW.continuous.comp_continuousOn hφ).comp h2 hmap
  have hM : ContinuousOn (fun q : ℝ × E => vA ch b q.2 + q.1 • vB ch U b q.2) (univ ×ˢ ch.U) :=
    ((continuousOn_vA b).comp h2 hmap).add
      (continuousOn_fst.smul ((continuousOn_vB b hU).comp h2 hmap))
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (detP (k := 𝔪)))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hBU := (continuousOn_vB b hU).comp h2 hmap
  have hBW := (continuousOn_vB b hW).comp h2 hmap
  exact ((hU2.snd.mul ((hD.comp_continuousOn hM).clm_apply hBW)).add
    (hW2.snd.mul ((hD.comp_continuousOn hM).clm_apply hBU))).add
    ((hφ2.snd.add (continuousOn_fst.mul hU2.snd)).mul
      (((hDD.comp_continuousOn hM).clm_apply hBU).clm_apply hBW))

end TwoParam

/-! ### The mixed second derivative in one chart and on `Σ` -/

section Mixed

variable [FiniteDimensional ℂ V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {T : Set (V × ℝ)} {ch : C2Chart E T} {U W : V × ℝ → V × ℝ}
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

local notation "𝔪" => Module.finrank ℝ V

/-- One chart of (V2) for the perimeter, two-parameter family: for `r` near `0`,
`s ↦ ∫ χ|G_{r,s}|` is differentiable at `s = 0`, and the derivative is differentiable in `r` at `0`
with derivative `∫ χ b(U,W)` (`U, W ∈ C²`, `n ≥ 2`). -/
theorem chart_mixed_Pc (hn : 2 ≤ Module.finrank ℂ V) {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N)
    (hU : ContDiff ℝ 2 U) (hW : ContDiff ℝ 2 W) {χ : V × ℝ → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ p, 0 ≤ χ p) {K : Set E} (hKc : IsCompact K) (hKU : K ⊆ ch.U)
    (hK0 : ∀ y ∈ ch.U, y ∉ K → χ (ch.φ y) = 0) :
    (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => ∫ y in ch.U, χ (ch.φ y) * ‖gdens2 ch U W b r s y‖
      ∂b.addHaar) (∫ y in ch.U, χ (ch.φ y) * (rip (gdens2 ch U W b r 0 y) (gdens2s ch U W b r 0 y) /
        ‖gdens2 ch U W b r 0 y‖) ∂b.addHaar) 0) ∧
    HasDerivAt (fun r => ∫ y in ch.U, χ (ch.φ y) * (rip (gdens2 ch U W b r 0 y)
        (gdens2s ch U W b r 0 y) / ‖gdens2 ch U W b r 0 y‖) ∂b.addHaar)
      (∫ y in ch.U, χ (ch.φ y) * hdensP ch b U W y ∂b.addHaar) 0 := by
  set μ := b.addHaar
  have hV : 0 < Module.finrank ℂ V := by omega
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hUm : MeasurableSet ch.U := ch.isOpen.measurableSet
  have hred : ∀ F : E → ℝ, (∀ y ∈ ch.U, y ∉ K → F y = 0) →
      ∫ y in ch.U, F y ∂μ = ∫ y in K, F y ∂μ := fun F hF =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUm hKU fun y hy => hF y hy.1 hy.2
  have hw : ContinuousOn (fun y => χ (ch.φ y)) K :=
    (hχ.comp_continuousOn ch.contDiff.continuousOn).mono hKU
  have hslice : ∀ {F : ℝ × E → V}, ContinuousOn F (univ ×ˢ ch.U) → ∀ t,
      ContinuousOn (fun y => F (t, y)) K := fun hF t => by
    have h1 : ContinuousOn (fun y : E => ((t, y) : ℝ × E)) ch.U :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (hF.comp h1 fun y hy => (⟨mem_univ _, hy⟩ : (t, y) ∈ univ ×ˢ ch.U)).mono hKU
  obtain ⟨δ, hδ, hnull⟩ := chart_uniform_null hV hN b hU hKc hKU μ
  have hae : ∀ r, |r| < δ → ∀ᵐ y ∂(μ.restrict K), gdens2 ch U W b r 0 y ≠ 0 := by
    intro r hr
    have h1 : ∀ᵐ y ∂μ, y ∉ K ∩ {y | gdens ch U b r y = 0} :=
      measure_eq_zero_iff_ae_notMem.mp (hnull r hr)
    filter_upwards [ae_restrict_mem hKm, ae_restrict_of_ae h1] with y hyK hy h0
    rw [gdens2_zero_right] at h0
    exact hy ⟨hyK, h0⟩
  refine ⟨?_, ?_⟩
  · have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
    filter_upwards [hball] with r hr
    have hr' : |r| < δ := by simpa [Real.dist_eq] using hr
    rw [hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul],
      show (fun s => ∫ y in ch.U, χ (ch.φ y) * ‖gdens2 ch U W b r s y‖ ∂μ) =
        fun s => ∫ y in K, χ (ch.φ y) * ‖gdens2 ch U W b r s y‖ ∂μ from
        funext fun s => hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]]
    exact hasDerivAt_integral_weight_norm hKc hw (fun y => hχ0 _)
      (fun s y => hasDerivAt_gdens2 b r s y)
      (fun s => hslice (continuousOn_gdens2 b hU1 hW1 r) s)
      ((continuousOn_gdens2s b hU1 hW1 r).mono (prod_mono (subset_univ _) hKU)) (hae r hr')
  · rw [hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul],
      show (fun r => ∫ y in ch.U, χ (ch.φ y) * (rip (gdens2 ch U W b r 0 y)
          (gdens2s ch U W b r 0 y) / ‖gdens2 ch U W b r 0 y‖) ∂μ) =
        fun r => ∫ y in K, χ (ch.φ y) * (rip (gdens2 ch U W b r 0 y)
          (gdens2s ch U W b r 0 y) / ‖gdens2 ch U W b r 0 y‖) ∂μ from
        funext fun r => hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]]
    -- bounds on `[−1, 1] × K`
    obtain ⟨hgc, hgc'⟩ := continuousOn_gdens_gdensDeriv (ch := ch) b hU1
    have hcomp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ K) :=
      (isCompact_closedBall 0 1).prod hKc
    have hsub : Metric.closedBall (0 : ℝ) 1 ×ˢ K ⊆ univ ×ˢ ch.U := prod_mono (subset_univ _) hKU
    obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn (hgc'.mono hsub)
    obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn
      ((continuousOn_gdens2s_zero b hU1 hW1).mono hsub)
    obtain ⟨M3, hM3⟩ := hcomp.exists_bound_of_continuousOn ((continuousOn_gmixr b hU1 hW1).mono hsub)
    have hIcc : ∀ σ ∈ Icc (-1 : ℝ) 1, σ ∈ Metric.closedBall (0 : ℝ) 1 := fun σ hσ => by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact hσ
    set M := max (max M1 M2) 0
    obtain ⟨δ', hδ', r₀, hr₀, C, hC, hb⟩ := chart_uniform_sublevel_measure hN b hU hKc hKU μ
    have hinv := integrableOn_inv_norm_gdens hn hN b hU hKc hKU
    have hG0 : ∀ y, gdens2 ch U W b 0 0 y = gdens ch U b 0 y := fun y => gdens2_zero_right b 0 y
    have key := hasDerivAt_integral_weight_ripDiv (μ := μ) hKc hw
      (G := fun t y => gdens2 ch U W b t 0 y) (G' := fun t y => gdensDeriv ch U b t y)
      (H := fun t y => gdens2s ch U W b t 0 y) (H' := fun t y => gmixr ch U W b t y)
      (fun t y => by
        simp only [gdens2_zero_right]
        exact hasDerivAt_gdens b t y)
      (fun t y => hasDerivAt_gdens2s_zero b t y)
      (fun t => by
        simp only [gdens2_zero_right]
        exact hslice hgc t)
      (fun t => hslice (continuousOn_gdens2s_zero b hU1 hW1) t)
      (M := M) (M₂ := M3) (le_max_right _ _)
      (fun y hy σ hσ => ⟨(hM1 (σ, y) ⟨hIcc σ hσ, hy⟩).trans
          ((le_max_left _ _).trans (le_max_left _ _)),
        (hM2 (σ, y) ⟨hIcc σ hσ, hy⟩).trans ((le_max_right _ _).trans (le_max_left _ _))⟩)
      (fun y hy σ hσ => hM3 (σ, y) ⟨hIcc σ hσ, hy⟩)
      (hae 0 (by simpa using hδ))
      (by simpa [hG0] using hinv) hn hr₀ hC
      (fun r hr hrr => by simpa [hG0] using hb 0 (by simpa using hδ') r hr hrr)
    refine key.congr_deriv ?_
    refine setIntegral_congr_fun hKm fun y _ => ?_
    simp only [ripDivDeriv, hdensP, gdens2_zero_right, gdens_zero_eq, gdensDeriv_zero_eq]
    simp [gdens2s, gmixr, gdot, gmix]

/-- One chart of (V2) for the volume, two-parameter family. -/
theorem chart_mixed_Vc {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N)
    (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) {χ : V × ℝ → ℝ} (hχ : Continuous χ)
    {K : Set E} (hKc : IsCompact K) (hKU : K ⊆ ch.U)
    (hK0 : ∀ y ∈ ch.U, y ∉ K → χ (ch.φ y) = 0) :
    (∀ r, HasDerivAt (fun s => ∫ y in ch.U, (χ (ch.φ y) * orientC ch N b y) *
        vdens2 ch U W b r s y ∂b.addHaar)
      (∫ y in ch.U, (χ (ch.φ y) * orientC ch N b y) * vdens2s ch U W b r 0 y ∂b.addHaar) 0) ∧
    HasDerivAt (fun r => ∫ y in ch.U, (χ (ch.φ y) * orientC ch N b y) *
        vdens2s ch U W b r 0 y ∂b.addHaar)
      (∫ y in ch.U, (χ (ch.φ y) * orientC ch N b y) * vmix ch b U W y ∂b.addHaar) 0 := by
  have hUm : MeasurableSet ch.U := ch.isOpen.measurableSet
  have hw : ContinuousOn (fun y => χ (ch.φ y) * orientC ch N b y) K :=
    (((hχ.comp_continuousOn ch.contDiff.continuousOn).mul (continuousOn_orientC hN b))).mono hKU
  have hw0 : ∀ y ∈ ch.U, y ∉ K → χ (ch.φ y) * orientC ch N b y = 0 := fun y hy hyK => by
    rw [hK0 y hy hyK, zero_mul]
  have hslice : ∀ {F : ℝ × E → ℝ}, ContinuousOn F (univ ×ˢ ch.U) → ∀ t,
      ContinuousOn (fun y => F (t, y)) K := fun hF t => by
    have h1 : ContinuousOn (fun y : E => ((t, y) : ℝ × E)) ch.U :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (hF.comp h1 fun y hy => (⟨mem_univ _, hy⟩ : (t, y) ∈ univ ×ˢ ch.U)).mono hKU
  have hsub : ∀ t : ℝ, Metric.closedBall t 1 ×ˢ K ⊆ univ ×ˢ ch.U := fun t =>
    prod_mono (subset_univ _) hKU
  refine ⟨fun r => ?_, ?_⟩
  · exact hasDerivAt_setIntegral_of_compact (μ := b.addHaar) hUm hKc hKU hw hw0 one_pos
      (fun s _ => hslice (continuousOn_vdens2 b hU hW r) s)
      (fun s _ y _ => hasDerivAt_vdens2 b r s y)
      ((continuousOn_vdens2s b hU hW r).mono (hsub 0))
  · have := hasDerivAt_setIntegral_of_compact (μ := b.addHaar) hUm hKc hKU hw hw0 one_pos (s₀ := 0)
      (fun s _ => hslice (continuousOn_vdens2s_zero b hU hW) s)
      (fun s _ y _ => hasDerivAt_vdens2s_zero b s y)
      ((continuousOn_vmixr b hU hW).mono (hsub 0))
    refine this.congr_deriv ?_
    refine setIntegral_congr_fun hUm fun y _ => ?_
    simp [vmixr, vmix]

end Mixed

namespace HPerimeterData

variable [FiniteDimensional ℂ V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : Set (V × ℝ)} {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c)
  {b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E} {N : V × ℝ → V × ℝ} {U W : V × ℝ → V × ℝ}

/-- **(V2), perimeter, two-parameter family** (`U, W ∈ C²`, `n ≥ 2`): for `r` near `0`,
`s ↦ P₀((Id + rU + sW)Ω)` is differentiable at `s = 0`, and `r ↦ ∂_s|₀ P₀((Id + rU + sW)Ω)` is
differentiable at `0` with derivative `Hess_P(U,W)`. -/
theorem hasDerivAt_mixed_Pc (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    (hU : ContDiff ℝ 2 U) (hW : ContDiff ℝ 2 W) :
    HasDerivAt (fun r => deriv (fun s => σ.Pc b (affFam2 U W r s)) 0) (σ.hessP b U W) 0 := by
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hfun : ∀ r, (fun s => σ.Pc b (affFam2 U W r s)) = fun s => ∑ i ∈ σ.s,
      ∫ y in (c i).U, σ.χ i ((c i).φ y) * ‖gdens2 (c i) U W b r s y‖ ∂b.addHaar := by
    intro r; funext s
    refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
      fun y hy => ?_
    rw [cofG_affFam2 b hUd hWd hy]
  set D : ℝ → ℝ := fun r => ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) *
    (rip (gdens2 (c i) U W b r 0 y) (gdens2s (c i) U W b r 0 y) / ‖gdens2 (c i) U W b r 0 y‖)
      ∂b.addHaar
  have hloc : ∀ i ∈ σ.s, (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => ∫ y in (c i).U, σ.χ i ((c i).φ y) *
        ‖gdens2 (c i) U W b r s y‖ ∂b.addHaar) (∫ y in (c i).U, σ.χ i ((c i).φ y) *
        (rip (gdens2 (c i) U W b r 0 y) (gdens2s (c i) U W b r 0 y) / ‖gdens2 (c i) U W b r 0 y‖)
          ∂b.addHaar) 0) ∧
      HasDerivAt (fun r => ∫ y in (c i).U, σ.χ i ((c i).φ y) * (rip (gdens2 (c i) U W b r 0 y)
        (gdens2s (c i) U W b r 0 y) / ‖gdens2 (c i) U W b r 0 y‖) ∂b.addHaar)
        (∫ y in (c i).U, σ.χ i ((c i).φ y) * hdensP (c i) b U W y ∂b.addHaar) 0 := fun i hi => by
    obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
    exact chart_mixed_Pc b hn (hN.chart i) hU hW (σ.continuous i) (σ.nonneg i) hKc hKU hK0
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => σ.Pc b (affFam2 U W r s)) (D r) 0 := by
    filter_upwards [(Filter.eventually_all_finset σ.s).mpr fun i hi => (hloc i hi).1] with r hr
    rw [hfun r]
    exact HasDerivAt.fun_sum fun i hi => hr i hi
  have hderiv : (fun r => deriv (fun s => σ.Pc b (affFam2 U W r s)) 0) =ᶠ[𝓝 0] D := by
    filter_upwards [hev] with r hr using hr.deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hderiv
  exact HasDerivAt.fun_sum fun i hi => (hloc i hi).2

/-- **(V2), volume, two-parameter family** (`U, W ∈ C¹`). -/
theorem hasDerivAt_mixed_Vc (hN : IsUnitNormal S c N) (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) :
    (∀ r, DifferentiableAt ℝ (fun s => σ.Vc b N (affFam2 U W r s)) 0) ∧
    HasDerivAt (fun r => deriv (fun s => σ.Vc b N (affFam2 U W r s)) 0) (σ.hessV b N U W) 0 := by
  have hUd : Differentiable ℝ U := hU.differentiable one_ne_zero
  have hWd : Differentiable ℝ W := hW.differentiable one_ne_zero
  have hfun : ∀ r, (fun s => σ.Vc b N (affFam2 U W r s)) = fun s => ∑ i ∈ σ.s,
      ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vdens2 (c i) U W b r s y
        ∂b.addHaar := by
    intro r; funext s
    refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
      fun y hy => ?_
    simp only [cofV_affFam2 b hUd hWd hy, mul_assoc]
  have hloc : ∀ i ∈ σ.s, (∀ r, HasDerivAt (fun s => ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) *
        vdens2 (c i) U W b r s y ∂b.addHaar)
      (∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vdens2s (c i) U W b r 0 y
        ∂b.addHaar) 0) ∧
      HasDerivAt (fun r => ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) *
        vdens2s (c i) U W b r 0 y ∂b.addHaar)
      (∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vmix (c i) b U W y ∂b.addHaar) 0 := fun i hi => by
    obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
    exact chart_mixed_Vc b (hN.chart i) hU hW (σ.continuous i) hKc hKU hK0
  have hd : ∀ r, HasDerivAt (fun s => σ.Vc b N (affFam2 U W r s)) (∑ i ∈ σ.s,
      ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vdens2s (c i) U W b r 0 y
        ∂b.addHaar) 0 := fun r => by
    rw [hfun r]
    exact HasDerivAt.fun_sum fun i hi => (hloc i hi).1 r
  refine ⟨fun r => (hd r).differentiableAt, ?_⟩
  have hderiv : (fun r => deriv (fun s => σ.Vc b N (affFam2 U W r s)) 0) = fun r => ∑ i ∈ σ.s,
      ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vdens2s (c i) U W b r 0 y
        ∂b.addHaar := funext fun r => (hd r).deriv
  rw [hderiv]
  exact HasDerivAt.fun_sum fun i hi => (hloc i hi).2

/-- **(V2): `Hess_h` is the affine second variation for smooth fields.** For `U, W ∈ C²` (`n ≥ 2`),
the mixed derivative `∂_r∂_s|₀ 𝓕_h((Id + rU + sW)Ω)` exists (as an iterated derivative: the inner
`s`-derivative exists for `r` near `0`, and is differentiable in `r` at `0`) and equals `Hess_h(U,W)`. -/
theorem hasDerivAt_affHess (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) (h : ℝ)
    (hU : ContDiff ℝ 2 U) (hW : ContDiff ℝ 2 W) :
    HasDerivAt (fun r => deriv (fun s => σ.Pc b (affFam2 U W r s) -
      h * σ.Vc b N (affFam2 U W r s)) 0) (σ.hessF b N h U W) 0 := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hP := σ.hasDerivAt_mixed_Pc (b := b) (N := N) hn hN hU hW
  obtain ⟨hVd, hV⟩ := σ.hasDerivAt_mixed_Vc (b := b) hN hU1 hW1
  -- the inner derivative exists for `r` near `0`
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hPd : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s => σ.Pc b (affFam2 U W r s)) 0 := by
    have hloc : ∀ i ∈ σ.s, ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => ∫ y in (c i).U,
        σ.χ i ((c i).φ y) * ‖gdens2 (c i) U W b r s y‖ ∂b.addHaar) (∫ y in (c i).U,
        σ.χ i ((c i).φ y) * (rip (gdens2 (c i) U W b r 0 y) (gdens2s (c i) U W b r 0 y) /
          ‖gdens2 (c i) U W b r 0 y‖) ∂b.addHaar) 0 := fun i hi => by
      obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
      exact (chart_mixed_Pc b hn (hN.chart i) hU hW (σ.continuous i) (σ.nonneg i) hKc hKU hK0).1
    filter_upwards [(Filter.eventually_all_finset σ.s).mpr hloc] with r hr
    have hfun : (fun s => σ.Pc b (affFam2 U W r s)) = fun s => ∑ i ∈ σ.s,
        ∫ y in (c i).U, σ.χ i ((c i).φ y) * ‖gdens2 (c i) U W b r s y‖ ∂b.addHaar := by
      funext s
      refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
        fun y hy => ?_
      rw [cofG_affFam2 b hUd hWd hy]
    rw [hfun]
    exact (HasDerivAt.fun_sum fun i hi => hr i hi).differentiableAt
  have hev : (fun r => deriv (fun s => σ.Pc b (affFam2 U W r s) -
      h * σ.Vc b N (affFam2 U W r s)) 0) =ᶠ[𝓝 0]
      fun r => deriv (fun s => σ.Pc b (affFam2 U W r s)) 0 -
        h * deriv (fun s => σ.Vc b N (affFam2 U W r s)) 0 := by
    filter_upwards [hPd] with r hr
    exact ((hr.hasDerivAt.sub ((hVd r).hasDerivAt.const_mul h))).deriv
  exact (hP.sub (hV.const_mul h)).congr_of_eventuallyEq hev

/-- `affHess = Hess_h` for `C²` fields ((V2)); in particular the affine mixed second variation is
symmetric in `U, W`. -/
theorem affHess_eq (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) (h : ℝ)
    (hU : ContDiff ℝ 2 U) (hW : ContDiff ℝ 2 W) : σ.affHess b N h U W = σ.hessF b N h U W :=
  (σ.hasDerivAt_affHess hn hN h hU hW).deriv

theorem affHess_comm (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) (h : ℝ)
    (hU : ContDiff ℝ 2 U) (hW : ContDiff ℝ 2 W) : σ.affHess b N h U W = σ.affHess b N h W U := by
  rw [σ.affHess_eq hn hN h hU hW, σ.affHess_eq hn hN h hW hU, hessF_comm]

end HPerimeterData

end PansuC2
