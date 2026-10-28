/-
T1, step 5a: **smoothness of parametric integrals with a fixed compact support**
(`contDiff_setIntegral_param`): if `(s, x) ↦ G(s, x)` is `C^∞` and `G(s, x) = 0` for `x ∉ K`,
`K` compact, then `s ↦ ∫_A G(s, x) dμ(x)` is `C^∞` (differentiation under the integral sign,
iterated).
-/
module

public import PansuC2.T1.Diffeo

@[expose] public section

open Filter Topology Set MeasureTheory Function
open scoped ContDiff

noncomputable section

namespace PansuC2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {A : Set X}

/-- The `s`-derivative `∂_s G(s, x) = DG(s,x)(1, 0)`. -/
def dsParam (G : ℝ → X → ℝ) (s : ℝ) (x : X) : ℝ := fderiv ℝ (uncurry G) (s, x) (1, 0)

lemma hasDerivAt_param_point {G : ℝ → X → ℝ} (hG : ContDiff ℝ 1 (uncurry G)) (s : ℝ) (x : X) :
    HasDerivAt (fun s => G s x) (dsParam G s x) s := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × X)) ((1 : ℝ), (0 : X)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const (x := s) (c := x))
  have := ((hG.differentiable (by norm_num)) (s, x)).hasFDerivAt.comp_hasDerivAt s h1
  exact this

lemma dsParam_eq_zero {G : ℝ → X → ℝ} (hG : ContDiff ℝ 1 (uncurry G)) {K : Set X}
    (hGK : ∀ s, ∀ x ∉ K, G s x = 0) (s : ℝ) {x : X} (hx : x ∉ K) : dsParam G s x = 0 := by
  have h := hasDerivAt_param_point hG s x
  have h0 : HasDerivAt (fun s => G s x) 0 s := by
    have : (fun s => G s x) = fun _ => (0 : ℝ) := funext fun s => hGK s x hx
    rw [this]; exact hasDerivAt_const s 0
  exact h.unique h0

lemma contDiff_dsParam {G : ℝ → X → ℝ} (hG : ContDiff ℝ ∞ (uncurry G)) :
    ContDiff ℝ ∞ (uncurry (dsParam G)) := by
  have : uncurry (dsParam G) = fun q : ℝ × X => fderiv ℝ (uncurry G) q (1, 0) := by
    funext q; rfl
  rw [this]
  exact (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

include μ in
lemma integrable_param {G : ℝ → X → ℝ} (hG : Continuous (uncurry G)) {K : Set X}
    (hK : IsCompact K) (hGK : ∀ s, ∀ x ∉ K, G s x = 0) (s : ℝ) : Integrable (G s) μ := by
  refine (hG.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.intro hK fun x hx => hGK s x hx

lemma hasDerivAt_setIntegral_param (hA : MeasurableSet A) {G : ℝ → X → ℝ}
    (hG : ContDiff ℝ ∞ (uncurry G)) {K : Set X} (hK : IsCompact K)
    (hGK : ∀ s, ∀ x ∉ K, G s x = 0) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ x in A, G s x ∂μ) (∫ x in A, dsParam G s₀ x ∂μ) s₀ := by
  have hG1 : ContDiff ℝ 1 (uncurry G) := hG.of_le (by simp)
  have hG'c : Continuous (uncurry (dsParam G)) := (contDiff_dsParam hG).continuous
  -- a bound for `∂_s G` on `[s₀ − 1, s₀ + 1] × K`
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s₀ 1).prod hK).exists_bound_of_continuousOn
    hG'c.continuousOn
  have hbound : ∀ s ∈ Metric.ball s₀ 1, ∀ x, ‖dsParam G s x‖ ≤ K.indicator (fun _ => C) x := by
    intro s hs x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hC (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩
    · rw [indicator_of_notMem hx, dsParam_eq_zero hG1 hGK s hx, norm_zero]
  have hbi : Integrable (K.indicator fun _ => C) (μ.restrict A) :=
    ((integrable_indicator_iff hK.isClosed.measurableSet).mpr
      (integrableOn_const (C := C) hK.measure_lt_top.ne)).restrict
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict A)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => (integrable_param μ hG.continuous hK hGK s).aestronglyMeasurable.restrict)
    (integrable_param μ hG.continuous hK hGK s₀).restrict
    (integrable_param μ hG'c hK (fun s x hx => dsParam_eq_zero hG1 hGK s hx) s₀).aestronglyMeasurable.restrict
    (Eventually.of_forall fun x s hs => hbound s hs x) hbi
    (Eventually.of_forall fun x s _ => hasDerivAt_param_point hG1 s x)).2

/-- **Smoothness of parametric integrals with fixed compact support.** -/
theorem contDiff_setIntegral_param (hA : MeasurableSet A) {G : ℝ → X → ℝ}
    (hG : ContDiff ℝ ∞ (uncurry G)) {K : Set X} (hK : IsCompact K)
    (hGK : ∀ s, ∀ x ∉ K, G s x = 0) :
    ContDiff ℝ ∞ (fun s => ∫ x in A, G s x ∂μ) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing G with
  | zero =>
    refine contDiff_zero.mpr ?_
    exact continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_setIntegral_param μ hA hG hK hGK s).continuousAt
  | succ m ih =>
    have hG1 : ContDiff ℝ 1 (uncurry G) := hG.of_le (by simp)
    have hderiv : deriv (fun s => ∫ x in A, G s x ∂μ) = fun s => ∫ x in A, dsParam G s x ∂μ :=
      funext fun s => (hasDerivAt_setIntegral_param μ hA hG hK hGK s).deriv
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_setIntegral_param μ hA hG hK hGK s).differentiableAt,
      by simp, ?_⟩
    rw [hderiv]
    exact ih (contDiff_dsParam hG) fun s x hx => dsParam_eq_zero hG1 hGK s hx

end PansuC2
