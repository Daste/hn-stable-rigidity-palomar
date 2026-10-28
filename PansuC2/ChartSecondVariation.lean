/-
(V1)–(V2) for the chart perimeter functional: first derivative of `s ↦ P_c(Id + sW)` at every `s₀`
where the deformed characteristic set is null, and the second derivative at `0` (CKL-JS §2,
CKL-JS Proposition 2.6, the second derivative of |G|), for `C²` fields `W` and `n ≥ 2`.

Second derivative, direct argument (no regularization). Write `f_s = ⟨Ĝ_s, ∂_sG_s⟩` (the first
derivative density). For `y` with `|G_0(y)| ≥ L|s|`, `L = 2 sup|∂_sG|`, the difference quotient
`(f_s − f_0)/s` is bounded by `C(1 + 1/|G_0(y)|)` (mean value theorem; `|G_σ| ≥ |G_0|/2` on `[0,s]`),
which is integrable on compact parts of charts (CKL-JS Corollary 2.2 with `γ = 1 < n`), and it converges to
the second derivative density off the null set `{G_0 = 0}`. On `{|G_0| < L|s|}` the quotient is
`O(1/|s|)` and the set has measure `O(|s|ⁿ)` (CKL-JS Corollary 2.2, `γ = 0`), so it contributes
`O(|s|^{n−1}) → 0`.
-/
module

public import PansuC2.ChartVariationChar
public import PansuC2.SublevelChart

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-- The first derivative of the perimeter integral of one chart at any `s₀` where the zero set of
`G_{s₀}` in `K ⊇ spt(χ∘φ)` is null (dominated convergence, Lipschitz form). -/
theorem hasDerivAt_chart_Pc_at
    (b : Module.Basis (Fin 𝔪) ℝ E) {ch : C2Chart E S}
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {χ : V × ℝ → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ p, 0 ≤ χ p) {K : Set E} (hKc : IsCompact K) (hKU : K ⊆ ch.U)
    (hK0 : ∀ y ∈ ch.U, y ∉ K → χ (ch.φ y) = 0) {s₀ : ℝ}
    (hnull : b.addHaar (K ∩ {y | gdens ch W b s₀ y = 0}) = 0) :
    HasDerivAt (fun s => ∫ y in ch.U, χ (ch.φ y) * ‖gdens ch W b s y‖ ∂b.addHaar)
      (∫ y in ch.U, χ (ch.φ y) * pdensDeriv ch W b s₀ y ∂b.addHaar) s₀ := by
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
  have hcomp : IsCompact (Metric.closedBall s₀ 1 ×ˢ K) := (isCompact_closedBall s₀ 1).prod hKc
  have hcont : ContinuousOn (fun q : ℝ × E => χ (ch.φ q.2) * ‖gdensDeriv ch W b q.1 q.2‖)
      (Metric.closedBall s₀ 1 ×ˢ K) :=
    (hw.comp continuousOn_snd fun q hq => hq.2).mul
      ((hgc'.mono (prod_mono (subset_univ _) hKU)).norm)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
  haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
  -- the null characteristic set
  have hae : ∀ᵐ y ∂(μ.restrict K), y ∈ K ∧ gdens ch W b s₀ y ≠ 0 := by
    have h1 : ∀ᵐ y ∂μ, y ∉ K ∩ {y | gdens ch W b s₀ y = 0} :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [ae_restrict_mem hKm, ae_restrict_of_ae h1] with y hyK hy
    exact ⟨hyK, fun h0 => hy ⟨hyK, h0⟩⟩
  have hball : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ one_pos
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ.restrict K)
    (bound := fun _ => C) (F' := fun y => χ (ch.φ y) * pdensDeriv ch W b s₀ y) hball ?_ ?_ ?_ ?_
    (integrable_const C) ?_).2
  · exact Eventually.of_forall fun s => (hw.mul (hslice s).norm).aestronglyMeasurable hKm
  · exact (hw.mul (hslice s₀).norm).integrableOn_compact hKc
  · have hnum : ContinuousOn (fun y => rip (gdens ch W b s₀ y) (gdensDeriv ch W b s₀ y)) K :=
      ContinuousOn.rip_left (hslice s₀) (hslice' s₀)
    refine (hw.aestronglyMeasurable hKm).mul ?_
    exact ((hnum.aestronglyMeasurable hKm).aemeasurable.div
      ((hslice s₀).norm.aestronglyMeasurable hKm).aemeasurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hKm] with y hyK
    -- `s ↦ χ(φ y) G_s(y)` is `C`-Lipschitz on the ball, hence so is its norm
    have hL : LipschitzOnWith (Real.nnabs C) (fun s => χ (ch.φ y) • gdens ch W b s y)
        (Metric.ball s₀ 1) := by
      refine (convex_ball s₀ 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := fun s => χ (ch.φ y) • gdensDeriv ch W b s y)
        (fun s _ => ((hasDerivAt_gdens b s y).const_smul (χ (ch.φ y))).hasDerivWithinAt) ?_
      intro s hs
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs]
      have := hC (s, y) ⟨Metric.ball_subset_closedBall hs, hyK⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ0 _)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ0 _) (norm_nonneg _))] at this
      exact this.trans (le_abs_self C)
    have h1 : LipschitzOnWith (1 * Real.nnabs C)
        (norm ∘ fun s => χ (ch.φ y) • gdens ch W b s y) (Metric.ball s₀ 1) :=
      LipschitzWith.comp_lipschitzOnWith lipschitzWith_one_norm hL
    rw [one_mul] at h1
    have e : (fun s => χ (ch.φ y) * ‖gdens ch W b s y‖) =
        (norm ∘ fun s => χ (ch.φ y) • gdens ch W b s y) := by
      funext s
      simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ0 _)]
    rw [e]; exact h1
  · filter_upwards [hae] with y hy
    exact (hasDerivAt_norm_gdens b hy.2).const_mul _


/-! ### Second `s`-derivatives of the cofactor vector and of `|G|` -/

section SecondDensity

variable (ch : C2Chart E S) (W : V × ℝ → V × ℝ) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- `∂_s² G_{(Id+sW)∘φ}`. -/
def gdensDeriv2 (s : ℝ) (y : E) : V :=
  ∑ a, (-(fderiv ℝ (fderiv ℝ detP) (gA ch b a y + s • gB ch W b a y) (gB ch W b a y)
    (gB ch W b a y))) • eV a

/-- The second `s`-derivative of `|G_s|` where `G_s ≠ 0`:
`(|∂_sG|² + ⟨G, ∂_s²G⟩)/|G| − ⟨G, ∂_sG⟩²/|G|³ = |Π_G ∂_sG|²/|G| + ⟨Ĝ, ∂_s²G⟩` (the second derivative of |G|). -/
def pdens2 (s : ℝ) (y : E) : ℝ :=
  (‖gdensDeriv ch W b s y‖ ^ 2 + rip (gdens ch W b s y) (gdensDeriv2 ch W b s y)) /
      ‖gdens ch W b s y‖ -
    rip (gdens ch W b s y) (gdensDeriv ch W b s y) ^ 2 / ‖gdens ch W b s y‖ ^ 3

variable {ch W}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma hasDerivAt_gdensDeriv (s : ℝ) (y : E) :
    HasDerivAt (fun s => gdensDeriv ch W b s y) (gdensDeriv2 ch W b s y) s := by
  unfold gdensDeriv gdensDeriv2
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hlin : HasDerivAt (fun s : ℝ => gA ch b a y + s • gB ch W b a y) (gB ch W b a y) s := by
    simpa using ((hasDerivAt_id s).smul_const (gB ch W b a y)).const_add (gA ch b a y)
  have hD : Differentiable ℝ (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 := ((hD _).hasFDerivAt.comp_hasDerivAt s hlin).clm_apply
    (hasDerivAt_const s (gB ch W b a y))
  simp only [zero_apply, map_zero, add_zero] at h2
  exact h2.neg.smul_const (eV a)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuousOn_gdensDeriv2 (hW : ContDiff ℝ 1 W) :
    ContinuousOn (fun q : ℝ × E => gdensDeriv2 ch W b q.1 q.2) (univ ×ˢ ch.U) := by
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (detP (k := 𝔪 + 1)))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  refine continuousOn_finsetSum _ fun a _ => ?_
  have hB := (continuousOn_gB b hW a).comp h2 hmap
  have hM : ContinuousOn (fun q : ℝ × E => gA ch b a q.2 + q.1 • gB ch W b a q.2)
      (univ ×ˢ ch.U) := ((continuousOn_gA b a).comp h2 hmap).add (continuousOn_fst.smul hB)
  exact ((((hDD.comp_continuousOn hM).clm_apply hB).clm_apply hB).neg).smul continuousOn_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Where `G_s ≠ 0`, the derivative density `⟨Ĝ, ∂_sG⟩` has `s`-derivative `pdens2`. -/
lemma hasDerivAt_pdensDeriv {s : ℝ} {y : E} (h0 : gdens ch W b s y ≠ 0) :
    HasDerivAt (fun s => pdensDeriv ch W b s y) (pdens2 ch W b s y) s := by
  have hG := hasDerivAt_gdens (ch := ch) (W := W) b s y
  have hG' := hasDerivAt_gdensDeriv (ch := ch) (W := W) b s y
  have hnum := hasDerivAt_rip hG hG'
  have hden := hasDerivAt_norm_gdens (ch := ch) (W := W) b h0
  have hpos : ‖gdens ch W b s y‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have h := hnum.div hden hpos
  refine HasDerivAt.congr_deriv (f := fun s => pdensDeriv ch W b s y) h ?_
  simp only [pdens2, pdensDeriv, rip_self]
  field_simp
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma abs_pdens2_le (s : ℝ) (y : E) :
    |pdens2 ch W b s y| ≤ ‖gdensDeriv2 ch W b s y‖ + 2 * ‖gdensDeriv ch W b s y‖ ^ 2 /
      ‖gdens ch W b s y‖ := by
  set G := gdens ch W b s y
  set G1 := gdensDeriv ch W b s y
  set G2 := gdensDeriv2 ch W b s y
  rcases eq_or_ne G 0 with h | h
  · have h' : gdens ch W b s y = 0 := h
    have : pdens2 ch W b s y = 0 := by simp [pdens2, h']
    rw [this, abs_zero]
    positivity
  have hp : 0 < ‖G‖ := norm_pos_iff.mpr h
  have c1 : |rip G G2| ≤ ‖G‖ * ‖G2‖ := by
    rw [rip_eq_real_inner]; exact abs_real_inner_le_norm _ _
  have c2 : rip G G1 ^ 2 ≤ ‖G‖ ^ 2 * ‖G1‖ ^ 2 := by
    rw [rip_eq_real_inner, ← mul_pow]
    exact (sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
      (le_of_abs_le (abs_real_inner_le_norm _ _)))
  have e : pdens2 ch W b s y = ‖G1‖ ^ 2 / ‖G‖ + rip G G2 / ‖G‖ - rip G G1 ^ 2 / ‖G‖ ^ 3 := by
    simp only [G, G1, G2, pdens2]; ring
  rw [e]
  have h1 : |rip G G2 / ‖G‖| ≤ ‖G2‖ := by
    rw [abs_div, abs_norm, div_le_iff₀ hp]; linarith
  have h2 : 0 ≤ rip G G1 ^ 2 / ‖G‖ ^ 3 := by positivity
  have h3 : rip G G1 ^ 2 / ‖G‖ ^ 3 ≤ ‖G1‖ ^ 2 / ‖G‖ := by
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith [c2, hp]
  have h4 : 0 ≤ ‖G1‖ ^ 2 / ‖G‖ := by positivity
  have h5 : 2 * ‖G1‖ ^ 2 / ‖G‖ = 2 * (‖G1‖ ^ 2 / ‖G‖) := by ring
  rw [h5]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

end SecondDensity

section SlopeBound

variable {ch : C2Chart E S} {W : V × ℝ → V × ℝ} (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Away from `{|G_0| < 2M|s|}` the difference quotient of the first derivative density is bounded
by `M₂ + 4M²/|G_0|` (`M`, `M₂` bound `|∂_sG|`, `|∂_s²G|` for `|σ| ≤ 1`). -/
lemma abs_pdensDeriv_sub_le {y : E} {M M₂ : ℝ}
    (hM : ∀ σ ∈ Icc (-1 : ℝ) 1, ‖gdensDeriv ch W b σ y‖ ≤ M)
    (hM₂ : ∀ σ ∈ Icc (-1 : ℝ) 1, ‖gdensDeriv2 ch W b σ y‖ ≤ M₂) {s : ℝ} (hs : |s| ≤ 1)
    (hL : 2 * M * |s| ≤ ‖gdens ch W b 0 y‖) (h0 : gdens ch W b 0 y ≠ 0) :
    |pdensDeriv ch W b s y - pdensDeriv ch W b 0 y| ≤
      (M₂ + 4 * M ^ 2 / ‖gdens ch W b 0 y‖) * |s| := by
  set g0 := ‖gdens ch W b 0 y‖
  have hg0 : 0 < g0 := norm_pos_iff.mpr h0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  have hI : uIcc 0 s ⊆ Icc (-1 : ℝ) 1 := by
    intro σ hσ
    rw [mem_uIcc] at hσ
    rw [abs_le] at hs
    constructor <;> rcases hσ with h | h <;> linarith [h.1, h.2]
  have hσs : ∀ σ ∈ uIcc 0 s, |σ| ≤ |s| := by
    intro σ hσ
    rw [mem_uIcc] at hσ
    rcases hσ with h | h
    · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
    · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]
  -- `|G_σ| ≥ |G_0|/2` on the segment
  have hG : ∀ σ ∈ uIcc 0 s, g0 / 2 ≤ ‖gdens ch W b σ y‖ := by
    intro σ hσ
    have hmv := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ => gdens ch W b σ y) (f' := fun σ => gdensDeriv ch W b σ y)
      (fun x _ => (hasDerivAt_gdens b x y).hasDerivWithinAt) (fun x hx => hM x (hI hx))
      left_mem_uIcc hσ
    simp only [sub_zero, Real.norm_eq_abs] at hmv
    have h1 : ‖gdens ch W b 0 y‖ - ‖gdens ch W b σ y‖ ≤ M * |σ| := by
      have := norm_sub_norm_le (gdens ch W b 0 y) (gdens ch W b σ y)
      rw [norm_sub_rev] at this
      linarith
    have h2 : M * |σ| ≤ M * |s| := mul_le_mul_of_nonneg_left (hσs σ hσ) hM0
    linarith
  have hne : ∀ σ ∈ uIcc 0 s, gdens ch W b σ y ≠ 0 := fun σ hσ h => by
    have := hG σ hσ; rw [h, norm_zero] at this; linarith
  have hbound : ∀ σ ∈ uIcc 0 s, ‖pdens2 ch W b σ y‖ ≤ M₂ + 4 * M ^ 2 / g0 := by
    intro σ hσ
    rw [Real.norm_eq_abs]
    refine (abs_pdens2_le b σ y).trans ?_
    have h1 := hM₂ σ (hI hσ)
    have h2 := hM σ (hI hσ)
    have h3 := hG σ hσ
    have hpos : 0 < ‖gdens ch W b σ y‖ := by linarith
    have h4 : 2 * ‖gdensDeriv ch W b σ y‖ ^ 2 / ‖gdens ch W b σ y‖ ≤ 4 * M ^ 2 / g0 := by
      rw [div_le_div_iff₀ hpos hg0]
      have : ‖gdensDeriv ch W b σ y‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg M, norm_nonneg (gdensDeriv ch W b σ y)]
    linarith
  have hmv := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ => pdensDeriv ch W b σ y) (f' := fun σ => pdens2 ch W b σ y)
    (fun x hx => (hasDerivAt_pdensDeriv b (hne x hx)).hasDerivWithinAt) hbound
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using hmv

end SlopeBound

section Integrability

variable {T : Set (V × ℝ)}

omit [MeasurableSpace E] [BorelSpace E] in
lemma continuousOn_gdens_slice {ch : C2Chart E T} {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) (s : ℝ) :
    ContinuousOn (fun y => gdens ch W b s y) ch.U := by
  have h1 : ContinuousOn (fun y : E => ((s, y) : ℝ × E)) ch.U :=
    (continuous_const.prodMk continuous_id).continuousOn
  have h2 := (continuousOn_gdens_gdensDeriv (ch := ch) b hW).1.comp h1
    (fun y hy => (⟨mem_univ _, hy⟩ : (s, y) ∈ univ ×ˢ ch.U))
  exact h2

/-- `1/|G_φ|` is integrable on compact parts of a chart (the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality): "`|G|^{-1} ∈ L¹` on compact
parts of charts", from CKL-JS Corollary 2.2 with `γ = 1 < n`; `n ≥ 2`). -/
theorem integrableOn_inv_norm_gdens (hn : 2 ≤ Module.finrank ℂ V) {ch : C2Chart E T}
    {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 2 W) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U) :
    IntegrableOn (fun y => ‖gdens ch W b 0 y‖⁻¹) K b.addHaar := by
  set μ := b.addHaar
  obtain ⟨δ, hδ, r₀, hr₀, C, hC, hb⟩ := chart_uniform_sublevel hN b hW hK hKU μ (γ := 1)
    zero_le_one (by exact_mod_cast hn)
  set r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hb0 := hb 0 (by simpa using hδ) r hr (half_lt_self hr₀)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hcont : ContinuousOn (fun y => gdens ch W b 0 y) K :=
    (continuousOn_gdens_slice (hW.of_le (by norm_num)) b 0).mono hKU
  refine ⟨?_, ?_⟩
  · exact (hcont.norm.aestronglyMeasurable hKm).aemeasurable.inv.aestronglyMeasurable
  rw [HasFiniteIntegral]
  have hsplit : K ⊆ (K ∩ {y | ‖gdens ch W b 0 y‖ < r}) ∪ (K ∩ {y | r ≤ ‖gdens ch W b 0 y‖}) := by
    intro y hy
    rcases lt_or_ge ‖gdens ch W b 0 y‖ r with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  calc ∫⁻ y in K, ‖‖gdens ch W b 0 y‖⁻¹‖ₑ ∂μ
      ≤ ∫⁻ y in (K ∩ {y | ‖gdens ch W b 0 y‖ < r}) ∪ (K ∩ {y | r ≤ ‖gdens ch W b 0 y‖}),
          ‖‖gdens ch W b 0 y‖⁻¹‖ₑ ∂μ := lintegral_mono_set hsplit
    _ ≤ ∫⁻ y in K ∩ {y | ‖gdens ch W b 0 y‖ < r}, ‖‖gdens ch W b 0 y‖⁻¹‖ₑ ∂μ +
        ∫⁻ y in K ∩ {y | r ≤ ‖gdens ch W b 0 y‖}, ‖‖gdens ch W b 0 y‖⁻¹‖ₑ ∂μ :=
        lintegral_union_le _ _ _
    _ ≤ ∫⁻ y in K ∩ {y | ‖gdens ch W b 0 y‖ < r}, ENNReal.ofReal ‖gdens ch W b 0 y‖ ^ (-(1 : ℝ)) ∂μ +
        ∫⁻ y in K ∩ {y | r ≤ ‖gdens ch W b 0 y‖}, ENNReal.ofReal r⁻¹ ∂μ := by
        refine add_le_add (lintegral_mono fun y => ?_) (setLIntegral_mono measurable_const
          fun y hy => ?_)
        · rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg _))]
          rcases (norm_nonneg (gdens ch W b 0 y)).eq_or_lt with h | h
          · rw [← h, inv_zero, ENNReal.ofReal_zero]; exact zero_le
          · rw [ENNReal.ofReal_rpow_of_pos h, Real.rpow_neg_one]
        · rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (inv_anti₀ hr hy.2)
    _ < ⊤ := by
        refine ENNReal.add_lt_top.mpr ⟨hb0.trans_lt (ENNReal.mul_lt_top hC.lt_top
          ENNReal.ofReal_lt_top), ?_⟩
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((measure_mono inter_subset_left).trans_lt hK.measure_lt_top)

end Integrability

/-! ### The second derivative in one chart -/

section Second

variable {T : Set (V × ℝ)}

omit [FiniteDimensional ℝ E] in
lemma aestronglyMeasurable_pdensDeriv {ch : C2Chart E T} {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {K : Set E} (hKm : MeasurableSet K)
    (hKU : K ⊆ ch.U) (μ : Measure E) (s : ℝ) :
    AEStronglyMeasurable (fun y => pdensDeriv ch W b s y) (μ.restrict K) := by
  obtain ⟨hgc, hgc'⟩ := continuousOn_gdens_gdensDeriv (ch := ch) b hW
  have h1 : ContinuousOn (fun y : E => ((s, y) : ℝ × E)) ch.U :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hG : ContinuousOn (fun y => gdens ch W b s y) ch.U := by
    have h2 := hgc.comp h1 (fun y hy => (⟨mem_univ _, hy⟩ : (s, y) ∈ univ ×ˢ ch.U)); exact h2
  have hG' : ContinuousOn (fun y => gdensDeriv ch W b s y) ch.U := by
    have h2 := hgc'.comp h1 (fun y hy => (⟨mem_univ _, hy⟩ : (s, y) ∈ univ ×ˢ ch.U)); exact h2
  have hnum : ContinuousOn (fun y => rip (gdens ch W b s y) (gdensDeriv ch W b s y)) K :=
    ContinuousOn.rip_left (hG.mono hKU) (hG'.mono hKU)
  exact ((hnum.aestronglyMeasurable hKm).aemeasurable.div
    (((hG.mono hKU).norm).aestronglyMeasurable hKm).aemeasurable).aestronglyMeasurable

/-- **(V1)–(V2), second derivative of the perimeter in one chart** (CKL-JS Proposition 2.6,
the second derivative of |G|, at `s = 0` along `Id + sW`, `W ∈ C²`, `n ≥ 2`): the first derivative
`s ↦ ∫ χ ⟨Ĝ_s, ∂_sG_s⟩` is differentiable at `0`, with derivative `∫ χ (|Π∂_sG|²/|G| + ⟨Ĝ, ∂_s²G⟩)`. -/
theorem hasDerivAt_chart_Pc_deriv (hn : 2 ≤ Module.finrank ℂ V)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E T} {N : V × ℝ → V × ℝ}
    (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 2 W) {χ : V × ℝ → ℝ}
    (hχ : Continuous χ) {K : Set E} (hKc : IsCompact K) (hKU : K ⊆ ch.U)
    (hK0 : ∀ y ∈ ch.U, y ∉ K → χ (ch.φ y) = 0) :
    HasDerivAt (fun s => ∫ y in ch.U, χ (ch.φ y) * pdensDeriv ch W b s y ∂b.addHaar)
      (∫ y in ch.U, χ (ch.φ y) * pdens2 ch W b 0 y ∂b.addHaar) 0 := by
  set μ := b.addHaar
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hU : MeasurableSet ch.U := ch.isOpen.measurableSet
  have hred : ∀ F : E → ℝ, (∀ y ∈ ch.U, y ∉ K → F y = 0) →
      ∫ y in ch.U, F y ∂μ = ∫ y in K, F y ∂μ := fun F hF =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hKU fun y hy => hF y hy.1 hy.2
  rw [hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]]
  have hfun : (fun s => ∫ y in ch.U, χ (ch.φ y) * pdensDeriv ch W b s y ∂μ) =
      fun s => ∫ y in K, χ (ch.φ y) * pdensDeriv ch W b s y ∂μ := by
    funext s; exact hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]
  rw [hfun]
  -- uniform bounds on `[−1, 1] × K`
  obtain ⟨hgc, hgc'⟩ := continuousOn_gdens_gdensDeriv (ch := ch) b hW1
  have hgc'' := continuousOn_gdensDeriv2 (ch := ch) (W := W) b hW1
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ K) := (isCompact_closedBall 0 1).prod hKc
  have hsub : Metric.closedBall (0 : ℝ) 1 ×ˢ K ⊆ univ ×ˢ ch.U := prod_mono (subset_univ _) hKU
  obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn (hgc'.mono hsub)
  obtain ⟨M₂0, hM₂0⟩ := hcomp.exists_bound_of_continuousOn (hgc''.mono hsub)
  have hw : ContinuousOn (fun y => χ (ch.φ y)) K :=
    (hχ.comp_continuousOn ch.contDiff.continuousOn).mono hKU
  obtain ⟨Cχ0, hCχ0⟩ := hKc.exists_bound_of_continuousOn hw
  set M := max M0 0
  set M₂ := max M₂0 0
  set Cχ := max Cχ0 0
  have hM0' : 0 ≤ M := le_max_right _ _
  have hCχ' : 0 ≤ Cχ := le_max_right _ _
  have hIcc : ∀ σ ∈ Icc (-1 : ℝ) 1, σ ∈ Metric.closedBall (0 : ℝ) 1 := fun σ hσ => by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact hσ
  have hMy : ∀ y ∈ K, ∀ σ ∈ Icc (-1 : ℝ) 1, ‖gdensDeriv ch W b σ y‖ ≤ M := fun y hy σ hσ =>
    (hM0 (σ, y) ⟨hIcc σ hσ, hy⟩).trans (le_max_left _ _)
  have hM₂y : ∀ y ∈ K, ∀ σ ∈ Icc (-1 : ℝ) 1, ‖gdensDeriv2 ch W b σ y‖ ≤ M₂ := fun y hy σ hσ =>
    (hM₂0 (σ, y) ⟨hIcc σ hσ, hy⟩).trans (le_max_left _ _)
  have hCχy : ∀ y ∈ K, |χ (ch.φ y)| ≤ Cχ := fun y hy =>
    (by simpa using hCχ0 y hy : |χ (ch.φ y)| ≤ Cχ0).trans (le_max_left _ _)
  set L := 2 * M + 1
  have hL : 0 < L := by positivity
  -- the sublevel measure bound at `s = 0` (CKL-JS Corollary 2.2, `γ = 0`)
  obtain ⟨δ, hδ, r₀, hr₀, C, hC, hb⟩ := chart_uniform_sublevel_measure hN b hW hKc hKU μ
  have hb0 : ∀ r, 0 < r → r < r₀ →
      μ (K ∩ {y | ‖gdens ch W b 0 y‖ < r}) ≤ C * ENNReal.ofReal (r ^ Module.finrank ℂ V) :=
    fun r hr hrr => hb 0 (by simpa using hδ) r hr hrr
  -- the characteristic set is null
  have hV : 0 < Module.finrank ℂ V := by omega
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hnull := addHaar_cofG_zero_eq_zero hV (finrank_E_of_basis b) hN b μ
  have hae : ∀ᵐ y ∂(μ.restrict K), y ∈ K ∧ gdens ch W b 0 y ≠ 0 := by
    have h1 : ∀ᵐ y ∂μ, y ∉ {y | y ∈ ch.U ∧ cofG b ch.φ y = 0} :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [ae_restrict_mem hKm, ae_restrict_of_ae h1] with y hyK hy
    refine ⟨hyK, fun h0 => hy ⟨hKU hyK, ?_⟩⟩
    rw [← cofG_affFam b hWd (hKU hyK) 0, affFam_zero, Function.id_comp] at h0
    exact h0
  have hinv := integrableOn_inv_norm_gdens hn hN b hW hKc hKU
  haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
  -- integrability of the first derivative densities
  have hpdm := fun t => aestronglyMeasurable_pdensDeriv hW1 b hKm hKU μ t
  have hint : ∀ t, |t| ≤ 1 → IntegrableOn (fun y => χ (ch.φ y) * pdensDeriv ch W b t y) K μ := by
    intro t ht
    refine Integrable.mono' (integrable_const (Cχ * M))
      ((hw.aestronglyMeasurable hKm).mul (hpdm t)) ?_
    filter_upwards [ae_restrict_mem hKm] with y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hCχy y hy) ((abs_pdensDeriv_le ch W b t y).trans
      (hMy y hy t (abs_le.mp ht))) (abs_nonneg _) hCχ'
  set q : ℝ → E → ℝ := fun t y =>
    t⁻¹ * (χ (ch.φ y) * pdensDeriv ch W b t y - χ (ch.φ y) * pdensDeriv ch W b 0 y)
  have hqint : ∀ t, |t| ≤ 1 → IntegrableOn (q t) K μ := fun t ht =>
    ((hint t ht).sub (hint 0 (by simp))).const_mul t⁻¹
  have hIccn : Icc (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ∫ y in K, q t y ∂μ = t⁻¹ • ((fun s => ∫ y in K, χ (ch.φ y) * pdensDeriv ch W b s y ∂μ) (0 + t) -
        (fun s => ∫ y in K, χ (ch.φ y) * pdensDeriv ch W b s y ∂μ) 0) := by
    filter_upwards [hIccn] with t ht
    simp only [zero_add, smul_eq_mul, q]
    rw [← integral_sub (hint t (abs_le.mpr ht)) (hint 0 (by simp)), ← integral_const_mul]
  refine Tendsto.congr' hslope ?_
  -- splitting `K` at `{|G_0| = L|t|}`
  set A : ℝ → Set E := fun t => K ∩ {y | L * |t| ≤ ‖gdens ch W b 0 y‖}
  have hG0c : ContinuousOn (fun y => ‖gdens ch W b 0 y‖) K :=
    ((continuousOn_gdens_slice hW1 b 0).mono hKU).norm
  have hAm : ∀ t, MeasurableSet (A t) := fun t =>
    (hG0c.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Ici).measurableSet
  have hAK : ∀ t, A t ⊆ K := fun t => inter_subset_left
  have hsplit : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∫ y in K, (A t).indicator (q t) y ∂μ +
      ∫ y in K \ A t, q t y ∂μ = ∫ y in K, q t y ∂μ := by
    filter_upwards [hIccn] with t ht
    rw [integral_indicator (hAm t), Measure.restrict_restrict (hAm t),
      inter_eq_left.mpr (hAK t)]
    have := integral_inter_add_sdiff (hAm t) (hqint t (abs_le.mpr ht))
    rwa [inter_eq_right.mpr (hAK t)] at this
  refine Tendsto.congr' hsplit ?_
  rw [← add_zero (∫ y in K, χ (ch.φ y) * pdens2 ch W b 0 y ∂μ)]
  refine Tendsto.add ?_ ?_
  · -- dominated convergence on `{|G_0| ≥ L|t|}`
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => Cχ * (M₂ + 4 * M ^ 2 * ‖gdens ch W b 0 y‖⁻¹)) ?_ ?_ ?_ ?_
    · filter_upwards [hIccn] with t ht
      exact (((hint t (abs_le.mpr ht)).sub (hint 0 (by simp))).const_mul t⁻¹).aestronglyMeasurable.indicator
        (hAm t)
    · filter_upwards [hIccn, self_mem_nhdsWithin] with t ht ht0
      filter_upwards [hae] with y hy
      by_cases hyA : y ∈ A t
      · rw [indicator_of_mem hyA, Real.norm_eq_abs]
        have h1 := abs_pdensDeriv_sub_le b (hMy y hy.1) (hM₂y y hy.1) (abs_le.mpr ht)
          (by have := hyA.2; simp only [mem_ofPred_eq] at this; nlinarith [abs_nonneg t]) hy.2
        have ht0' : 0 < |t| := abs_pos.mpr ht0
        simp only [q]
        rw [← mul_sub, abs_mul, abs_mul, abs_inv]
        calc |t|⁻¹ * (|χ (ch.φ y)| * |pdensDeriv ch W b t y - pdensDeriv ch W b 0 y|)
            ≤ |t|⁻¹ * (Cχ * ((M₂ + 4 * M ^ 2 / ‖gdens ch W b 0 y‖) * |t|)) := by
              gcongr
              exact hCχy y hy.1
          _ = Cχ * (M₂ + 4 * M ^ 2 * ‖gdens ch W b 0 y‖⁻¹) := by
              field_simp
      · rw [indicator_of_notMem hyA, norm_zero]
        have := norm_nonneg (gdens ch W b 0 y)
        positivity
    · refine Integrable.const_mul ?_ _
      exact (integrable_const M₂).add (hinv.const_mul _)
    · filter_upwards [hae] with y hy
      have hd := ((hasDerivAt_pdensDeriv b hy.2).const_mul (χ (ch.φ y))).tendsto_slope_zero
      have hpos : 0 < ‖gdens ch W b 0 y‖ := norm_pos_iff.mpr hy.2
      have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), y ∈ A t := by
        have : ∀ᶠ t in 𝓝 (0 : ℝ), L * |t| < ‖gdens ch W b 0 y‖ := by
          have hc : Continuous fun t : ℝ => L * |t| := continuous_const.mul continuous_abs
          exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hpos))
        filter_upwards [nhdsWithin_le_nhds this] with t ht
        exact ⟨hy.1, le_of_lt ht⟩
      refine Tendsto.congr' ?_ hd
      filter_upwards [hev] with t ht
      rw [indicator_of_mem ht]
      simp only [q, zero_add, smul_eq_mul]
  · -- the thin set `{|G_0| < L|t|}` contributes `O(|t|^{n−1})`
    set n := Module.finrank ℂ V
    have hr : Metric.ball (0 : ℝ) (r₀ / L) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (div_pos hr₀ hL)
    refine squeeze_zero_norm' (a := fun t => Cχ * (2 * M) * C.toReal * L ^ n * |t| ^ (n - 1)) ?_ ?_
    · filter_upwards [hIccn, self_mem_nhdsWithin, nhdsWithin_le_nhds hr] with t ht ht0 htr
      have ht0' : 0 < |t| := abs_pos.mpr ht0
      have hLt : L * |t| < r₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ hL] at htr; linarith
      have hset : K \ A t ⊆ K ∩ {y | ‖gdens ch W b 0 y‖ < L * |t|} := by
        rintro y ⟨hyK, hyA⟩
        refine ⟨hyK, ?_⟩
        show ‖gdens ch W b 0 y‖ < L * |t|
        by_contra hc
        exact hyA ⟨hyK, (not_lt.mp hc : L * |t| ≤ ‖gdens ch W b 0 y‖)⟩
      have hmeas : μ (K \ A t) ≤ C * ENNReal.ofReal ((L * |t|) ^ n) :=
        (measure_mono hset).trans (hb0 _ (by positivity) hLt)
      have hfin : μ (K \ A t) < ⊤ := (measure_mono sdiff_subset).trans_lt hKc.measure_lt_top
      have hq : ∀ y ∈ K \ A t, ‖q t y‖ ≤ |t|⁻¹ * (Cχ * (2 * M)) := by
        intro y hy
        simp only [q, Real.norm_eq_abs]
        rw [← mul_sub, abs_mul, abs_mul, abs_inv]
        gcongr
        · exact hCχy y hy.1
        · calc |pdensDeriv ch W b t y - pdensDeriv ch W b 0 y|
              ≤ |pdensDeriv ch W b t y| + |pdensDeriv ch W b 0 y| := abs_sub _ _
            _ ≤ M + M := add_le_add ((abs_pdensDeriv_le ch W b t y).trans
                  (hMy y hy.1 t (abs_le.mp (abs_le.mpr ht))))
                ((abs_pdensDeriv_le ch W b 0 y).trans (hMy y hy.1 0 (by norm_num)))
            _ = 2 * M := by ring
      have h1 := norm_setIntegral_le_of_norm_le_const hfin hq
      refine h1.trans ?_
      have h2 : μ.real (K \ A t) ≤ C.toReal * (L * |t|) ^ n := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hmeas
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
      have hn1 : n = (n - 1) + 1 := by omega
      calc |t|⁻¹ * (Cχ * (2 * M)) * μ.real (K \ A t)
          ≤ |t|⁻¹ * (Cχ * (2 * M)) * (C.toReal * (L * |t|) ^ n) := by
            gcongr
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

end Second

/-! ### `P_c` along `Id + sW`: differentiable near `0`, twice differentiable at `0` -/

namespace HPerimeterData

variable {ι : Type*} {c : ι → C2Chart E S} (σ : HPerimeterData S c)

/-- **(V1), perimeter, near `s = 0`** (CKL-JS Proposition 2.6): for a `C²` field `W`,
`s ↦ P_c(Id + sW)` is differentiable at every `s₀` near `0`, with derivative
`Σ_ℓ ∫ υ_ℓ ⟨Ĝ_{s₀}, ∂_sG_{s₀}⟩` under the integral sign (`n ≥ 1`). -/
theorem eventually_hasDerivAt_Pc_affFam (hV : 0 < Module.finrank ℂ V)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {N : V × ℝ → V × ℝ}
    (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 2 W) :
    ∀ᶠ s₀ in 𝓝 (0 : ℝ), HasDerivAt (fun s => σ.Pc b (affFam W s))
      (∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * pdensDeriv (c i) W b s₀ y ∂b.addHaar) s₀ := by
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hfun : (fun s => σ.Pc b (affFam W s)) = fun s => ∑ i ∈ σ.s, ∫ y in (c i).U,
      σ.χ i ((c i).φ y) * ‖gdens (c i) W b s y‖ ∂b.addHaar := by
    funext s
    refine Finset.sum_congr rfl fun i _ => ?_
    refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
    rw [cofG_affFam b hWd hy]
  rw [hfun]
  have hK : ∀ i ∈ σ.s, ∀ᶠ s₀ in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => ∫ y in (c i).U, σ.χ i ((c i).φ y) * ‖gdens (c i) W b s y‖ ∂b.addHaar)
        (∫ y in (c i).U, σ.χ i ((c i).φ y) * pdensDeriv (c i) W b s₀ y ∂b.addHaar) s₀ := by
    intro i hi
    obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
    obtain ⟨δ, hδ, hnull⟩ := chart_uniform_null hV (hN.chart i) b hW hKc hKU b.addHaar
    have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
    filter_upwards [hball] with s₀ hs₀
    have hs : |s₀| < δ := by simpa [Real.dist_eq] using hs₀
    exact hasDerivAt_chart_Pc_at b (hW.of_le (by norm_num)) (σ.continuous i) (σ.nonneg i)
      hKc hKU hK0 (hnull s₀ hs)
  filter_upwards [(Filter.eventually_all_finset σ.s).mpr hK] with s₀ hs₀
  exact HasDerivAt.fun_sum fun i hi => hs₀ i hi

/-- **(V1)–(V2), perimeter, second derivative at `0`** (CKL-JS Proposition 2.6, the second derivative of |G|;
`n ≥ 2`, `W ∈ C²`): the derivative of `s ↦ P_c(Id + sW)` is differentiable at `0`, with
`d²/ds²|₀ P_c(Id + sW) = Σ_ℓ ∫ υ_ℓ (|Π_G ∂_sG|²/|G| + ⟨Ĝ, ∂_s²G⟩)` (density defined off `{G = 0}`). -/
theorem hasDerivAt_deriv_Pc_affFam (hn : 2 ≤ Module.finrank ℂ V)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {N : V × ℝ → V × ℝ}
    (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 2 W) :
    HasDerivAt (deriv fun s => σ.Pc b (affFam W s))
      (∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * pdens2 (c i) W b 0 y ∂b.addHaar) 0 := by
  have hev := σ.eventually_hasDerivAt_Pc_affFam (by omega) b hN hW
  have hderiv : (deriv fun s => σ.Pc b (affFam W s)) =ᶠ[𝓝 0] fun s₀ => ∑ i ∈ σ.s,
      ∫ y in (c i).U, σ.χ i ((c i).φ y) * pdensDeriv (c i) W b s₀ y ∂b.addHaar := by
    filter_upwards [hev] with s₀ h using h.deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hderiv
  refine HasDerivAt.fun_sum fun i hi => ?_
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  exact hasDerivAt_chart_Pc_deriv hn b (hN.chart i) hW (σ.continuous i) hKc hKU hK0

end HPerimeterData

/-! ### `V_c` along `Id + sU`: second derivative -/

section VolumeSecond

variable (ch : C2Chart E S) (U : V × ℝ → V × ℝ) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- `∂_s²` of the volume density of `(Id + sU)∘φ`. -/
def vdensDeriv2 (s : ℝ) (y : E) : ℝ :=
  2 * (U (ch.φ y)).2 * fderiv ℝ detP (vA ch b y + s • vB ch U b y) (vB ch U b y) +
    ((ch.φ y).2 + s * (U (ch.φ y)).2) *
      fderiv ℝ (fderiv ℝ detP) (vA ch b y + s • vB ch U b y) (vB ch U b y) (vB ch U b y)

variable {ch U}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma hasDerivAt_vdensDeriv (s : ℝ) (y : E) :
    HasDerivAt (fun s => vdensDeriv ch U b s y) (vdensDeriv2 ch U b s y) s := by
  have h1 : HasDerivAt (fun s => (ch.φ y).2 + s * (U (ch.φ y)).2) (U (ch.φ y)).2 s := by
    simpa using ((hasDerivAt_id s).mul_const (U (ch.φ y)).2).const_add (ch.φ y).2
  have hlin : HasDerivAt (fun s : ℝ => vA ch b y + s • vB ch U b y) (vB ch U b y) s := by
    simpa using ((hasDerivAt_id s).smul_const (vB ch U b y)).const_add (vA ch b y)
  have hdet : HasDerivAt (fun s => detP (vA ch b y + s • vB ch U b y))
      (fderiv ℝ detP (vA ch b y + s • vB ch U b y) (vB ch U b y)) s :=
    ((contDiff_detP (n := 1)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hlin
  have hD : Differentiable ℝ (fderiv ℝ (detP (k := Module.finrank ℝ V))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDd := ((hD _).hasFDerivAt.comp_hasDerivAt s hlin).clm_apply
    (hasDerivAt_const s (vB ch U b y))
  simp only [zero_apply, map_zero, add_zero] at hDd
  have := (hdet.const_mul (U (ch.φ y)).2).add (h1.mul hDd)
  refine HasDerivAt.congr_deriv (f := fun s => vdensDeriv ch U b s y) this ?_
  simp only [vdensDeriv2, Function.comp_apply]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuousOn_vdensDeriv2 (hU : ContDiff ℝ 1 U) :
    ContinuousOn (fun q : ℝ × E => vdensDeriv2 ch U b q.1 q.2) (univ ×ˢ ch.U) := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have hUφ : ContinuousOn (fun y => U (ch.φ y)) ch.U := hU.continuous.comp_continuousOn hφ
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  have hA := (continuousOn_vA (ch := ch) b).comp h2 hmap
  have hB := (continuousOn_vB (ch := ch) b hU).comp h2 hmap
  have hφ2 := hφ.comp h2 hmap
  have hU2 := hUφ.comp h2 hmap
  have hM : ContinuousOn (fun q : ℝ × E => vA ch b q.2 + q.1 • vB ch U b q.2) (univ ×ˢ ch.U) :=
    hA.add (continuousOn_fst.smul hB)
  have hDdet : ContinuousOn (fun q : ℝ × E => fderiv ℝ detP (vA ch b q.2 + q.1 • vB ch U b q.2))
      (univ ×ˢ ch.U) :=
    ((contDiff_detP (n := 1)).continuous_fderiv (by norm_num)).comp_continuousOn hM
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (detP (k := Module.finrank ℝ V)))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact ((continuousOn_const.mul hU2.snd).mul (hDdet.clm_apply hB)).add
    ((hφ2.snd.add (continuousOn_fst.mul hU2.snd)).mul
      (((hDD.comp_continuousOn hM).clm_apply hB).clm_apply hB))

end VolumeSecond

namespace HPerimeterData

variable {ι : Type*} {c : ι → C2Chart E S} (σ : HPerimeterData S c)

/-- **(V1), volume, second derivative**: `s ↦ V_c(Id + sU)` is twice differentiable (every `s₀`),
the derivatives under the integral sign (`U ∈ C¹`). -/
theorem hasDerivAt_deriv_Vc_affFam (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U)
    (s₀ : ℝ) :
    HasDerivAt (deriv fun s => σ.Vc b N (affFam U s))
      (∑ i ∈ σ.s, ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) *
        vdensDeriv2 (c i) U b s₀ y ∂b.addHaar) s₀ := by
  have hderiv : (deriv fun s => σ.Vc b N (affFam U s)) = fun s₁ => ∑ i ∈ σ.s, ∫ y in (c i).U,
      (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vdensDeriv (c i) U b s₁ y ∂b.addHaar := by
    funext s₁; exact (σ.hasDerivAt_Vc_affFam b hN hU s₁).deriv
  rw [hderiv]
  refine HasDerivAt.fun_sum fun i hi => ?_
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  have hw : ContinuousOn (fun y => σ.χ i ((c i).φ y) * orientC (c i) N b y) K :=
    (((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mul
      (continuousOn_orientC (hN.chart i) b)).mono hKU
  have hvd := continuousOn_vdensDeriv (ch := c i) b hU
  refine hasDerivAt_setIntegral_of_compact (c i).isOpen.measurableSet hKc hKU hw
    (fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]) one_pos ?_
    (fun s _ y _ => hasDerivAt_vdensDeriv b s y) ?_
  · intro s _
    have h1 : ContinuousOn (fun y : E => ((s, y) : ℝ × E)) (c i).U :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h2 := hvd.comp h1 (fun y hy => (⟨mem_univ _, hy⟩ : (s, y) ∈ univ ×ˢ (c i).U))
    have h3 : ContinuousOn (fun y => vdensDeriv (c i) U b s y) (c i).U := h2
    exact h3.mono hKU
  · exact (continuousOn_vdensDeriv2 (ch := c i) b hU).mono (prod_mono (subset_univ _) hKU)

end HPerimeterData

/-! ### The volume-preserving family: second derivative at `0` -/

namespace HPerimeterData

variable {ι : Type*} {c : ι → C2Chart E S} (σ : HPerimeterData S c)

/-- The volume correction `λ(s)` is twice differentiable at `0` (its derivative is differentiable at
`0`), for `U ∈ C¹` and `V_c(Id) > 0`. -/
theorem differentiableAt_deriv_volCorr (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U)
    (h0 : 0 < σ.Vc b N id) : DifferentiableAt ℝ (deriv (σ.volCorr b N U)) 0 := by
  set Vf : ℝ → ℝ := fun s => σ.Vc b N (affFam U s)
  set V0 := σ.Vc b N id
  set k : ℝ := 1 / ((Module.finrank ℝ V : ℝ) + 2)
  have hVd : ∀ s, HasDerivAt Vf (deriv Vf s) s := fun s =>
    (σ.hasDerivAt_Vc_affFam b hN hU s).differentiableAt.hasDerivAt
  have hV'd : DifferentiableAt ℝ (deriv Vf) 0 :=
    (σ.hasDerivAt_deriv_Vc_affFam b hN hU 0).differentiableAt
  have hV00 : Vf 0 = V0 := by simp [Vf, V0, affFam_zero]
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < Vf s :=
    (hVd 0).continuousAt.eventually (lt_mem_nhds (by rw [hV00]; exact h0))
  -- near `0`, `λ' = k (V0/V)^{k−1} · (−V0 V'/V²)`
  set l1 : ℝ → ℝ := fun s => -(V0 * deriv Vf s) / Vf s ^ 2 * k * (V0 / Vf s) ^ (k - 1)
  have hl : ∀ s, 0 < Vf s → HasDerivAt (σ.volCorr b N U) (l1 s) s := by
    intro s hs
    have hq : HasDerivAt (fun s => V0 / Vf s) (-(V0 * deriv Vf s) / Vf s ^ 2) s := by
      have := ((hVd s).inv hs.ne').const_mul V0
      have e : (fun s => V0 / Vf s) = fun y => V0 * (Vf)⁻¹ y := by
        funext s; simp [div_eq_mul_inv]
      rw [e]
      exact this.congr_deriv (by field_simp)
    exact hq.rpow_const (p := k) (Or.inl (div_pos h0 hs).ne')
  have hderiv : deriv (σ.volCorr b N U) =ᶠ[𝓝 0] l1 := by
    filter_upwards [hpos] with s hs using (hl s hs).deriv
  rw [hderiv.differentiableAt_iff]
  have hVd0 : DifferentiableAt ℝ Vf 0 := (hVd 0).differentiableAt
  have hV0 : Vf 0 ≠ 0 := by rw [hV00]; exact h0.ne'
  refine ((((differentiableAt_const _).mul hV'd).neg.div (hVd0.pow 2)
    (pow_ne_zero 2 hV0)).mul_const k).mul ?_
  exact ((differentiableAt_const _).div hVd0 hV0).rpow_const
    (Or.inl (div_ne_zero h0.ne' hV0))

/-- **Second variation along the volume-preserving family** (proof of CKL-RIG Lemma 3.1, (V3) for the
families of `VPStable`): for `U ∈ C²` with `δV[U] = 0`, `n ≥ 2` and `|Ω| = V_c(Id) > 0`, the derivative
of `s ↦ P_c(Ψ_s)`, `Ψ_s = δ_{λ(s)}∘(Id + sU)`, is differentiable at `0`, and
`d²/ds²|₀ P_c(Ψ_s) = (2n+1) λ''(0) P₀(Σ) + d²/ds²|₀ P_c(Id + sU)`. So the second condition of
`VPStable` is a genuine second derivative. -/
theorem hasDerivAt_deriv_Pc_vpFamily (hn : 2 ≤ Module.finrank ℂ V)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {N : V × ℝ → V × ℝ}
    (hN : IsUnitNormal S c N) {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 2 U)
    (h0 : 0 < σ.Vc b N id) (hδ : σ.deltaV b N U = 0) :
    HasDerivAt (deriv fun s => σ.Pc b (σ.vpFamily b N U s))
      (((Module.finrank ℝ V : ℝ) + 1) * deriv (deriv (σ.volCorr b N U)) 0 * σ.Pc b id +
        deriv (deriv fun s => σ.Pc b (affFam U s)) 0) 0 := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  set Vf : ℝ → ℝ := fun s => σ.Vc b N (affFam U s)
  set P : ℝ → ℝ := fun s => σ.Pc b (affFam U s)
  set lam := σ.volCorr b N U
  have hVd : ∀ s, HasDerivAt Vf (deriv Vf s) s := fun s =>
    (σ.hasDerivAt_Vc_affFam b hN hU1 s).differentiableAt.hasDerivAt
  have hV00 : Vf 0 = σ.Vc b N id := by simp [Vf, affFam_zero]
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < Vf s :=
    (hVd 0).continuousAt.eventually (lt_mem_nhds (by rw [hV00]; exact h0))
  -- `λ` is differentiable near `0`
  have hlamd : ∀ s, 0 < Vf s → DifferentiableAt ℝ lam s := by
    intro s hs
    have hq : DifferentiableAt ℝ (fun s => σ.Vc b N id / Vf s) s :=
      (differentiableAt_const _).div (hVd s).differentiableAt hs.ne'
    exact hq.rpow_const (Or.inl (div_pos h0 hs).ne')
  have hPev := σ.eventually_hasDerivAt_Pc_affFam (by omega) b hN hU
  -- `P_c(Ψ_s) = λ(s)^{m+1} P(s)` near `0`
  have hfun : (fun s => σ.Pc b (σ.vpFamily b N U s)) =ᶠ[𝓝 0] fun s => lam s ^ (𝔪 + 1) * P s := by
    filter_upwards [hpos] with s hs using σ.Pc_vpFamily b N hUd h0 hs
  have hderiv : (deriv fun s => σ.Pc b (σ.vpFamily b N U s)) =ᶠ[𝓝 0]
      fun s => ((𝔪 + 1 : ℕ) : ℝ) * lam s ^ 𝔪 * deriv lam s * P s + lam s ^ (𝔪 + 1) * deriv P s := by
    have h1 := hfun.deriv
    filter_upwards [h1, hpos, hPev] with s hs hVs hPs
    rw [hs]
    have hl := (hlamd s hVs).hasDerivAt
    have := (hl.pow (𝔪 + 1)).mul hPs.differentiableAt.hasDerivAt
    refine this.deriv.trans ?_
    simp only [Nat.add_sub_cancel, Pi.pow_apply]
    rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ hderiv
  -- derivatives at `0`
  have hlam0 : lam 0 = 1 := σ.volCorr_zero b h0
  have hlam1 : deriv lam 0 = 0 := by
    rw [(σ.hasDerivAt_volCorr b h0 (hVd 0)).deriv]
    have : deriv Vf 0 = 0 := hδ
    rw [this]; simp
  have hlamD : HasDerivAt lam (deriv lam 0) 0 :=
    (hlamd 0 (by rw [hV00]; exact h0)).hasDerivAt
  have hlamD2 : HasDerivAt (deriv lam) (deriv (deriv lam) 0) 0 :=
    (σ.differentiableAt_deriv_volCorr b hN hU1 h0).hasDerivAt
  have hPD : HasDerivAt P (deriv P 0) 0 := hPev.self_of_nhds.differentiableAt.hasDerivAt
  have hPD2 : HasDerivAt (deriv P) (deriv (deriv P) 0) 0 :=
    (σ.hasDerivAt_deriv_Pc_affFam hn b hN hU).differentiableAt.hasDerivAt
  have hE := ((((hlamD.pow 𝔪).const_mul ((𝔪 + 1 : ℕ) : ℝ)).mul hlamD2).mul hPD).add
    ((hlamD.pow (𝔪 + 1)).mul hPD2)
  refine HasDerivAt.congr_deriv (f := fun s => ((𝔪 + 1 : ℕ) : ℝ) * lam s ^ 𝔪 * deriv lam s * P s +
    lam s ^ (𝔪 + 1) * deriv P s) hE ?_
  have hP0 : P 0 = σ.Pc b id := by simp [P, affFam_zero]
  simp only [Pi.pow_apply, Pi.mul_apply, hlam0, hlam1, hP0, one_pow, mul_zero, zero_mul, add_zero,
    zero_add, mul_one]
  push_cast
  ring

/-- At `δV[U] = 0`: `λ''(0) = −V''(0)/((2n+2)|Ω|)`, `V(s) = V_c(Id + sU)`. -/
theorem hasDerivAt_deriv_volCorr (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U)
    (h0 : 0 < σ.Vc b N id) (hδ : σ.deltaV b N U = 0) :
    HasDerivAt (deriv (σ.volCorr b N U))
      (-(deriv (deriv fun s => σ.Vc b N (affFam U s)) 0 /
        (((Module.finrank ℝ V : ℝ) + 2) * σ.Vc b N id))) 0 := by
  set Vf : ℝ → ℝ := fun s => σ.Vc b N (affFam U s)
  set V0 := σ.Vc b N id
  set k : ℝ := 1 / ((Module.finrank ℝ V : ℝ) + 2)
  have hVd : ∀ s, HasDerivAt Vf (deriv Vf s) s := fun s =>
    (σ.hasDerivAt_Vc_affFam b hN hU s).differentiableAt.hasDerivAt
  have hV'd : HasDerivAt (deriv Vf) (deriv (deriv Vf) 0) 0 :=
    (σ.hasDerivAt_deriv_Vc_affFam b hN hU 0).differentiableAt.hasDerivAt
  have hV00 : Vf 0 = V0 := by simp [Vf, V0, affFam_zero]
  have hV10 : deriv Vf 0 = 0 := hδ
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < Vf s :=
    (hVd 0).continuousAt.eventually (lt_mem_nhds (by rw [hV00]; exact h0))
  set l1 : ℝ → ℝ := fun s => -(V0 * deriv Vf s) / Vf s ^ 2 * k * (V0 / Vf s) ^ (k - 1)
  have hl : ∀ s, 0 < Vf s → HasDerivAt (σ.volCorr b N U) (l1 s) s := by
    intro s hs
    have hq : HasDerivAt (fun s => V0 / Vf s) (-(V0 * deriv Vf s) / Vf s ^ 2) s := by
      have := ((hVd s).inv hs.ne').const_mul V0
      have e : (fun s => V0 / Vf s) = fun y => V0 * (Vf)⁻¹ y := by
        funext s; simp [div_eq_mul_inv]
      rw [e]
      exact this.congr_deriv (by field_simp)
    exact hq.rpow_const (p := k) (Or.inl (div_pos h0 hs).ne')
  have hderiv : deriv (σ.volCorr b N U) =ᶠ[𝓝 0] l1 := by
    filter_upwards [hpos] with s hs using (hl s hs).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hderiv
  have hV0 : Vf 0 ≠ 0 := by rw [hV00]; exact h0.ne'
  have hA : HasDerivAt (fun s => -(V0 * deriv Vf s) / Vf s ^ 2)
      ((-(V0 * deriv (deriv Vf) 0) * Vf 0 ^ 2 - -(V0 * deriv Vf 0) * (↑2 * Vf 0 ^ (2 - 1) *
        deriv Vf 0)) / (Vf 0 ^ 2) ^ 2) 0 :=
    ((hV'd.const_mul V0).neg).div ((hVd 0).pow 2) (pow_ne_zero 2 hV0)
  have hB : HasDerivAt (fun s => (V0 / Vf s) ^ (k - 1)) _ 0 :=
    (((hasDerivAt_const (0 : ℝ) V0).div (hVd 0) hV0)).rpow_const (p := k - 1)
      (Or.inl (div_ne_zero h0.ne' hV0))
  have hC := (hA.mul_const k).mul hB
  refine HasDerivAt.congr_deriv (f := l1) hC ?_
  rw [hV10, hV00]
  simp only [mul_zero, neg_zero, zero_mul, sub_zero, zero_div, add_zero, div_self h0.ne',
    Real.one_rpow, mul_one, k]
  field_simp

/-- **CKL-RIG Lemma 3.1, second part, for the families of `VPStable`**: along `Ψ_s = δ_{λ(s)}∘(Id+sU)`
with `δV[U] = 0`, `d²/ds²|₀ P_c(Ψ_s) = d²/ds²|₀ P_c(Id+sU) − h · d²/ds²|₀ V_c(Id+sU)` with
`h = (2n+1)P₀(Σ)/((2n+2)|Ω|)` (CKL-RIG Lemma 3.1), i.e. the second variation of `𝓕_h = P₀ − hV` along the
affine family (`Hess_h(U,U)` for smooth `U`; the acceleration of `Id + sU` vanishes). -/
theorem hasDerivAt_deriv_Pc_vpFamily_eq (hn : 2 ≤ Module.finrank ℂ V)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {N : V × ℝ → V × ℝ}
    (hN : IsUnitNormal S c N) {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 2 U)
    (h0 : 0 < σ.Vc b N id) (hδ : σ.deltaV b N U = 0) :
    HasDerivAt (deriv fun s => σ.Pc b (σ.vpFamily b N U s))
      (deriv (deriv fun s => σ.Pc b (affFam U s)) 0 -
        ((Module.finrank ℝ V : ℝ) + 1) * σ.Pc b id / (((Module.finrank ℝ V : ℝ) + 2) * σ.Vc b N id) *
          deriv (deriv fun s => σ.Vc b N (affFam U s)) 0) 0 := by
  have h := σ.hasDerivAt_deriv_Pc_vpFamily hn b hN hU h0 hδ
  rw [(σ.hasDerivAt_deriv_volCorr b hN (hU.of_le (by norm_num)) h0 hδ).deriv] at h
  refine h.congr_deriv ?_
  field_simp
  ring

/-- **`VPStable` gives the stability inequality** (CKL-RIG Lemma 3.1, second part, for smooth compactly
supported `U`): if `Σ` is volume-preserving stable (`VPStable`), `n ≥ 2` and `|Ω| = V_c(Id) > 0`, then for
every smooth compactly supported `U` with `δV[U] = 0`,
`d²/ds²|₀ P_c(Id + sU) − h · d²/ds²|₀ V_c(Id + sU) ≥ 0`, `h = (2n+1)P₀(Σ)/((2n+2)|Ω|)`. -/
theorem VPStable.second_variation_nonneg (hn : 2 ≤ Module.finrank ℂ V)
    {b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E} {N : V × ℝ → V × ℝ}
    (hst : σ.VPStable b N) (hN : IsUnitNormal S c N) (h0 : 0 < σ.Vc b N id)
    {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hδ : σ.deltaV b N U = 0) :
    0 ≤ deriv (deriv fun s => σ.Pc b (affFam U s)) 0 -
        ((Module.finrank ℝ V : ℝ) + 1) * σ.Pc b id / (((Module.finrank ℝ V : ℝ) + 2) * σ.Vc b N id) *
          deriv (deriv fun s => σ.Vc b N (affFam U s)) 0 := by
  have h := (σ.hasDerivAt_deriv_Pc_vpFamily_eq hn b hN (hU.of_le (WithTop.coe_le_coe.mpr le_top))
    h0 hδ).deriv
  rw [← h]
  exact (hst U hU hc hδ).2

end HPerimeterData

end PansuC2
