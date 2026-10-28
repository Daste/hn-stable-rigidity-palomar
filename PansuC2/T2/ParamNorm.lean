/-
T2, step R5 (part 1): **differentiation of `τ ↦ ∫_K w |g(τ, ·)|`** for an abstract one-parameter
family `g : ℝ → E → F` of vector-valued densities (CKL-JS §2, CKL-JS Proposition 2.6, for nonlinear
families).

This is the abstract core of `hasDerivAt_chart_Pc_at` and `hasDerivAt_chart_Pc_deriv`
(which are stated for the affine family `Id + sW` only): the proofs use only
* `τ ↦ g(τ, y)` twice differentiable, with `g, ∂_τ g, ∂_τ² g` jointly continuous on `ℝ × K`,
* the zero set of `g(τ₀, ·)` in `K` is null (first derivative at `τ₀`),
* at `τ = 0`: the sublevel bound `|K ∩ {|g(0,·)| < r}| ≤ C r^m` with `m ≥ 2` and
  `|g(0,·)|⁻¹ ∈ L¹(K)` (second derivative at `0`).
For the chart densities of a deformed hypersurface these hypotheses follow from the rank bound at
characteristic points (`chart_rank_cofG`) and the abstract uniform sublevel bound
(`uniform_sublevel`), see `T2/NonlinearChart.lean`.
-/
module

public import Mathlib

@[expose] public section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal NNReal

noncomputable section

namespace PansuC2

namespace ParamNorm

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Pointwise densities -/

section Pointwise

variable (g g1 g2 : ℝ → E → F)

/-- The `τ`-derivative of `|g|` where `g ≠ 0`: `⟨ĝ, ∂_τ g⟩`. -/
def pd (τ : ℝ) (y : E) : ℝ := inner ℝ (g τ y) (g1 τ y) / ‖g τ y‖

/-- The second `τ`-derivative of `|g|` where `g ≠ 0`:
`(|∂g|² + ⟨g, ∂²g⟩)/|g| − ⟨g, ∂g⟩²/|g|³ = |Π_g ∂g|²/|g| + ⟨ĝ, ∂²g⟩`. -/
def p2 (τ : ℝ) (y : E) : ℝ :=
  (‖g1 τ y‖ ^ 2 + inner ℝ (g τ y) (g2 τ y)) / ‖g τ y‖ -
    inner ℝ (g τ y) (g1 τ y) ^ 2 / ‖g τ y‖ ^ 3

variable {g g1 g2}

lemma hasDerivAt_norm {τ : ℝ} {y : E} (h : HasDerivAt (fun τ => g τ y) (g1 τ y) τ)
    (h0 : g τ y ≠ 0) : HasDerivAt (fun τ => ‖g τ y‖) (pd g g1 τ y) τ := by
  have hsq : HasDerivAt (fun τ => ‖g τ y‖ ^ 2) (2 * inner ℝ (g τ y) (g1 τ y)) τ := by
    simpa using h.norm_sq
  have hpos : ‖g τ y‖ ^ 2 ≠ 0 := by positivity
  have := hsq.sqrt hpos
  have e : (fun τ => Real.sqrt (‖g τ y‖ ^ 2)) = fun τ => ‖g τ y‖ := by
    funext τ; exact Real.sqrt_sq (norm_nonneg _)
  rw [e] at this
  convert this using 1
  rw [pd, Real.sqrt_sq (norm_nonneg _)]
  field_simp

lemma hasDerivAt_pd {τ : ℝ} {y : E} (h : HasDerivAt (fun τ => g τ y) (g1 τ y) τ)
    (h' : HasDerivAt (fun τ => g1 τ y) (g2 τ y) τ) (h0 : g τ y ≠ 0) :
    HasDerivAt (fun τ => pd g g1 τ y) (p2 g g1 g2 τ y) τ := by
  have hnum : HasDerivAt (fun τ => inner ℝ (g τ y) (g1 τ y))
      (inner ℝ (g1 τ y) (g1 τ y) + inner ℝ (g τ y) (g2 τ y)) τ := by
    have := h.inner ℝ h'
    convert this using 1
    ring
  have hden := hasDerivAt_norm h h0
  have hpos : ‖g τ y‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hq := hnum.div hden hpos
  refine HasDerivAt.congr_deriv (f := fun τ => pd g g1 τ y) hq ?_
  simp only [p2, pd, real_inner_self_eq_norm_sq]
  field_simp

lemma abs_pd_le (τ : ℝ) (y : E) : |pd g g1 τ y| ≤ ‖g1 τ y‖ := by
  rw [pd, abs_div, abs_norm]
  rcases eq_or_ne (g τ y) 0 with h | h
  · simp [h]
  · rw [div_le_iff₀ (norm_pos_iff.mpr h), mul_comm]
    exact abs_real_inner_le_norm _ _

lemma abs_p2_le (τ : ℝ) (y : E) :
    |p2 g g1 g2 τ y| ≤ ‖g2 τ y‖ + 2 * ‖g1 τ y‖ ^ 2 / ‖g τ y‖ := by
  set G := g τ y
  set G1 := g1 τ y
  set G2 := g2 τ y
  rcases eq_or_ne G 0 with h | h
  · have h' : g τ y = 0 := h
    have : p2 g g1 g2 τ y = 0 := by simp [p2, h']
    rw [this, abs_zero]
    positivity
  have hp : 0 < ‖G‖ := norm_pos_iff.mpr h
  have c1 : |inner ℝ G G2| ≤ ‖G‖ * ‖G2‖ := abs_real_inner_le_norm _ _
  have c2 : inner ℝ G G1 ^ 2 ≤ ‖G‖ ^ 2 * ‖G1‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
      (le_of_abs_le (abs_real_inner_le_norm _ _)))
  have e : p2 g g1 g2 τ y = ‖G1‖ ^ 2 / ‖G‖ + inner ℝ G G2 / ‖G‖ - inner ℝ G G1 ^ 2 / ‖G‖ ^ 3 := by
    simp only [G, G1, G2, p2]; ring
  rw [e]
  have h1 : |inner ℝ G G2 / ‖G‖| ≤ ‖G2‖ := by
    rw [abs_div, abs_norm, div_le_iff₀ hp]; linarith
  have h2 : 0 ≤ inner ℝ G G1 ^ 2 / ‖G‖ ^ 3 := by positivity
  have h3 : inner ℝ G G1 ^ 2 / ‖G‖ ^ 3 ≤ ‖G1‖ ^ 2 / ‖G‖ := by
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith [c2, hp]
  have h4 : 0 ≤ ‖G1‖ ^ 2 / ‖G‖ := by positivity
  have h5 : 2 * ‖G1‖ ^ 2 / ‖G‖ = 2 * (‖G1‖ ^ 2 / ‖G‖) := by ring
  rw [h5]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- Away from `{|g(0,·)| < 2M|τ|}` the difference quotient of the first derivative density is
bounded by `M₂ + 4M²/|g(0,·)|` (`M`, `M₂` bound `|∂g|`, `|∂²g|` for `|σ| ≤ 1`). -/
lemma abs_pd_sub_le {y : E} {M M₂ : ℝ}
    (hg : ∀ σ, HasDerivAt (fun τ => g τ y) (g1 σ y) σ)
    (hg1 : ∀ σ, HasDerivAt (fun τ => g1 τ y) (g2 σ y) σ)
    (hM : ∀ σ ∈ Icc (-1 : ℝ) 1, ‖g1 σ y‖ ≤ M)
    (hM₂ : ∀ σ ∈ Icc (-1 : ℝ) 1, ‖g2 σ y‖ ≤ M₂) {s : ℝ} (hs : |s| ≤ 1)
    (hL : 2 * M * |s| ≤ ‖g 0 y‖) (h0 : g 0 y ≠ 0) :
    |pd g g1 s y - pd g g1 0 y| ≤ (M₂ + 4 * M ^ 2 / ‖g 0 y‖) * |s| := by
  set g0 := ‖g 0 y‖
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
  have hG : ∀ σ ∈ uIcc 0 s, g0 / 2 ≤ ‖g σ y‖ := by
    intro σ hσ
    have hmv := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ => g σ y) (f' := fun σ => g1 σ y)
      (fun x _ => (hg x).hasDerivWithinAt) (fun x hx => hM x (hI hx))
      left_mem_uIcc hσ
    simp only [sub_zero, Real.norm_eq_abs] at hmv
    have h1 : ‖g 0 y‖ - ‖g σ y‖ ≤ M * |σ| := by
      have := norm_sub_norm_le (g 0 y) (g σ y)
      rw [norm_sub_rev] at this
      linarith
    have h2 : M * |σ| ≤ M * |s| := mul_le_mul_of_nonneg_left (hσs σ hσ) hM0
    linarith
  have hne : ∀ σ ∈ uIcc 0 s, g σ y ≠ 0 := fun σ hσ h => by
    have := hG σ hσ; rw [h, norm_zero] at this; linarith
  have hbound : ∀ σ ∈ uIcc 0 s, ‖p2 g g1 g2 σ y‖ ≤ M₂ + 4 * M ^ 2 / g0 := by
    intro σ hσ
    rw [Real.norm_eq_abs]
    refine (abs_p2_le σ y).trans ?_
    have h1 := hM₂ σ (hI hσ)
    have h2 := hM σ (hI hσ)
    have h3 := hG σ hσ
    have hpos : 0 < ‖g σ y‖ := by linarith
    have h4 : 2 * ‖g1 σ y‖ ^ 2 / ‖g σ y‖ ≤ 4 * M ^ 2 / g0 := by
      rw [div_le_div_iff₀ hpos hg0]
      have : ‖g1 σ y‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg M, norm_nonneg (g1 σ y)]
    linarith
  have hmv := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ => pd g g1 σ y) (f' := fun σ => p2 g g1 g2 σ y)
    (fun x hx => (hasDerivAt_pd (hg x) (hg1 x) (hne x hx)).hasDerivWithinAt) hbound
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using hmv

end Pointwise

/-! ### Differentiation under the integral sign -/

section Integral

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {g g1 g2 : ℝ → E → F} {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {K : Set E} {w : E → ℝ}

/-- The standing hypotheses on the family on a compact set `K`: `τ ↦ g(τ, y)` is twice
differentiable with derivatives `g1`, `g2`, all three jointly continuous on `ℝ × K`. -/
structure Family (g g1 g2 : ℝ → E → F) (K : Set E) : Prop where
  hasDerivAt : ∀ τ, ∀ y ∈ K, HasDerivAt (fun τ => g τ y) (g1 τ y) τ
  hasDerivAt' : ∀ τ, ∀ y ∈ K, HasDerivAt (fun τ => g1 τ y) (g2 τ y) τ
  cont : ContinuousOn (fun q : ℝ × E => g q.1 q.2) (univ ×ˢ K)
  cont' : ContinuousOn (fun q : ℝ × E => g1 q.1 q.2) (univ ×ˢ K)
  cont'' : ContinuousOn (fun q : ℝ × E => g2 q.1 q.2) (univ ×ˢ K)

namespace Family

variable (hF : Family g g1 g2 K)
include hF

omit [MeasurableSpace E] [BorelSpace E] in
lemma slice (τ : ℝ) : ContinuousOn (fun y => g τ y) K := by
  have h1 : ContinuousOn (fun y : E => ((τ, y) : ℝ × E)) K :=
    (continuous_const.prodMk continuous_id).continuousOn
  exact hF.cont.comp h1 (fun y hy => (⟨mem_univ _, hy⟩ : (τ, y) ∈ univ ×ˢ K))

omit [MeasurableSpace E] [BorelSpace E] in
lemma slice' (τ : ℝ) : ContinuousOn (fun y => g1 τ y) K := by
  have h1 : ContinuousOn (fun y : E => ((τ, y) : ℝ × E)) K :=
    (continuous_const.prodMk continuous_id).continuousOn
  exact hF.cont'.comp h1 (fun y hy => (⟨mem_univ _, hy⟩ : (τ, y) ∈ univ ×ˢ K))

omit [IsFiniteMeasureOnCompacts μ] in
lemma aestronglyMeasurable_pd (hKm : MeasurableSet K) (τ : ℝ) :
    AEStronglyMeasurable (fun y => pd g g1 τ y) (μ.restrict K) := by
  have hnum : ContinuousOn (fun y => inner ℝ (g τ y) (g1 τ y)) K :=
    (hF.slice τ).inner (hF.slice' τ)
  exact ((hnum.aestronglyMeasurable hKm).aemeasurable.div
    ((hF.slice τ).norm.aestronglyMeasurable hKm).aemeasurable).aestronglyMeasurable

/-- **First derivative** of `τ ↦ ∫_K w |g(τ,·)|` at any `τ₀` where the zero set of `g(τ₀,·)` in
`K` is null (dominated convergence, Lipschitz form). -/
theorem hasDerivAt_integral_norm (hKc : IsCompact K) (hw : ContinuousOn w K)
    (hw0 : ∀ y ∈ K, 0 ≤ w y) {τ₀ : ℝ} (hnull : μ (K ∩ {y | g τ₀ y = 0}) = 0) :
    HasDerivAt (fun τ => ∫ y in K, w y * ‖g τ y‖ ∂μ)
      (∫ y in K, w y * pd g g1 τ₀ y ∂μ) τ₀ := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hcomp : IsCompact (Metric.closedBall τ₀ 1 ×ˢ K) := (isCompact_closedBall τ₀ 1).prod hKc
  have hcont : ContinuousOn (fun q : ℝ × E => w q.2 * ‖g1 q.1 q.2‖)
      (Metric.closedBall τ₀ 1 ×ˢ K) :=
    (hw.comp continuousOn_snd fun q hq => hq.2).mul
      ((hF.cont'.mono (prod_mono (subset_univ _) subset_rfl)).norm)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
  have hae : ∀ᵐ y ∂(μ.restrict K), y ∈ K ∧ g τ₀ y ≠ 0 := by
    have h1 : ∀ᵐ y ∂μ, y ∉ K ∩ {y | g τ₀ y = 0} := measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [ae_restrict_mem hKm, ae_restrict_of_ae h1] with y hyK hy
    exact ⟨hyK, fun h0 => hy ⟨hyK, h0⟩⟩
  have hball : Metric.ball τ₀ 1 ∈ 𝓝 τ₀ := Metric.ball_mem_nhds τ₀ one_pos
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ.restrict K)
    (bound := fun _ => C) (F' := fun y => w y * pd g g1 τ₀ y) hball ?_ ?_ ?_ ?_
    (integrable_const C) ?_).2
  · exact Eventually.of_forall fun s => (hw.mul (hF.slice s).norm).aestronglyMeasurable hKm
  · exact (hw.mul (hF.slice τ₀).norm).integrableOn_compact hKc
  · exact (hw.aestronglyMeasurable hKm).mul (hF.aestronglyMeasurable_pd hKm τ₀)
  · filter_upwards [ae_restrict_mem hKm] with y hyK
    have hL : LipschitzOnWith (Real.nnabs C) (fun s => w y • g s y) (Metric.ball τ₀ 1) := by
      refine (convex_ball τ₀ 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := fun s => w y • g1 s y)
        (fun s _ => ((hF.hasDerivAt s y hyK).const_smul (w y)).hasDerivWithinAt) ?_
      intro s hs
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs]
      have := hC (s, y) ⟨Metric.ball_subset_closedBall hs, hyK⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 y hyK)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 y hyK) (norm_nonneg _))] at this
      exact this.trans (le_abs_self C)
    have h1 : LipschitzOnWith (1 * Real.nnabs C) (norm ∘ fun s => w y • g s y)
        (Metric.ball τ₀ 1) :=
      LipschitzWith.comp_lipschitzOnWith lipschitzWith_one_norm hL
    rw [one_mul] at h1
    have e : (fun s => w y * ‖g s y‖) = (norm ∘ fun s => w y • g s y) := by
      funext s
      simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 y hyK)]
    rw [e]; exact h1
  · filter_upwards [hae] with y hy
    exact (hasDerivAt_norm (hF.hasDerivAt τ₀ y hy.1) hy.2).const_mul _

/-- **Second derivative at `0`** of `τ ↦ ∫_K w |g(τ,·)|`: the first derivative
`τ ↦ ∫_K w ⟨ĝ, ∂_τ g⟩` is differentiable at `0` with derivative `∫_K w p₂`, provided the zero set
of `g(0,·)` in `K` is null, `|K ∩ {|g(0,·)| < r}| ≤ C r^m` for small `r` with `m ≥ 2`, and
`|g(0,·)|⁻¹ ∈ L¹(K)`. -/
theorem hasDerivAt_integral_pd (hKc : IsCompact K) (hw : ContinuousOn w K)
    (hnull : μ (K ∩ {y | g 0 y = 0}) = 0) {m : ℕ} (hm : 2 ≤ m) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb0 : ∀ r, 0 < r → r < r₀ → μ (K ∩ {y | ‖g 0 y‖ < r}) ≤ C * ENNReal.ofReal (r ^ m))
    (hinv : IntegrableOn (fun y => ‖g 0 y‖⁻¹) K μ) :
    HasDerivAt (fun τ => ∫ y in K, w y * pd g g1 τ y ∂μ)
      (∫ y in K, w y * p2 g g1 g2 0 y ∂μ) 0 := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ K) := (isCompact_closedBall 0 1).prod hKc
  have hsub : Metric.closedBall (0 : ℝ) 1 ×ˢ K ⊆ univ ×ˢ K := prod_mono (subset_univ _) subset_rfl
  obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn (hF.cont'.mono hsub)
  obtain ⟨M₂0, hM₂0⟩ := hcomp.exists_bound_of_continuousOn (hF.cont''.mono hsub)
  obtain ⟨Cw0, hCw0⟩ := hKc.exists_bound_of_continuousOn hw
  set M := max M0 0
  set M₂ := max M₂0 0
  set Cw := max Cw0 0
  have hM0' : 0 ≤ M := le_max_right _ _
  have hCw' : 0 ≤ Cw := le_max_right _ _
  have hIcc : ∀ σ ∈ Icc (-1 : ℝ) 1, σ ∈ Metric.closedBall (0 : ℝ) 1 := fun σ hσ => by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact hσ
  have hMy : ∀ y ∈ K, ∀ σ ∈ Icc (-1 : ℝ) 1, ‖g1 σ y‖ ≤ M := fun y hy σ hσ =>
    (hM0 (σ, y) ⟨hIcc σ hσ, hy⟩).trans (le_max_left _ _)
  have hM₂y : ∀ y ∈ K, ∀ σ ∈ Icc (-1 : ℝ) 1, ‖g2 σ y‖ ≤ M₂ := fun y hy σ hσ =>
    (hM₂0 (σ, y) ⟨hIcc σ hσ, hy⟩).trans (le_max_left _ _)
  have hCwy : ∀ y ∈ K, |w y| ≤ Cw := fun y hy =>
    (by simpa using hCw0 y hy : |w y| ≤ Cw0).trans (le_max_left _ _)
  set L := 2 * M + 1
  have hL : 0 < L := by positivity
  have hae : ∀ᵐ y ∂(μ.restrict K), y ∈ K ∧ g 0 y ≠ 0 := by
    have h1 : ∀ᵐ y ∂μ, y ∉ K ∩ {y | g 0 y = 0} := measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [ae_restrict_mem hKm, ae_restrict_of_ae h1] with y hyK hy
    exact ⟨hyK, fun h0 => hy ⟨hyK, h0⟩⟩
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
  have hpdm := fun t => hF.aestronglyMeasurable_pd (μ := μ) hKm t
  have hint : ∀ t, |t| ≤ 1 → IntegrableOn (fun y => w y * pd g g1 t y) K μ := by
    intro t ht
    refine Integrable.mono' (integrable_const (Cw * M))
      ((hw.aestronglyMeasurable hKm).mul (hpdm t)) ?_
    filter_upwards [ae_restrict_mem hKm] with y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hCwy y hy) ((abs_pd_le t y).trans
      (hMy y hy t (abs_le.mp ht))) (abs_nonneg _) hCw'
  set q : ℝ → E → ℝ := fun t y => t⁻¹ * (w y * pd g g1 t y - w y * pd g g1 0 y)
  have hqint : ∀ t, |t| ≤ 1 → IntegrableOn (q t) K μ := fun t ht =>
    ((hint t ht).sub (hint 0 (by simp))).const_mul t⁻¹
  have hIccn : Icc (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ∫ y in K, q t y ∂μ = t⁻¹ • ((fun s => ∫ y in K, w y * pd g g1 s y ∂μ) (0 + t) -
        (fun s => ∫ y in K, w y * pd g g1 s y ∂μ) 0) := by
    filter_upwards [hIccn] with t ht
    simp only [zero_add, smul_eq_mul, q]
    rw [← integral_sub (hint t (abs_le.mpr ht)) (hint 0 (by simp)), ← integral_const_mul]
  refine Tendsto.congr' hslope ?_
  set A : ℝ → Set E := fun t => K ∩ {y | L * |t| ≤ ‖g 0 y‖}
  have hG0c : ContinuousOn (fun y => ‖g 0 y‖) K := (hF.slice 0).norm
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
  rw [← add_zero (∫ y in K, w y * p2 g g1 g2 0 y ∂μ)]
  refine Tendsto.add ?_ ?_
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun y => Cw * (M₂ + 4 * M ^ 2 * ‖g 0 y‖⁻¹)) ?_ ?_ ?_ ?_
    · filter_upwards [hIccn] with t ht
      exact (((hint t (abs_le.mpr ht)).sub (hint 0 (by simp))).const_mul
        t⁻¹).aestronglyMeasurable.indicator (hAm t)
    · filter_upwards [hIccn, self_mem_nhdsWithin] with t ht ht0
      filter_upwards [hae] with y hy
      by_cases hyA : y ∈ A t
      · rw [indicator_of_mem hyA, Real.norm_eq_abs]
        have h1 := abs_pd_sub_le (fun σ => hF.hasDerivAt σ y hy.1)
          (fun σ => hF.hasDerivAt' σ y hy.1) (hMy y hy.1) (hM₂y y hy.1) (abs_le.mpr ht)
          (by have := hyA.2; simp only [mem_ofPred_eq] at this; nlinarith [abs_nonneg t]) hy.2
        have ht0' : 0 < |t| := abs_pos.mpr ht0
        simp only [q]
        rw [← mul_sub, abs_mul, abs_mul, abs_inv]
        calc |t|⁻¹ * (|w y| * |pd g g1 t y - pd g g1 0 y|)
            ≤ |t|⁻¹ * (Cw * ((M₂ + 4 * M ^ 2 / ‖g 0 y‖) * |t|)) := by
              gcongr
              exact hCwy y hy.1
          _ = Cw * (M₂ + 4 * M ^ 2 * ‖g 0 y‖⁻¹) := by
              field_simp
      · rw [indicator_of_notMem hyA, norm_zero]
        have := norm_nonneg (g 0 y)
        positivity
    · refine Integrable.const_mul ?_ _
      exact (integrable_const M₂).add (hinv.const_mul _)
    · filter_upwards [hae] with y hy
      have hd := ((hasDerivAt_pd (hF.hasDerivAt 0 y hy.1) (hF.hasDerivAt' 0 y hy.1)
        hy.2).const_mul (w y)).tendsto_slope_zero
      have hpos : 0 < ‖g 0 y‖ := norm_pos_iff.mpr hy.2
      have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), y ∈ A t := by
        have : ∀ᶠ t in 𝓝 (0 : ℝ), L * |t| < ‖g 0 y‖ := by
          have hc : Continuous fun t : ℝ => L * |t| := continuous_const.mul continuous_abs
          exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hpos))
        filter_upwards [nhdsWithin_le_nhds this] with t ht
        exact ⟨hy.1, le_of_lt ht⟩
      refine Tendsto.congr' ?_ hd
      filter_upwards [hev] with t ht
      rw [indicator_of_mem ht]
      simp only [q, zero_add, smul_eq_mul]
  · have hr : Metric.ball (0 : ℝ) (r₀ / L) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (div_pos hr₀ hL)
    refine squeeze_zero_norm' (a := fun t => Cw * (2 * M) * C.toReal * L ^ m * |t| ^ (m - 1))
      ?_ ?_
    · filter_upwards [hIccn, self_mem_nhdsWithin, nhdsWithin_le_nhds hr] with t ht ht0 htr
      have ht0' : 0 < |t| := abs_pos.mpr ht0
      have hLt : L * |t| < r₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ hL] at htr; linarith
      have hset : K \ A t ⊆ K ∩ {y | ‖g 0 y‖ < L * |t|} := by
        rintro y ⟨hyK, hyA⟩
        refine ⟨hyK, ?_⟩
        show ‖g 0 y‖ < L * |t|
        by_contra hc
        exact hyA ⟨hyK, (not_lt.mp hc : L * |t| ≤ ‖g 0 y‖)⟩
      have hmeas : μ (K \ A t) ≤ C * ENNReal.ofReal ((L * |t|) ^ m) :=
        (measure_mono hset).trans (hb0 _ (by positivity) hLt)
      have hfin : μ (K \ A t) < ⊤ := (measure_mono sdiff_subset).trans_lt hKc.measure_lt_top
      have hq : ∀ y ∈ K \ A t, ‖q t y‖ ≤ |t|⁻¹ * (Cw * (2 * M)) := by
        intro y hy
        simp only [q, Real.norm_eq_abs]
        rw [← mul_sub, abs_mul, abs_mul, abs_inv]
        gcongr
        · exact hCwy y hy.1
        · calc |pd g g1 t y - pd g g1 0 y|
              ≤ |pd g g1 t y| + |pd g g1 0 y| := abs_sub _ _
            _ ≤ M + M := add_le_add ((abs_pd_le t y).trans
                  (hMy y hy.1 t (abs_le.mp (abs_le.mpr ht))))
                ((abs_pd_le 0 y).trans (hMy y hy.1 0 (by norm_num)))
            _ = 2 * M := by ring
      have h1 := norm_setIntegral_le_of_norm_le_const hfin hq
      refine h1.trans ?_
      have h2 : μ.real (K \ A t) ≤ C.toReal * (L * |t|) ^ m := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hmeas
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
      have hn1 : m = (m - 1) + 1 := by omega
      calc |t|⁻¹ * (Cw * (2 * M)) * μ.real (K \ A t)
          ≤ |t|⁻¹ * (Cw * (2 * M)) * (C.toReal * (L * |t|) ^ m) := by
            gcongr
        _ = Cw * (2 * M) * C.toReal * L ^ m * |t| ^ (m - 1) := by
            have e1 : (L * |t|) ^ m = L ^ m * |t| ^ (m - 1) * |t| := by
              rw [mul_pow, mul_assoc, ← pow_succ, ← hn1]
            rw [e1]
            field_simp
    · have hc : Continuous fun t : ℝ => Cw * (2 * M) * C.toReal * L ^ m * |t| ^ (m - 1) := by
        fun_prop
      have := hc.tendsto (0 : ℝ)
      have hz : (0 : ℝ) ^ (m - 1) = 0 := zero_pow (by omega)
      simp only [abs_zero, hz, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds

/-- The first derivative density is integrable on `K` (it is bounded by `|w| |∂g|`). -/
theorem integrableOn_pd (hKc : IsCompact K) (hw : ContinuousOn w K) (τ : ℝ) :
    IntegrableOn (fun y => w y * pd g g1 τ y) K μ := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hw.mul (hF.slice' τ).norm)
  refine Integrable.mono' (integrable_const C)
    ((hw.aestronglyMeasurable hKm).mul (hF.aestronglyMeasurable_pd hKm τ)) ?_
  filter_upwards [ae_restrict_mem hKm] with y hy
  have h1 : |w y| * ‖g1 τ y‖ ≤ C := by
    have := hC y hy
    simpa [Real.norm_eq_abs, abs_mul] using this
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (abs_pd_le τ y) (abs_nonneg _)).trans h1

/-- The second derivative density at `0` is integrable on `K` when `|g(0,·)|⁻¹` is. -/
theorem integrableOn_p2 (hKc : IsCompact K) (hw : ContinuousOn w K)
    (hinv : IntegrableOn (fun y => ‖g 0 y‖⁻¹) K μ) :
    IntegrableOn (fun y => w y * p2 g g1 g2 0 y) K μ := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
  obtain ⟨Cw, hCw⟩ := hKc.exists_bound_of_continuousOn hw
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hF.slice' 0)
  have h2c : ContinuousOn (fun y => g2 0 y) K := by
    have h1 : ContinuousOn (fun y : E => ((0 : ℝ), y)) K :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact hF.cont''.comp h1 (fun y hy => (⟨mem_univ _, hy⟩ : ((0 : ℝ), y) ∈ univ ×ˢ K))
  obtain ⟨M₂, hM₂⟩ := hKc.exists_bound_of_continuousOn h2c
  have hg := hF.slice 0
  have hg1 := hF.slice' 0
  have hmeas : AEStronglyMeasurable (fun y => p2 g g1 g2 0 y) (μ.restrict K) := by
    have hn := (hg.norm.aestronglyMeasurable (μ := μ) hKm).aemeasurable
    have ha : ContinuousOn (fun y => ‖g1 0 y‖ ^ 2 + inner ℝ (g 0 y) (g2 0 y)) K :=
      (hg1.norm.pow 2).add (hg.inner h2c)
    have hb : ContinuousOn (fun y => inner ℝ (g 0 y) (g1 0 y) ^ 2) K := (hg.inner hg1).pow 2
    exact (((ha.aestronglyMeasurable hKm).aemeasurable.div hn).sub
      ((hb.aestronglyMeasurable hKm).aemeasurable.div (hn.pow_const 3))).aestronglyMeasurable
  refine Integrable.mono' (((integrable_const (M₂ : ℝ)).add
    (hinv.const_mul (2 * M ^ 2))).const_mul Cw) ((hw.aestronglyMeasurable hKm).mul hmeas) ?_
  filter_upwards [ae_restrict_mem hKm] with y hy
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hw' : |w y| ≤ Cw := by simpa using hCw y hy
  have hM' : ‖g1 0 y‖ ≤ M := hM y hy
  have hM₂' : ‖g2 0 y‖ ≤ M₂ := hM₂ y hy
  have hp := abs_p2_le (g := g) (g1 := g1) (g2 := g2) 0 y
  have hb : |p2 g g1 g2 0 y| ≤ M₂ + 2 * M ^ 2 * ‖g 0 y‖⁻¹ := by
    refine hp.trans ?_
    have : 2 * ‖g1 0 y‖ ^ 2 / ‖g 0 y‖ ≤ 2 * M ^ 2 * ‖g 0 y‖⁻¹ := by
      rw [div_eq_mul_inv]
      gcongr
    linarith
  calc |w y| * |p2 g g1 g2 0 y| ≤ Cw * (M₂ + 2 * M ^ 2 * ‖g 0 y‖⁻¹) := by
        gcongr
        exact (abs_nonneg _).trans hw'
    _ = _ := rfl

end Family

end Integral

end ParamNorm

end PansuC2
