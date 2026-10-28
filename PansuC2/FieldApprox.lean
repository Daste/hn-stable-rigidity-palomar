/-
Approximation of one field slot in `C¹` (the `C²` route).

The identities of the `C³` route that need `N∘φ ∈ C²` (`integral_orient_vmix_eq`, `integral_hd_tangent`,
the divergence of `colVec2`) hold for an *arbitrary* `C²` map in one slot, and both sides are integrals over
a fixed compact set of densities `Φ(y, g(y), Dg(y))` with `Φ` jointly continuous. Here:

* `exists_C1_approx_on`: a `C¹` map on an open `U` is approximated by smooth maps, with value and derivative
  uniformly close on a compact `K ⊆ U`;
* `tendsto_integral_jet`: `∫_U Φ(y, g_j, Dg_j) → ∫_U Φ(y, g, Dg)` for such approximants (dominated
  convergence; `Φ` vanishes off `K`);
* `integral_jet_eq_of_smooth`: an identity `∫ Φ₁(y, g, Dg) = ∫ Φ₂(y, g, Dg)` valid for all smooth `g`
  holds for every `g ∈ C¹(U)`.
-/
module

public import PansuC2.PairingVolume
public import PansuC2.SmoothApproxC1

@[expose] public section

open Filter Topology Set MeasureTheory Metric
open scoped ContDiff

noncomputable section

namespace PansuC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Smooth approximation in `C¹` on a compact subset of an open set.** -/
theorem exists_C1_approx_on [CompleteSpace F] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {g : E → F} (hg : ContDiffOn ℝ 1 g U) :
    ∃ gs : ℕ → E → F, (∀ j, ContDiff ℝ ∞ (gs j)) ∧ ∀ j, ∀ y ∈ K,
      ‖gs j y - g y‖ ≤ 1 / ((j : ℝ) + 1) ∧ ‖fderiv ℝ (gs j) y - fderiv ℝ g y‖ ≤ 1 / ((j : ℝ) + 1) := by
  obtain ⟨ψ, hψ, ⟨L, hL, hLU, hL0⟩, hψ1⟩ := exists_bump_of_compact hK hU hKU
  set G : E → F := fun y => ψ y • g y
  have hG : ContDiff ℝ 1 G := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ U
    · exact ((hψ.of_le (by norm_num)).contDiffAt).smul (hg.contDiffAt (hU.mem_nhds hy))
    · have hyL : y ∉ L := fun h => hy (hLU h)
      refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hyL] with z hz
      simp [G, hL0 z hz]
  have hGc : HasCompactSupport G := HasCompactSupport.intro hL fun y hy => by simp [G, hL0 y hy]
  have hev : ∀ y ∈ K, G =ᶠ[𝓝 y] g := fun y hy => by
    filter_upwards [hψ1 y hy] with z hz
    simp [G, hz]
  have hex : ∀ j : ℕ, ∃ g' : E → F, ContDiff ℝ ∞ g' ∧ HasCompactSupport g' ∧
      ∀ p, ‖g' p - G p‖ ≤ 1 / ((j : ℝ) + 1) ∧ ‖fderiv ℝ g' p - fderiv ℝ G p‖ ≤ 1 / ((j : ℝ) + 1) :=
    fun j => exists_smooth_C1_approx hG hGc (by positivity)
  choose gs hgs _ hgsε using hex
  refine ⟨gs, hgs, fun j y hy => ?_⟩
  rw [← (hev y hy).eq_of_nhds, ← (hev y hy).fderiv_eq]
  exact hgsε j y

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]

/-- **Passing to the limit in a jet density**: if `g_j → g` in `C¹` uniformly on `K` and `Φ` is jointly
continuous on `U × F × L(E, F)` and vanishes for `y ∈ U \ K`, then
`∫_U Φ(y, g_j(y), Dg_j(y)) → ∫_U Φ(y, g(y), Dg(y))`. -/
theorem tendsto_integral_jet (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {Φ : E → F → (E →L[ℝ] F) → ℝ}
    (hΦ : ContinuousOn (fun q : E × F × (E →L[ℝ] F) => Φ q.1 q.2.1 q.2.2) (U ×ˢ univ))
    (hΦ0 : ∀ y ∈ U, y ∉ K → ∀ v L, Φ y v L = 0) {g : E → F} (hg : ContDiffOn ℝ 1 g U)
    {gs : ℕ → E → F} (hgs : ∀ j, ContDiffOn ℝ 1 (gs j) U)
    (hconv : ∀ j, ∀ y ∈ K, ‖gs j y - g y‖ ≤ 1 / ((j : ℝ) + 1) ∧
      ‖fderiv ℝ (gs j) y - fderiv ℝ g y‖ ≤ 1 / ((j : ℝ) + 1)) :
    Tendsto (fun j => ∫ y in U, Φ y (gs j y) (fderiv ℝ (gs j) y) ∂μ) atTop
      (𝓝 (∫ y in U, Φ y (g y) (fderiv ℝ g y) ∂μ)) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hred : ∀ f : E → F, ∫ y in U, Φ y (f y) (fderiv ℝ f y) ∂μ =
      ∫ y in K, Φ y (f y) (fderiv ℝ f y) ∂μ := fun f =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hKU
      fun y hy => hΦ0 y hy.1 hy.2 _ _
  simp only [hred]
  -- continuity of the integrands
  have hcomp : ∀ f : E → F, ContDiffOn ℝ 1 f U →
      ContinuousOn (fun y => Φ y (f y) (fderiv ℝ f y)) U := by
    intro f hf
    have h1 : ContinuousOn (fun y => (y, f y, fderiv ℝ f y)) U :=
      continuousOn_id.prodMk (hf.continuousOn.prodMk (hf.continuousOn_fderiv_of_isOpen hU le_rfl))
    exact hΦ.comp h1 fun y hy => ⟨hy, mem_univ _⟩
  -- a uniform bound
  obtain ⟨R₁, hR₁⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKU)
  obtain ⟨R₂, hR₂⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  set R := max R₁ R₂ + 1
  have hC : IsCompact (K ×ˢ (closedBall (0 : F) R ×ˢ closedBall (0 : E →L[ℝ] F) R)) :=
    hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn
    (hΦ.mono fun q hq => ⟨hKU hq.1, mem_univ _⟩)
  have hj1 : ∀ j : ℕ, 1 / ((j : ℝ) + 1) ≤ 1 := fun j => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hbound : ∀ j, ∀ y ∈ K, ‖Φ y (gs j y) (fderiv ℝ (gs j) y)‖ ≤ M := by
    intro j y hy
    refine hM (y, gs j y, fderiv ℝ (gs j) y) ⟨hy, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      calc ‖gs j y‖ ≤ ‖gs j y - g y‖ + ‖g y‖ := by
            have := norm_sub_norm_le (gs j y) (g y); linarith
        _ ≤ 1 + R₁ := add_le_add ((hconv j y hy).1.trans (hj1 j)) (hR₁ y hy)
        _ ≤ R := by simp only [R]; linarith [le_max_left R₁ R₂]
    · rw [mem_closedBall, dist_zero_right]
      calc ‖fderiv ℝ (gs j) y‖ ≤ ‖fderiv ℝ (gs j) y - fderiv ℝ g y‖ + ‖fderiv ℝ g y‖ := by
            have := norm_sub_norm_le (fderiv ℝ (gs j) y) (fderiv ℝ g y); linarith
        _ ≤ 1 + R₂ := add_le_add ((hconv j y hy).2.trans (hj1 j)) (hR₂ y hy)
        _ ≤ R := by simp only [R]; linarith [le_max_right R₁ R₂]
  haveI : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun j => ((hcomp _ (hgs j)).mono hKU).aestronglyMeasurable hKm)
    (integrable_const M) (fun j => (ae_restrict_iff' hKm).mpr (Eventually.of_forall
      fun y hy => hbound j y hy)) ((ae_restrict_iff' hKm).mpr (Eventually.of_forall fun y hy => ?_))
  -- pointwise convergence
  have h1 : Tendsto (fun j => gs j y) atTop (𝓝 (g y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (hconv j y hy).1)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun j => fderiv ℝ (gs j) y) atTop (𝓝 (fderiv ℝ g y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (hconv j y hy).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := hΦ.continuousAt ((hU.prod isOpen_univ).mem_nhds
    (show (y, g y, fderiv ℝ g y) ∈ U ×ˢ univ from ⟨hKU hy, mem_univ _⟩))
  exact hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds (h1.prodMk_nhds h2))

/-- **An identity of jet integrals valid for smooth maps holds for `C¹` maps.** -/
theorem integral_jet_eq_of_smooth [CompleteSpace F] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {Φ₁ Φ₂ : E → F → (E →L[ℝ] F) → ℝ}
    (hΦ₁ : ContinuousOn (fun q : E × F × (E →L[ℝ] F) => Φ₁ q.1 q.2.1 q.2.2) (U ×ˢ univ))
    (hΦ₂ : ContinuousOn (fun q : E × F × (E →L[ℝ] F) => Φ₂ q.1 q.2.1 q.2.2) (U ×ˢ univ))
    (hΦ₁0 : ∀ y ∈ U, y ∉ K → ∀ v L, Φ₁ y v L = 0) (hΦ₂0 : ∀ y ∈ U, y ∉ K → ∀ v L, Φ₂ y v L = 0)
    (hsmooth : ∀ g' : E → F, ContDiff ℝ ∞ g' →
      ∫ y in U, Φ₁ y (g' y) (fderiv ℝ g' y) ∂μ = ∫ y in U, Φ₂ y (g' y) (fderiv ℝ g' y) ∂μ)
    {g : E → F} (hg : ContDiffOn ℝ 1 g U) :
    ∫ y in U, Φ₁ y (g y) (fderiv ℝ g y) ∂μ = ∫ y in U, Φ₂ y (g y) (fderiv ℝ g y) ∂μ := by
  obtain ⟨gs, hgs, hconv⟩ := exists_C1_approx_on hU hK hKU hg
  have hgs1 : ∀ j, ContDiffOn ℝ 1 (gs j) U := fun j => ((hgs j).of_le (by simp)).contDiffOn
  have t1 := tendsto_integral_jet μ hU hK hKU hΦ₁ hΦ₁0 hg hgs1 hconv
  have t2 := tendsto_integral_jet μ hU hK hKU hΦ₂ hΦ₂0 hg hgs1 hconv
  refine tendsto_nhds_unique t1 ?_
  exact t2.congr fun j => (hsmooth (gs j) (hgs j)).symm

end PansuC2
