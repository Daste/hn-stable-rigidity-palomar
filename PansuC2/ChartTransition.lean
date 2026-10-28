/-
Changes of chart on an atlas hypersurface (CKL-JS §2, "the integrals being computed in charts with a
partition of unity"; "They do not depend on the chart, because `G_{f∘χ} = (det Dχ) G_f∘χ`").

For two charts `φ, φ'` of `S` (`C2Chart`, injective on their domains) the transition map
`τ = φ'⁻¹ ∘ φ` (`trans`) is defined on the open overlap `O = U ∩ φ⁻¹(φ'(U'))` (`overlap`), is
differentiable there (inverse function theorem applied to `(x, r) ↦ φ'(x) + r n₀`, `n₀` transversal),
`φ = φ' ∘ τ` near every point of `O`, `Dφ = Dφ'(τ) ∘ Dτ`, `det Dτ ≠ 0`, `τ` is injective on `O` with image
the overlap `O'` of `φ'` with `φ`. Consequently (`integral_eq_of_transition`): if `f = |det Dτ| f' ∘ τ`
on `O` and `f`, `f'` vanish off the overlaps, then `∫_U f = ∫_{U'} f'` (change of variables).
-/
module

public import PansuC2.ChartTransform

@[expose] public section

open Complex Filter Topology Set MeasureTheory

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### Transition maps -/

section Transition

variable (ch ch' : C2Chart E S)

/-- The overlap `U ∩ φ⁻¹(φ'(U'))` of a chart `φ` with a chart `φ'`. -/
def overlap : Set E := ch.U ∩ ch.φ ⁻¹' (ch'.φ '' ch'.U)

/-- The transition map `τ = φ'⁻¹ ∘ φ` (meaningful on `overlap ch ch'`). -/
def trans : E → E := fun y => Function.invFunOn ch'.φ ch'.U (ch.φ y)

variable {ch ch'}

lemma overlap_subset : overlap ch ch' ⊆ ch.U := fun _ hy => hy.1

lemma trans_mem {y : E} (hy : y ∈ overlap ch ch') : trans ch ch' y ∈ ch'.U :=
  Function.invFunOn_mem hy.2

lemma φ_trans {y : E} (hy : y ∈ overlap ch ch') : ch'.φ (trans ch ch' y) = ch.φ y :=
  Function.invFunOn_eq hy.2

lemma trans_eq (hinj' : InjOn ch'.φ ch'.U) {y x : E} (hy : y ∈ overlap ch ch') (hx : x ∈ ch'.U)
    (h : ch'.φ x = ch.φ y) : trans ch ch' y = x :=
  hinj' (trans_mem hy) hx ((φ_trans hy).trans h.symm)

lemma C2Chart.continuousAt (ch : C2Chart E S) {y : E} (hy : y ∈ ch.U) : ContinuousAt ch.φ y :=
  (ch.contDiff.continuousOn).continuousAt (ch.isOpen.mem_nhds hy)

lemma C2Chart.tendsto_nhdsWithin (ch : C2Chart E S) {y : E} (hy : y ∈ ch.U) :
    Tendsto ch.φ (𝓝 y) (𝓝[S] (ch.φ y)) :=
  tendsto_nhdsWithin_iff.mpr ⟨ch.continuousAt hy,
    Filter.mem_of_superset (ch.isOpen.mem_nhds hy) fun _ hz => ch.mapsTo hz⟩

lemma isOpen_overlap : IsOpen (overlap ch ch') := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have h1 : ch'.φ '' ch'.U ∈ 𝓝[S] (ch.φ y) := by
    rw [← φ_trans hy]
    exact ch'.nhds_image _ (trans_mem hy) _ (ch'.isOpen.mem_nhds (trans_mem hy))
  exact Filter.inter_mem (ch.isOpen.mem_nhds hy.1) (ch.tendsto_nhdsWithin hy.1 h1)

lemma overlap_mem_nhds {y : E} (hy : y ∈ overlap ch ch') : overlap ch ch' ∈ 𝓝 y :=
  isOpen_overlap.mem_nhds hy

lemma eventually_φ_trans {y : E} (hy : y ∈ overlap ch ch') :
    ∀ᶠ z in 𝓝 y, ch'.φ (trans ch ch' z) = ch.φ z :=
  Filter.mem_of_superset (overlap_mem_nhds hy) fun _ hz => φ_trans hz

lemma continuousAt_trans (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch') :
    ContinuousAt (trans ch ch') y := by
  intro W hW
  rw [Filter.mem_map]
  set x := trans ch ch' y
  have hx : x ∈ ch'.U := trans_mem hy
  have h1 : ch'.φ '' (W ∩ ch'.U) ∈ 𝓝[S] (ch.φ y) := by
    rw [← φ_trans hy]
    exact ch'.nhds_image x hx _ (Filter.inter_mem hW (ch'.isOpen.mem_nhds hx))
  have h2 := ch.tendsto_nhdsWithin hy.1 h1
  filter_upwards [h2, overlap_mem_nhds hy] with z hz hzO
  obtain ⟨w, ⟨hwW, hwU⟩, hw⟩ := hz
  rw [Set.mem_preimage, trans_eq hinj' hzO hwU hw]
  exact hwW

lemma trans_injOn (hinj : InjOn ch.φ ch.U) : InjOn (trans ch ch') (overlap ch ch') := by
  intro y hy y' hy' h
  apply hinj hy.1 hy'.1
  rw [← φ_trans hy, ← φ_trans hy', h]

lemma trans_image (hinj' : InjOn ch'.φ ch'.U) : trans ch ch' '' overlap ch ch' = overlap ch' ch := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨trans_mem hy, ⟨y, hy.1, (φ_trans hy).symm⟩⟩
  · rintro ⟨hx, y, hyU, hyx⟩
    have hy : y ∈ overlap ch ch' := ⟨hyU, x, hx, hyx.symm⟩
    exact ⟨y, hy, trans_eq hinj' hy hx hyx.symm⟩

lemma trans_trans (hinj : InjOn ch.φ ch.U) {y : E} (hy : y ∈ overlap ch ch') :
    trans ch' ch (trans ch ch' y) = y := by
  have hx : trans ch ch' y ∈ overlap ch' ch := ⟨trans_mem hy, y, hy.1, (φ_trans hy).symm⟩
  exact trans_eq hinj hx hy.1 (φ_trans hy).symm

variable [FiniteDimensional ℝ E]

/-- A chart is an immersion of codimension one: there is a vector transversal to `range Dφ_x`, and
`(v, r) ↦ Dφ_x v + r n₀` is an isomorphism `E × ℝ ≅ V × ℝ`. -/
lemma exists_transversal_equiv (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (ch : C2Chart E S) {x : E} (hx : x ∈ ch.U) :
    ∃ e : (E × ℝ) ≃L[ℝ] V × ℝ, ∃ n0 : V × ℝ, ∀ q : E × ℝ, e q = fderiv ℝ ch.φ x q.1 + q.2 • n0 := by
  set D := fderiv ℝ ch.φ x
  have hrank : Module.finrank ℝ (LinearMap.range (D : E →ₗ[ℝ] V × ℝ)) = Module.finrank ℝ E :=
    LinearMap.finrank_range_of_inj (ch.immersion x hx)
  have hdimV : Module.finrank ℝ (V × ℝ) = Module.finrank ℝ E + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_real_of_complex, hE]
  have hne : LinearMap.range (D : E →ₗ[ℝ] V × ℝ) ≠ ⊤ := by
    intro h
    have := congrArg (fun s : Submodule ℝ (V × ℝ) => Module.finrank ℝ s) h
    simp only [finrank_top, hrank, hdimV] at this
    omega
  obtain ⟨n0, -, hn0⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  set L : (E × ℝ) →ₗ[ℝ] V × ℝ := (D : E →ₗ[ℝ] V × ℝ) ∘ₗ LinearMap.fst ℝ E ℝ +
    (LinearMap.snd ℝ E ℝ).smulRight n0
  have hL : ∀ q, L q = D q.1 + q.2 • n0 := fun q => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    rw [hL] at hq
    by_cases hr : q.2 = 0
    · rw [hr, zero_smul, add_zero] at hq
      have := ch.immersion x hx (hq.trans (map_zero D).symm)
      exact Prod.ext this hr
    · exfalso
      apply hn0
      have h2 : q.2 • n0 = -D q.1 := by
        rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hq
      have : n0 = -(q.2⁻¹) • D q.1 := by
        calc n0 = q.2⁻¹ • (q.2 • n0) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
          _ = -(q.2⁻¹) • D q.1 := by rw [h2, smul_neg, neg_smul]
      rw [this]
      exact ⟨-(q.2⁻¹) • q.1, by simp⟩
  have hsurj : Function.Surjective L := by
    rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    rw [Module.finrank_prod, Module.finrank_self, hdimV]
  set e := (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  exact ⟨e, n0, fun q => rfl⟩

/-- The transition map is differentiable at every point of the overlap. -/
lemma differentiableAt_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch') :
    DifferentiableAt ℝ (trans ch ch') y := by
  set x := trans ch ch' y
  have hx : x ∈ ch'.U := trans_mem hy
  obtain ⟨e, n0, he⟩ := exists_transversal_equiv hE ch' hx
  set Φ : E × ℝ → V × ℝ := fun q => ch'.φ q.1 + q.2 • n0
  have hφ' : HasStrictFDerivAt ch'.φ (fderiv ℝ ch'.φ x) x :=
    (ch'.contDiff.contDiffAt (ch'.isOpen.mem_nhds hx)).hasStrictFDerivAt (by norm_num)
  have hΦ : HasStrictFDerivAt Φ (e : (E × ℝ) →L[ℝ] V × ℝ) (x, 0) := by
    have h1 := (hφ'.comp (x, 0) (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : ℝ))))).add
      ((hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : ℝ)))).smul_const n0)
    have he' : (e : (E × ℝ) →L[ℝ] V × ℝ) = (fderiv ℝ ch'.φ x).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight n0 := by
      refine ContinuousLinearMap.ext fun q => ?_
      simp [he]
    rw [he']
    exact h1
  set L := hΦ.localInverse Φ e (x, 0)
  have hL : HasStrictFDerivAt L (e.symm : (V × ℝ) →L[ℝ] E × ℝ) (Φ (x, 0)) := hΦ.to_localInverse
  have hΦx : Φ (x, 0) = ch.φ y := by simp [Φ, x, φ_trans hy]
  rw [hΦx] at hL
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy.1)).differentiableAt (by norm_num)
  have hcomp : DifferentiableAt ℝ (fun z => (L (ch.φ z)).1) y :=
    (hL.hasFDerivAt.differentiableAt.comp y hφ).fst
  refine hcomp.congr_of_eventuallyEq ?_
  -- `τ z = (L (φ z)).1` near `y`
  have hct : Tendsto (fun z => (trans ch ch' z, (0 : ℝ))) (𝓝 y) (𝓝 (x, 0)) :=
    ((continuousAt_trans hinj' hy).prodMk continuousAt_const)
  filter_upwards [hct.eventually hΦ.eventually_left_inverse, eventually_φ_trans hy] with z hz hz'
  have hΦz : Φ (trans ch ch' z, 0) = ch.φ z := by simp [Φ, hz']
  change L (Φ (trans ch ch' z, 0)) = (trans ch ch' z, 0) at hz
  rw [hΦz] at hz
  rw [hz]

/-- `Dφ = Dφ'(τ) ∘ Dτ` on the overlap. -/
lemma fderiv_eq_comp_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch') :
    fderiv ℝ ch.φ y = (fderiv ℝ ch'.φ (trans ch ch' y)).comp (fderiv ℝ (trans ch ch') y) := by
  have hφ' : DifferentiableAt ℝ ch'.φ (trans ch ch' y) :=
    (ch'.contDiff.contDiffAt (ch'.isOpen.mem_nhds (trans_mem hy))).differentiableAt (by norm_num)
  have h := fderiv_comp y hφ' (differentiableAt_trans hE hinj' hy)
  rw [← h]
  exact (Filter.EventuallyEq.fderiv_eq (eventually_φ_trans hy)).symm

lemma injective_fderiv_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch') :
    Function.Injective (fderiv ℝ (trans ch ch') y) := by
  intro v w h
  apply ch.immersion y hy.1
  rw [fderiv_eq_comp_trans hE hinj' hy, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h]

lemma det_fderiv_trans_ne_zero (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch') :
    LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) ≠ 0 := by
  have hk : LinearMap.ker (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (injective_fderiv_trans hE hinj' hy)
  exact (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).mpr hk)).ne_zero

/-! ### Change of variables between two charts -/

variable [MeasurableSpace E] [BorelSpace E]

/-- **Change of variables between charts.** If `f = |det Dτ| f' ∘ τ` on the overlap and `f`, `f'`
vanish outside the overlaps, then `∫_U f = ∫_{U'} f'`. -/
theorem integral_eq_of_transition (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hinj : InjOn ch.φ ch.U) (hinj' : InjOn ch'.φ ch'.U)
    {f f' : E → ℝ} (hf : ∀ y ∈ ch.U, f y ≠ 0 → y ∈ overlap ch ch')
    (hf' : ∀ x ∈ ch'.U, f' x ≠ 0 → x ∈ overlap ch' ch)
    (hff' : ∀ y ∈ overlap ch ch',
      f y = |LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)| * f' (trans ch ch' y)) :
    ∫ y in ch.U, f y ∂μ = ∫ x in ch'.U, f' x ∂μ := by
  have h1 : ∫ y in ch.U, f y ∂μ = ∫ y in overlap ch ch', f y ∂μ := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μ) (f := f)
      (s := overlap ch ch') ch.isOpen.measurableSet overlap_subset fun y hy => ?_)
    by_contra h
    exact hy.2 (hf y hy.1 h)
  have h2 : ∫ x in ch'.U, f' x ∂μ = ∫ x in overlap ch' ch, f' x ∂μ := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μ) (f := f')
      (s := overlap ch' ch) ch'.isOpen.measurableSet overlap_subset fun x hx => ?_)
    by_contra h
    exact hx.2 (hf' x hx.1 h)
  rw [h1, h2, ← trans_image hinj',
    integral_image_eq_integral_abs_det_fderiv_smul μ isOpen_overlap.measurableSet
      (fun y hy => (differentiableAt_trans hE hinj' hy).hasFDerivAt.hasFDerivWithinAt)
      (trans_injOn hinj) f']
  refine setIntegral_congr_fun isOpen_overlap.measurableSet fun y hy => ?_
  rw [hff' y hy, smul_eq_mul]

end Transition

end PansuC2
