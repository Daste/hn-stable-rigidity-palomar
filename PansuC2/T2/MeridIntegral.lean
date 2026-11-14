/-
T2, step R4b (integral part): **polar coordinates on the meridian chart domain.**

`integral_bigDom_polar`: for `G` jointly continuous on `ℝ × V` and vanishing for
`|u| ≥ π/2 − δ`,
`∫_{0<|w|<π} G(|w| − π/2, w/|w|) |w|^{1−dim V} dμ(w) = ∫_{−π/2}^{π/2} ∫_S G(u, ζ) dω du`,
`ω = μ.toSphere` (Mathlib's polar decomposition `dμ = r^{dim−1} dr dω`).
-/
module

public import PansuC2.T2.ModelBall

@[expose] public section

open Set Function Metric MeasureTheory Measure Filter Topology

noncomputable section

namespace PansuC2

namespace MB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma integral_volumeIoiPow (k : ℕ) (g : ℝ → ℝ) :
    ∫ r : Ioi (0 : ℝ), g r ∂(volumeIoiPow k) = ∫ r in Ioi (0 : ℝ), r ^ k * g r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a ↦ Real.toNNReal (a ^ k) • g a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Polar coordinates for an arbitrary integrand. -/
lemma integral_polar [Nontrivial E] (f : E → ℝ) :
    ∫ x, f x ∂μ = ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E))
      ∂(μ.toSphere.prod (volumeIoiPow (Module.finrank ℝ E - 1))) := by
  calc ∫ x, f x ∂μ = ∫ x : ({(0 : E)}ᶜ : Set E), f x ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = _ := by
        rw [← μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hx : (x : E) ≠ 0 := x.2
        simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
          smul_smul]
        rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

section Merid

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

attribute [local instance] InnerProductSpace.complexToReal

/-- **Polar coordinates on `0 < |w| < π`**: for `G` continuous on `ℝ × V` vanishing for
`|u| ≥ π/2 − δ`, `∫_{0<|w|<π} G(|w| − π/2, w/|w|) / |w|^{dim V − 1} dμ = ∫_{−π/2}^{π/2} ∫_S G dω du`. -/
theorem integral_bigDom_polar [Nontrivial V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (G : ℝ → V → ℝ) (hG : Continuous (uncurry G)) {δ : ℝ} (hδ : 0 < δ)
    (hG0 : ∀ u ζ, ‖ζ‖ = 1 → -(Real.pi / 2) < u → Real.pi / 2 - δ ≤ |u| → G u ζ = 0) :
    ∫ w in bigDom, G (polarB w).1 (polarB w).2 / ‖w‖ ^ (Module.finrank ℝ V - 1) ∂μ =
      ∫ u in -(Real.pi / 2)..(Real.pi / 2), ∫ ζ : sphere (0 : V) 1, G u ζ ∂μ.toSphere := by
  set k := Module.finrank ℝ V - 1
  have hpi := Real.pi_pos
  -- step 1: the integrand vanishes off `bigDom`
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  swap
  · have hne : ∀ᵐ w ∂μ, w ≠ (0 : V) := by
      rw [ae_iff]; simp only [ne_eq, not_not, setOf_eq_eq_singleton]; exact measure_singleton 0
    filter_upwards [hne] with w hw0 hw
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have : Real.pi / 2 - δ ≤ |(polarB w).1| := by
      simp only [bigDom, mem_setOf_eq, not_and_or, not_lt] at hw
      simp only [polarB]
      rcases hw with h | h
      · linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    rw [hG0 _ _ (norm_polarB_snd hw0) (by simp only [polarB]; linarith) this, zero_div]
  -- step 2: polar coordinates
  rw [integral_polar μ]
  have hf : ∀ p : sphere (0 : V) 1 × Ioi (0 : ℝ),
      G (polarB ((p.2 : ℝ) • (p.1 : V))).1 (polarB ((p.2 : ℝ) • (p.1 : V))).2 /
        ‖(p.2 : ℝ) • (p.1 : V)‖ ^ k = G ((p.2 : ℝ) - Real.pi / 2) p.1 / (p.2 : ℝ) ^ k := by
    intro p
    have hζ : ‖(p.1 : V)‖ = 1 := norm_eq_of_mem_sphere p.1
    have hr : 0 < (p.2 : ℝ) := p.2.2
    rw [polarB_smul hr hζ, norm_smul, hζ, mul_one, Real.norm_of_nonneg hr.le]
  simp_rw [hf]
  -- integrability on the product
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : V) 1)).exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ closedBall (0 : V) 1))
  have hbound : ∀ p : sphere (0 : V) 1 × Ioi (0 : ℝ),
      |G ((p.2 : ℝ) - Real.pi / 2) p.1 / (p.2 : ℝ) ^ k| ≤
        (Iio (⟨Real.pi, hpi⟩ : Ioi (0 : ℝ))).indicator (fun _ => M / δ ^ k) p.2 := by
    intro p
    have hr : 0 < (p.2 : ℝ) := p.2.2
    by_cases h : Real.pi / 2 - δ ≤ |(p.2 : ℝ) - Real.pi / 2|
    · rw [hG0 _ _ (norm_eq_of_mem_sphere p.1) (by linarith) h, zero_div, abs_zero]
      exact indicator_nonneg (fun _ _ => div_nonneg ((abs_nonneg _).trans (hM (0, 0) (by
        simp only [mem_prod, mem_Icc, mem_closedBall, dist_self]
        exact ⟨⟨by linarith, by linarith⟩, zero_le_one⟩))) (pow_nonneg hδ.le _)) _
    · push Not at h
      have hrδ : δ < (p.2 : ℝ) := by
        have := (abs_lt.mp h).1; linarith
      have hrπ : (p.2 : ℝ) < Real.pi := by
        have := (abs_lt.mp h).2; linarith
      rw [indicator_of_mem (show p.2 ∈ Iio (⟨Real.pi, hpi⟩ : Ioi (0 : ℝ)) from hrπ)]
      have hmem : (((p.2 : ℝ) - Real.pi / 2, (p.1 : V)) : ℝ × V) ∈
          Icc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ closedBall (0 : V) 1 := by
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [mem_closedBall_zero_iff, norm_eq_of_mem_sphere p.1]
      have hG' := hM _ hmem
      rw [Real.norm_eq_abs] at hG'
      rw [abs_div, abs_of_pos (pow_pos hr _)]
      have hk : δ ^ k ≤ (p.2 : ℝ) ^ k := pow_le_pow_left₀ hδ.le hrδ.le k
      have hδk : 0 < δ ^ k := pow_pos hδ k
      rw [div_le_div_iff₀ (pow_pos hr _) hδk]
      exact mul_le_mul hG' hk hδk.le ((abs_nonneg _).trans hG')
  have hint : Integrable (fun p : sphere (0 : V) 1 × Ioi (0 : ℝ) =>
      G ((p.2 : ℝ) - Real.pi / 2) p.1 / (p.2 : ℝ) ^ k)
      (μ.toSphere.prod (volumeIoiPow k)) := by
    have hcont : Continuous (fun p : sphere (0 : V) 1 × Ioi (0 : ℝ) =>
        G ((p.2 : ℝ) - Real.pi / 2) p.1 / (p.2 : ℝ) ^ k) := by
      refine Continuous.div ?_ (by fun_prop) fun p => (pow_pos p.2.2 _).ne'
      exact hG.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_const |>.prodMk
        (continuous_subtype_val.comp continuous_fst))
    have hI : Integrable (fun p : sphere (0 : V) 1 × Ioi (0 : ℝ) =>
        (Iio (⟨Real.pi, hpi⟩ : Ioi (0 : ℝ))).indicator (fun _ => M / δ ^ k) p.2)
        (μ.toSphere.prod (volumeIoiPow k)) := by
      have : (fun p : sphere (0 : V) 1 × Ioi (0 : ℝ) =>
          (Iio (⟨Real.pi, hpi⟩ : Ioi (0 : ℝ))).indicator (fun _ => M / δ ^ k) p.2) =
          (univ ×ˢ Iio (⟨Real.pi, hpi⟩ : Ioi (0 : ℝ))).indicator (fun _ => M / δ ^ k) := by
        funext p; simp [indicator, mem_prod]
      rw [this, integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Iio)]
      refine integrableOn_const ?_
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (by
        rw [volumeIoiPow_apply_Iio]; exact ENNReal.ofReal_ne_top)
    refine hI.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]; exact hbound p
  -- step 3: Fubini, radial integral
  rw [integral_prod_symm _ hint]
  rw [integral_volumeIoiPow k
    (fun r => ∫ ζ : sphere (0 : V) 1, G (r - Real.pi / 2) ζ / r ^ k ∂μ.toSphere)]
  have hA : ∀ r ∈ Ioi (0 : ℝ), r ^ k * ∫ ζ : sphere (0 : V) 1,
      G (r - Real.pi / 2) ζ / r ^ k ∂μ.toSphere =
      ∫ ζ : sphere (0 : V) 1, G (r - Real.pi / 2) ζ ∂μ.toSphere := by
    intro r hr
    rw [integral_div, mul_div_cancel₀ _ (pow_pos (show (0 : ℝ) < r from hr) _).ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hA]
  -- restrict to `(0, π]`
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) Real.pi ⊆ Ioi 0)]
  swap
  · intro r hr
    have hr' : Real.pi < r := by
      simp only [mem_diff, mem_Ioi, mem_Ioc, not_and, not_le] at hr; exact hr.2 hr.1
    have : ∀ ζ : sphere (0 : V) 1, G (r - Real.pi / 2) ζ = 0 := fun ζ =>
      hG0 _ _ (norm_eq_of_mem_sphere ζ) (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)
    simp [this]
  rw [← intervalIntegral.integral_of_le hpi.le]
  have e := intervalIntegral.integral_comp_add_right
    (fun r => ∫ ζ : sphere (0 : V) 1, G (r - Real.pi / 2) ζ ∂μ.toSphere)
    (a := -(Real.pi / 2)) (b := Real.pi / 2) (Real.pi / 2)
  simp only [add_sub_cancel_right, neg_add_cancel] at e
  rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at e
  rw [← e]

end Merid

end MB

end PansuC2
