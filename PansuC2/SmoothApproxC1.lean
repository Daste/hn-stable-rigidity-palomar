/-
Smooth approximation in `C¹` (used for the density arguments of CKL-RIG Lemma 3.1 and the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality):
"approximation in `C¹`"): a compactly supported `C¹` map on a finite-dimensional real normed space
is uniformly `C¹`-close to a smooth compactly supported one (mollification; the derivative of the
convolution is the convolution of the derivative).
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Convolution

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ContDiff Convolution

noncomputable section

namespace PansuC2

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ G] [CompleteSpace F] in
lemma precompR_lsmul :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR G =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (G →L[ℝ] F) →L[ℝ] (G →L[ℝ] F)) := by
  ext a T
  simp

/-- **Smooth approximation in `C¹`**: for `W ∈ C¹` with compact support and `ε > 0` there is a smooth
compactly supported `g` with `|g − W| ≤ ε` and `|Dg − DW| ≤ ε` everywhere. -/
theorem exists_smooth_C1_approx {W : G → F} (hW : ContDiff ℝ 1 W) (hc : HasCompactSupport W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : G → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ p, ‖g p - W p‖ ≤ ε ∧ ‖fderiv ℝ g p - fderiv ℝ W p‖ ≤ ε := by
  borelize G
  set μ : Measure G := Measure.addHaar
  have hWc : Continuous W := hW.continuous
  have hDc : Continuous (fderiv ℝ W) := hW.continuous_fderiv one_ne_zero
  have hu1 : UniformContinuous W := hc.uniformContinuous_of_continuous hWc
  have hu2 : UniformContinuous (fderiv ℝ W) := (hc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous hDc
  obtain ⟨δ1, hδ1, h1⟩ := Metric.uniformContinuous_iff.mp hu1 ε hε
  obtain ⟨δ2, hδ2, h2⟩ := Metric.uniformContinuous_iff.mp hu2 ε hε
  set δ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  let φ : ContDiffBump (0 : G) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  set g : G → F := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] W
  refine ⟨g, ?_, ?_, fun p => ⟨?_, ?_⟩⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hWc.locallyIntegrable
  · exact φ.hasCompactSupport_normed.convolution _ hc
  · rw [← dist_eq_norm]
    refine φ.dist_normed_convolution_le hWc.aestronglyMeasurable fun x hx => ?_
    refine (h1 ?_).le
    exact (mem_ball.mp hx).trans_le (min_le_left _ _)
  · have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.integrable_normed (μ := μ)).locallyIntegrable hW p
    rw [hd.fderiv, precompR_lsmul, ← dist_eq_norm]
    refine φ.dist_normed_convolution_le hDc.aestronglyMeasurable fun x hx => ?_
    refine (h2 ?_).le
    exact (mem_ball.mp hx).trans_le (min_le_right _ _)

end PansuC2
