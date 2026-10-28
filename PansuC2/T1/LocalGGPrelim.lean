/-
T1, step 3a: tools for the local Gauss–Green theorem in a graph chart.

* `trace_prod_eq`: the trace of an endomorphism of `E × ℝ` in the basis `(b_j, 0), (0, 1)`.
* `divergence_conj`: the divergence is invariant under affine changes of coordinates,
  `div X (p + A q) = tr D(A⁻¹ ∘ X ∘ (p + A ·))(q)`.
* `integral_eq_Aν`: change of variables `x = p + A(y, s)`:
  `∫ G dz dt = |ν_t| ∫ G(p + A(y,s)) d(b.addHaar)(y) ds` (`det A = ν_t` in Euclidean coordinates).
* `integral_divB_eq_zero_of_hasCompactSupport`: `∫_E div A = 0` for compactly supported `C¹` fields on `E`.
-/
module

public import PansuC2.T1.LocalChart

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)

/-! ### Trace on `E × ℝ` -/

lemma trace_prod_eq (T : (E × ℝ) →ₗ[ℝ] (E × ℝ)) :
    LinearMap.trace ℝ (E × ℝ) T = ∑ j, b.coord j ((T (b j, 0)).1) + (T (0, 1)).2 := by
  classical
  set bp := b.prod (Module.Basis.singleton Unit ℝ)
  rw [LinearMap.trace_eq_matrix_trace ℝ bp, Matrix.trace, Fintype.sum_sum_type]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, bp, Module.Basis.prod_repr_inl,
    Module.Basis.prod_repr_inr, Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr,
    Module.Basis.coord_apply, Fintype.univ_unit, Finset.sum_singleton,
    Module.Basis.singleton_repr, Module.Basis.singleton_apply]
  simp [Function.comp_apply]

variable {b}

/-- The divergence after an affine change of coordinates `x = p + e q`. -/
lemma divergence_conj (e : (E × ℝ) ≃L[ℝ] StableRigidity.Heis n) (p : StableRigidity.Heis n)
    {X : StableRigidity.Heis n → StableRigidity.Heis n} (q : E × ℝ)
    (hX : DifferentiableAt ℝ X (p + e q)) :
    StableRigidity.divergence X (p + e q) =
      LinearMap.trace ℝ (E × ℝ) (fderiv ℝ (fun q => e.symm (X (p + e q))) q : (E × ℝ) →ₗ[ℝ] _) := by
  have hd : HasFDerivAt (fun q => e.symm (X (p + e q)))
      ((e.symm : StableRigidity.Heis n →L[ℝ] E × ℝ).comp
        ((fderiv ℝ X (p + e q)).comp (e : E × ℝ →L[ℝ] StableRigidity.Heis n))) q := by
    have h1 : HasFDerivAt (fun q => p + e q) (e : E × ℝ →L[ℝ] StableRigidity.Heis n) q :=
      e.hasFDerivAt.const_add p
    exact e.symm.hasFDerivAt.comp q (hX.hasFDerivAt.comp q h1)
  rw [hd.fderiv, StableRigidity.divergence]
  have : ((e.symm : StableRigidity.Heis n →L[ℝ] E × ℝ).comp
      ((fderiv ℝ X (p + e q)).comp (e : E × ℝ →L[ℝ] StableRigidity.Heis n)) :
        (E × ℝ) →ₗ[ℝ] (E × ℝ)) =
      (e.symm.toLinearEquiv).conj (fderiv ℝ X (p + e q) : StableRigidity.Heis n →ₗ[ℝ] _) := by
    refine LinearMap.ext fun v => ?_
    simp [LinearEquiv.conj_apply]
  rw [this, LinearMap.trace_conj']

/-! ### Change of variables `x = p + A(y, s)` -/

variable (b) in
/-- `R₀` as a continuous linear equivalence. -/
def R0e : (E × ℝ) ≃L[ℝ] StableRigidity.Heis n :=
  (Rz b).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

@[simp] lemma R0e_apply (q : E × ℝ) : R0e b q = (Rz b q.1, q.2) := rfl

lemma Rz_symm_eV (j : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) :
    (Rz b).symm (eV j : EuclideanSpace ℂ (Fin n)) = b j := by
  rw [ContinuousLinearEquiv.symm_apply_eq, Rz_basis]

/-- `det (A ∘ R₀⁻¹) = ν_t`. -/
lemma det_Aν_R0 (ν : StableRigidity.Heis n) :
    LinearMap.det (((Aν b ν).comp ((R0e b).symm : StableRigidity.Heis n →L[ℝ] E × ℝ)) :
      StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) = ν.2 := by
  rw [det_eq_det_coordMat]
  have h0 : ∀ c, ((Aν b ν).comp ((R0e b).symm : StableRigidity.Heis n →L[ℝ] E × ℝ) :
      StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) (Bh c) =
      vecCons ν (fun j => ((eV j : EuclideanSpace ℂ (Fin n)), (0 : ℝ)) + (0 : ℝ) • ν) c := by
    intro c
    cases c using Fin.cases with
    | zero =>
      rw [Bh_zero]
      simp [R0e, ContinuousLinearEquiv.prodCongr_symm]
    | succ k =>
      rw [Bh_succ]
      simp [R0e, ContinuousLinearEquiv.prodCongr_symm, Rz_symm_eV, Rz_basis]
  rw [show (fun c => ((Aν b ν).comp ((R0e b).symm : StableRigidity.Heis n →L[ℝ] E × ℝ) :
      StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) (Bh c)) =
      vecCons ν (fun j => ((eV j : EuclideanSpace ℂ (Fin n)), (0 : ℝ)) + (0 : ℝ) • ν) from
      funext h0]
  rw [← detCol_apply, detCol_shear]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Change of variables** `x = p + A(y, s)`: `∫ G dz dt = |ν_t| ∫ G(p + A(y, s)) dy ds`. -/
theorem integral_eq_Aν (ν : StableRigidity.Heis n) (hν : ν.2 ≠ 0) (p : StableRigidity.Heis n)
    (G : StableRigidity.Heis n → ℝ) :
    ∫ x, G x = |ν.2| * ∫ q, G (p + Aν b ν q) ∂(b.addHaar.prod volume) := by
  haveI : (volume : Measure (StableRigidity.Heis n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  set Lc : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n :=
    (Aν b ν).comp ((R0e b).symm : StableRigidity.Heis n →L[ℝ] E × ℝ)
  have hdet : Lc.det = ν.2 := det_Aν_R0 ν
  have hLinj : Function.Injective Lc := by
    intro x y h
    have h' : Aν b ν ((R0e b).symm x) = Aν b ν ((R0e b).symm y) := h
    have := (AνEquiv (b := b) ν hν).injective h'
    exact (R0e b).symm.injective this
  have hLsurj : Function.Surjective Lc := by
    intro x
    refine ⟨R0e b ((AνEquiv (b := b) ν hν).symm x), ?_⟩
    show Aν b ν ((R0e b).symm (R0e b ((AνEquiv (b := b) ν hν).symm x))) = x
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (AνEquiv (b := b) ν hν).apply_symm_apply x
  have h1 : ∫ x, G x = ∫ x, G (p + x) := (integral_add_left_eq_self G p).symm
  have h2 : ∫ x, G (p + x) = ∫ x, |ν.2| • G (p + Lc x) := by
    have := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (StableRigidity.Heis n))
      MeasurableSet.univ (fun x _ => Lc.hasFDerivAt.hasFDerivWithinAt) hLinj.injOn
      (fun x => G (p + x))
    rw [image_univ, hLsurj.range_eq, Measure.restrict_univ] at this
    rw [this]
    simp only [hdet]
  have h3 : ∫ x, G (p + Lc x) = ∫ q, G (p + Aν b ν q) ∂(b.addHaar.prod volume) := by
    have := (measurePreserving_R0 b).integral_comp
      (R0e b).toHomeomorph.measurableEmbedding (fun x => G (p + Lc x))
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    show G (p + Aν b ν ((R0e b).symm (R0e b q))) = G (p + Aν b ν q)
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [h1, h2, integral_smul, h3, smul_eq_mul]

/-! ### `∫_E div A = 0` -/

/-- For a compactly supported `C¹` field `A` on `E`, `∫_E div A = 0`. -/
theorem integral_divB_eq_zero_of_hasCompactSupport (μ : Measure E) [μ.IsAddHaarMeasure] {A : E → E}
    (hA : ContDiff ℝ 1 A) (hAc : HasCompactSupport A) : ∫ y, divB b A y ∂μ = 0 := by
  -- a bump function equal to `1` near the support of `A`
  obtain ⟨R, hR⟩ := hAc.isCompact.isBounded.subset_closedBall 0
  let f : ContDiffBump (0 : E) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  have hf1 : ∀ y ∈ Metric.ball (0 : E) (max R 0 + 1), f y = 1 := fun y hy =>
    f.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hKball : tsupport A ⊆ Metric.ball (0 : E) (max R 0 + 1) := by
    intro y hy
    have := hR hy
    rw [Metric.mem_closedBall, dist_zero_right] at this
    rw [Metric.mem_ball, dist_zero_right]
    linarith [le_max_left R 0]
  have hcompK : IsCompact (Metric.closedBall (0 : E) (max R 0 + 2)) :=
    isCompact_closedBall 0 _
  have hIBP := integral_mul_divB b μ isOpen_univ hcompK (subset_univ _)
    (f.contDiff (n := 1)).contDiffOn
    (fun y _ hy => f.zero_of_le_dist (by
      rw [Metric.mem_closedBall, not_le] at hy
      exact hy.le)) hA.contDiffOn
  simp only [Measure.restrict_univ] at hIBP
  have hl : ∀ y, f y * divB b A y = divB b A y := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : E) (max R 0 + 1)
    · rw [hf1 y hy, one_mul]
    · have hyK : y ∉ tsupport A := fun h => hy (hKball h)
      have hz : fderiv ℝ A y = 0 := by
        have : A =ᶠ[𝓝 y] fun _ => (0 : E) := by
          filter_upwards [(isClosed_tsupport A).isOpen_compl.mem_nhds hyK] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        rw [this.fderiv_eq]; exact fderiv_const_apply 0
      simp [divB, hz]
  have hr : ∀ y, fderiv ℝ (fun y => f y) y (A y) = 0 := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : E) (max R 0 + 1)
    · have : (fun y => f y) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        exact hf1 z hz
      rw [this.fderiv_eq, fderiv_const_apply]; rfl
    · have hyK : y ∉ tsupport A := fun h => hy (hKball h)
      rw [image_eq_zero_of_notMem_tsupport hyK, map_zero]
  simp only [hl, hr, integral_zero, neg_zero] at hIBP
  exact hIBP

end PansuC2
