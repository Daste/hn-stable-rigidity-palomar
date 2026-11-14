/-
T1, step 3c: ingredients of the global Gauss–Green theorem.

* `integral_divergence_eq_zero`: `∫_{ℍⁿ} div Y = 0` for compactly supported `C¹` fields.
* `chartNormal_unitN`: `unitN ρ` is a unit normal of every `C²` chart of `∂Ω`.
* `orient_detCol_trans`: `ε det[w, ∂φ]` transforms as a density under chart transitions.
* `integral_chart_eq_atlas`: chart independence, `∫_U ε det[Y∘φ, ∂φ] = Σ_ℓ ∫ χ_ℓ ε_ℓ det[Y∘φ_ℓ, ∂φ_ℓ]`
  for a chart `φ` covering the part of `∂Ω` where `Y ≠ 0`.
-/
module

public import PansuC2.ChartPartition
public import PansuC2.ChartTransform
public import PansuC2.ChartTransition
public import PansuC2.T1.DefiningFunction

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix Function

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ}

/-! ### `∫ div Y = 0` -/

/-- **Integration by parts on `ℍⁿ`**: `∫ div Y dz dt = 0` for `Y ∈ C¹_c`. -/
theorem integral_divergence_eq_zero {Y : StableRigidity.Heis n → StableRigidity.Heis n}
    (hY : ContDiff ℝ 1 Y) (hYc : HasCompactSupport Y) :
    ∫ x, StableRigidity.divergence Y x = 0 := by
  classical
  haveI : (volume : Measure (StableRigidity.Heis n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  set B := Module.finBasis ℝ (StableRigidity.Heis n)
  have htr : ∀ x, StableRigidity.divergence Y x = ∑ c, B.coord c (fderiv ℝ Y x (B c)) := by
    intro x
    rw [StableRigidity.divergence, LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace]
    simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  simp_rw [htr]
  have hd : Continuous (fderiv ℝ Y) := hY.continuous_fderiv (by norm_num)
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun c _ => ?_
    have hcoord : Continuous (B.coord c) := (B.coord c).continuous_of_finiteDimensional
    have hg : ∀ x, HasFDerivAt (fun x => B.coord c (Y x)) ((B.coord c).toContinuousLinearMap.comp (fderiv ℝ Y x)) x :=
      fun x => (B.coord c).toContinuousLinearMap.hasFDerivAt.comp x
        ((hY.differentiable (by norm_num) x).hasFDerivAt)
    have hgc : HasCompactSupport (fun x => B.coord c (Y x)) := hYc.comp_left (map_zero _)
    have hgi : Integrable (fun x => B.coord c (Y x)) :=
      (hcoord.comp hY.continuous).integrable_of_hasCompactSupport hgc
    have hg'c : Continuous fun x => B.coord c (fderiv ℝ Y x (B c)) :=
      hcoord.comp (hd.clm_apply continuous_const)
    have hg'cs : HasCompactSupport fun x => B.coord c (fderiv ℝ Y x (B c)) := by
      refine HasCompactSupport.intro hYc.isCompact fun x hx => ?_
      have : fderiv ℝ Y x = 0 := by
        have : Y =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds hx] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        rw [this.fderiv_eq]; exact fderiv_const_apply 0
      simp [this]
    have hg'i : Integrable (fun x => B.coord c (fderiv ℝ Y x (B c))) :=
      hg'c.integrable_of_hasCompactSupport hg'cs
    have hIBP := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (f := fun _ => (1 : ℝ)) (f' := fun _ => (0 : ℝ)) (g := fun x => B.coord c (Y x))
      (g' := fun x => B.coord c (fderiv ℝ Y x (B c))) (v := B c)
      (B := ContinuousLinearMap.mul ℝ ℝ)
      (by simp)
      (by simpa using hg'i)
      (by simpa using hgi)
      (fun x _ => (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt (B c))
      (fun x _ => by
        have := (hg x).hasLineDerivAt (B c)
        simpa using this)
    simpa using hIBP
  · intro c _
    have hcoord : Continuous (B.coord c) := (B.coord c).continuous_of_finiteDimensional
    refine (hcoord.comp (hd.clm_apply continuous_const)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro hYc.isCompact fun x hx => ?_
    have : fderiv ℝ Y x = 0 := by
      have : Y =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds hx] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [this.fderiv_eq]; exact fderiv_const_apply 0
    simp [this]

/-! ### The unit normal is a normal of every chart -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)}

/-- `unitN ρ` is a unit normal of every `C²` chart of `∂Ω`. -/
theorem chartNormal_unitN (hD : IsDefFun Ω ρ O) (ch : C2Chart E (frontier Ω)) :
    ChartNormal ch (unitN ρ) where
  unit := fun q hq => unitN_unit (hD.fderiv_ne q (hD.frontier_subset hq))
  normal := by
    intro y hy v
    show g1pair (ofProd (ch.φ y)) (unitN ρ (ch.φ y)) (fderiv ℝ ch.φ y v) = 0
    rw [g1pair_unitN]
    have hφd : DifferentiableAt ℝ ch.φ y :=
      (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
    have hzero : fderiv ℝ (ρ ∘ ch.φ) y = 0 := by
      have : (ρ ∘ ch.φ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [ch.isOpen.mem_nhds hy] with y' hy'
        exact hD.eq_zero_of_mem_frontier' (ch.mapsTo hy')
      rw [this.fderiv_eq]
      exact fderiv_const_apply 0
    have hchain : fderiv ℝ (ρ ∘ ch.φ) y = (fderiv ℝ ρ (ch.φ y)).comp (fderiv ℝ ch.φ y) :=
      fderiv_comp y (hD.differentiable _) hφd
    have := congrArg (fun T : E →L[ℝ] ℝ => T v) (hchain.symm.trans hzero)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, _root_.zero_apply] at this
    rw [this, mul_zero]
  contDiff := by
    intro y hy
    have hφc : ContDiffAt ℝ 1 ch.φ y :=
      (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).of_le (by norm_num)
    exact ((contDiffAt_unitN hD.contDiff
      (hD.fderiv_ne _ (hD.frontier_subset (ch.mapsTo hy)))).comp y hφc).contDiffWithinAt

/-- `unitN ρ` is a unit normal of every atlas of `∂Ω`. -/
theorem isUnitNormal_unitN (hD : IsDefFun Ω ρ O) {ι : Type*}
    (c : ι → C2Chart E (frontier Ω)) : IsUnitNormal (frontier Ω) c (unitN ρ) :=
  ⟨fun q hq => unitN_unit (hD.fderiv_ne q (hD.frontier_subset hq)), fun i => (chartNormal_unitN hD (c i)).normal,
    fun i => (chartNormal_unitN hD (c i)).contDiff⟩

/-! ### Transformation law of `ε det[w, ∂φ]` -/

variable (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)

/-- `ε det[w, ∂φ] = |det Dτ| ε' det[w, ∂φ'] ∘ τ` under the transition `τ` of two charts. -/
lemma orient_detCol_trans (N : StableRigidity.Heis n → StableRigidity.Heis n)
    {S : Set (StableRigidity.Heis n)} {ch ch' : C2Chart E S} (hinj' : InjOn ch'.φ ch'.U)
    {y : E} (hy : y ∈ overlap ch ch') (w : StableRigidity.Heis n) :
    orientC ch N b y * detCol (fun j => fderiv ℝ ch.φ y (b j)) w =
      |LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)| *
        (orientC ch' N b (trans ch ch' y) *
          detCol (fun j => fderiv ℝ ch'.φ (trans ch ch' y) (b j)) w) := by
  have hE := finrank_E_of_basis b
  set d := LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)
  have hdet : detCol (fun j => fderiv ℝ ch.φ y (b j)) w =
      d * detCol (fun j => fderiv ℝ ch'.φ (trans ch ch' y) (b j)) w := by
    simp only [detCol_apply, cols_trans b hE hinj' hy]
    rw [det_coordMat_vecCons_comb, LinearMap.det_toMatrix]
  rw [orientC_trans b N hE hinj' hy, hdet, ← sign_mul_self d]
  ring

end PansuC2
