/-
Sanity checks for the definitions of the statement surface (`PansuC2.Surface` = `Challenge.lean`):
the group law is associative and agrees with the development's group `PansuC2.Heis`, the horizontal lift of the
coordinate vectors gives `X_j = ∂_{x_j} + y_j ∂_t` and `Y_j = ∂_{y_j} − x_j ∂_t`, the divergence of the
position field is `2n + 1`, the empty set has perimeter `0`, a half-space has `C²` boundary, and the
trivial variation is volume-preserving (so stability is not vacuous for lack of variations).
-/
module

public import PansuC2.Intermediate
public import PansuC2.Surface

@[expose] public section

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff

noncomputable section

namespace StableRigidity

variable {n : ℕ}

/-- The group law is associative (it is the group law of `PansuC2.Heis`). -/
lemma heisMul_assoc (p q r : Heis n) : heisMul (heisMul p q) r = heisMul p (heisMul q r) := by
  have h := congrArg PansuC2.Heis.toProd
    (mul_assoc (PansuC2.Heis.ofProd p) (PansuC2.Heis.ofProd q) (PansuC2.Heis.ofProd r))
  simp only [PansuC2.toProd_mul_eq_heisMul, PansuC2.Heis.toProd_ofProd] at h
  exact h

/-- `X_j = ∂_{x_j} + y_j ∂_t`: the horizontal lift of `e_j` has `t`-component `y_j`. -/
lemma horLift_single_one (p : Heis n) (j : Fin n) :
    horLift p (EuclideanSpace.single j 1) = (EuclideanSpace.single j 1, (p.1 j).im) := by
  simp [horLift, herm, PiLp.single_apply]

/-- `Y_j = ∂_{y_j} − x_j ∂_t`: the horizontal lift of `i e_j` has `t`-component `−x_j`. -/
lemma horLift_single_I (p : Heis n) (j : Fin n) :
    horLift p (EuclideanSpace.single j I) = (EuclideanSpace.single j I, -(p.1 j).re) := by
  simp [horLift, herm, PiLp.single_apply, apply_ite]

/-- The divergence of the position field `p ↦ p` is `dim ℍⁿ = 2n + 1`. -/
lemma divergence_id (p : Heis n) : divergence (fun q : Heis n => q) p = 2 * n + 1 := by
  rw [divergence, fderiv_fun_id]
  simp only [ContinuousLinearMap.coe_id, LinearMap.trace_id]
  rw [Module.finrank_prod, Module.finrank_self, finrank_real_of_complex, finrank_euclideanSpace_fin]
  push_cast; ring

/-- The empty set has horizontal perimeter `0`. -/
lemma horizontalPerimeter_empty : horizontalPerimeter (∅ : Set (Heis n)) = 0 := by
  simp [horizontalPerimeter]

/-- The lower half-space `{t < 0}` has `C²` boundary. -/
lemma hasC2Boundary_halfSpace : HasC2Boundary {p : Heis n | p.2 < 0} := by
  intro p _
  refine ⟨univ, isOpen_univ, mem_univ _, fun q => q.2, contDiff_snd.contDiffOn, fun q _ => ?_, ?_⟩
  · rw [fderiv_snd]
    intro h
    have := congrArg (fun L : Heis n →L[ℝ] ℝ => L (0, 1)) h
    simp at this
  · ext q; simp

/-- The trivial variation `Ψ_τ = Id` is volume-preserving. -/
lemma isVolumePreservingVariation_id (Ω : Set (Heis n)) :
    IsVolumePreservingVariation Ω (fun _ => id) := by
  refine ⟨?_, rfl, Eventually.of_forall fun _ => by simp⟩
  exact contDiff_snd

end StableRigidity
