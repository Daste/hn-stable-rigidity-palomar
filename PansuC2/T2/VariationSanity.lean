/-
Sanity checks for T2 step R5 (`Variation.lean`): the hypotheses of the regularity theorem and of
`vp_derivs_of_HZeroEq` are satisfiable by non-trivial variations of the unit Pansu ball.
-/
module

public import PansuC2.T2.Variation
public import PansuC2.T2.Invariance

@[expose] public section

open Filter Topology Set MeasureTheory Function
open scoped ContDiff

noncomputable section

namespace PansuC2

namespace Var

variable {n : ℕ}

/-- The Euclidean translation family `Ψ_τ p = p + τ a`. -/
def transFam (a : StableRigidity.Heis n) (τ : ℝ) (p : StableRigidity.Heis n) :
    StableRigidity.Heis n := p + τ • a

lemma contDiff_transFam (a : StableRigidity.Heis n) : ContDiff ℝ ∞ (uncurry (transFam a)) :=
  contDiff_snd.add (contDiff_fst.smul contDiff_const)

lemma transFam_zero (a : StableRigidity.Heis n) : transFam a 0 = id := by
  funext p; simp [transFam]

lemma vel_transFam (a : StableRigidity.Heis n) : vel (transFam a) = fun _ => a := by
  funext p
  simp only [vel, transFam]
  exact ((((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p).deriv).trans (by simp)

/-- The translation family is a volume-preserving variation of every set. -/
lemma isVolumePreservingVariation_transFam (a : StableRigidity.Heis n)
    (Ω : Set (StableRigidity.Heis n)) :
    StableRigidity.IsVolumePreservingVariation Ω (transFam a) := by
  have : (volume : Measure (StableRigidity.Heis n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  refine ⟨contDiff_transFam a, transFam_zero a, Eventually.of_forall fun τ => ?_⟩
  have e : transFam a τ '' Ω = (fun p => p + τ • a) '' Ω := rfl
  rw [e, image_add_right, measure_preimage_add_right]

/-- **Non-vacuity of the regularity theorem**: for the unit Pansu ball and the (non-trivial)
translation variation `p + τ a`, the perimeter is differentiable near `0` with derivative
differentiable at `0`. -/
example (hn : 2 ≤ n) (a : StableRigidity.Heis n) :
    (∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ
      (StableRigidity.perimeterAlong (StableRigidity.pansuBall n) (transFam a)) τ) ∧
    DifferentiableAt ℝ
      (deriv (StableRigidity.perimeterAlong (StableRigidity.pansuBall n) (transFam a))) 0 :=
  (perimeterAlong_differentiable hn Inv.isOpen_pansuBall Inv.isBounded_pansuBall
    (hasC2Boundary_pansuBall n) (contDiff_transFam a) (transFam_zero a)).1

end Var

end PansuC2
