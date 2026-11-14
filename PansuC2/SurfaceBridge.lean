/-
The unit Pansu ball and sphere and the group operations of the statement surface (`PansuC2.Surface`,
a copy of `Challenge.lean`) are those of the development: `pansuBall = bubbleP`, `pansuSphere = surfP`,
`heisMul`, `heisDil` are the development's group law and dilation in the coordinates `toProd`.
-/
module

public import PansuC2.Boundary
public import PansuC2.Surface

@[expose] public section

open Complex Set

noncomputable section

namespace PansuC2

open Heis

/-- The unit Pansu ball of the surface is the development's `bubbleP` (same formula). -/
lemma pansuBall_eq_bubbleP (n : ℕ) :
    StableRigidity.pansuBall n = (bubbleP : Set (EuclideanSpace ℂ (Fin n) × ℝ)) := rfl

/-- The unit Pansu sphere `∂(unit Pansu ball)` is `{|z| ≤ 1, |t| = h_P(|z|)}` (the development's `surfP`). -/
theorem pansuSphere_eq_surfP (n : ℕ) :
    StableRigidity.pansuSphere n = (surfP : Set (EuclideanSpace ℂ (Fin n) × ℝ)) :=
  frontier_bubbleP

/-- The development's group law on `Heis` is the surface's `heisMul` (`ω z w = Im⟨z, w⟩`, `⟨z,w⟩ = Σ z_j \bar w_j`). -/
lemma toProd_mul_eq_heisMul {n : ℕ} (a q : Heis (EuclideanSpace ℂ (Fin n))) :
    toProd (a * q) = StableRigidity.heisMul (toProd a) (toProd q) := by
  have h : ω a.z q.z = (StableRigidity.herm a.z q.z).im := by
    rw [ω_euclidean]; rfl
  show ((a * q).z, (a * q).t) = _
  simp only [StableRigidity.heisMul, toProd, ← h]
  rfl

lemma toProd_dil_eq_heisDil {n : ℕ} (r : ℝ) (q : Heis (EuclideanSpace ℂ (Fin n))) :
    toProd (dil r q) = StableRigidity.heisDil r (toProd q) := rfl

end PansuC2
