/-
T1, step 2d: **a bounded domain with a `C²` defining function carries an atlas of injective graph
charts of its boundary with a partition of unity** (`exists_graphAtlas`), and `unitN ρ` is a unit
normal of it (`isUnitNormal_unitN`).
-/
module

public import PansuC2.HPerimeterExists
public import PansuC2.T1.GaussGreenThm
public import PansuC2.T1.LocalChart

@[expose] public section

open Complex Filter Topology Set MeasureTheory

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)}

/-- The graph atlas of `∂Ω`, indexed by the boundary points. -/
def graphAtlas (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (hD : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) (p : frontier Ω) : C2Chart E (frontier Ω) :=
  (exists_localGraph b hD p.2).some.chart hD hΩ

/-- **Graph atlas with a partition of unity.** -/
theorem exists_graphAtlas (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hD : IsDefFun Ω ρ O) :
    Nonempty (HPerimeterData (frontier Ω) (graphAtlas b hD hΩ)) := by
  have hS : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  set L : ∀ p : frontier Ω, LocalGraph b ρ O p.1 := fun p => (exists_localGraph b hD p.2).some
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun p : frontier Ω => (L p).Q)
    (fun p => (L p).isOpen_Q) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (L ⟨x, hx⟩).mem_Q⟩)
  refine exists_HPerimeterData (graphAtlas b hD hΩ) t hS (fun x hx => ?_) fun p _ => (L p).injOn_φ
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨p, hp, (L p).mem_image_of_mem_Q hD hΩ hxp hx⟩

end PansuC2
