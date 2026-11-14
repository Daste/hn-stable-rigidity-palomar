/-
T1, step 5d: **CKL-RIG Theorem 1.1, direction (ii) ⇒ (i), for the statement surface.**

From `HasC2Boundary`: a global defining function (`exists_isDefFun`), the graph atlas with a partition
of unity (`exists_graphAtlas`) and the outward unit normal (`isUnitNormal_unitN`); from
`IsVolumePreservingStable`: chart stability (`vpStable_of_stable`, via `P_c = P_H` and `V_c = |·|`);
`V_c(Id) = |Ω| > 0` (`volume_eq_Vc`). Then the chart-model theorem
(`stable_rigidity_chartModel`, i.e. `C2_rigidity_general`) gives `∂Ω = a · δ_r 𝒮`.
-/
module

public import PansuC2.Intermediate
public import PansuC2.Surface
public import PansuC2.T1.Atlas
public import PansuC2.T1.GaussGreenAux
public import PansuC2.T1.Perimeter
public import PansuC2.T1.Stability
public import PansuC2.T1.Volume

@[expose] public section

open Complex Filter Topology Set MeasureTheory

noncomputable section

namespace PansuC2

/-- **Stability rigidity (CKL-RIG Theorem 1.1, (ii) ⇒ (i)).** Let `n ≥ 2` and `Ω ⊆ ℍⁿ` a bounded
nonempty open set with `C²` boundary. If `Ω` is volume-preserving stable for the horizontal perimeter,
then its boundary is a left translate of a Heisenberg dilate of the unit Pansu sphere:
`∂Ω = a · δ_r 𝒮` for some `a ∈ ℍⁿ`, `r > 0`. -/
theorem stable_rigidity_surface {n : ℕ} (hn : 2 ≤ n) {Ω : Set (StableRigidity.Heis n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hC2 : StableRigidity.HasC2Boundary Ω) (hst : StableRigidity.IsVolumePreservingStable Ω) :
    ∃ a : StableRigidity.Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => StableRigidity.heisMul a (StableRigidity.heisDil r q)) ''
        StableRigidity.pansuSphere n := by
  obtain ⟨ρ, O, hD⟩ := exists_isDefFun hΩ hC2
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n :=
    finrank_euclideanSpace_fin
  have hEV : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) =
      Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) := by
    rw [hE, finrank_real_of_complex, finrank_euclideanSpace_fin]
  set b0 := Module.finBasisOfFinrankEq ℝ (EuclideanSpace ℝ (Fin (2 * n))) hEV
  set c := graphAtlas b0 hD hΩ
  obtain ⟨σ⟩ := exists_graphAtlas b0 hΩ hb hD
  have hS : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  refine stable_rigidity_chartModel hn hE hS c (isUnitNormal_unitN hD c) σ
    (vpStable_of_stable hΩ hb hne hD σ _ hst) ?_
  rw [← volume_eq_Vc hΩ hb hD σ]
  exact volume_pos_toReal hΩ hb hne

/-- **Stability rigidity with the radius (CKL-RIG Theorem 1.1, (ii) ⇒ (i), radius `2n/h` of the
addendum with `h` of CKL-RIG Lemma 3.1).** Under the hypotheses of `stable_rigidity_surface`,
`∂Ω = a · δ_r 𝒮` with `r = 2n(2n+2)|Ω| / ((2n+1) P_H(Ω))`. -/
theorem stable_rigidity_surface_radius {n : ℕ} (hn : 2 ≤ n) {Ω : Set (StableRigidity.Heis n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hC2 : StableRigidity.HasC2Boundary Ω) (hst : StableRigidity.IsVolumePreservingStable Ω) :
    ∃ a : StableRigidity.Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => StableRigidity.heisMul a (StableRigidity.heisDil r q)) ''
        StableRigidity.pansuSphere n ∧
      r = 2 * n * (2 * n + 2) * (volume Ω).toReal /
        ((2 * n + 1) * (StableRigidity.horizontalPerimeter Ω).toReal) := by
  obtain ⟨ρ, O, hD⟩ := exists_isDefFun hΩ hC2
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n :=
    finrank_euclideanSpace_fin
  have hEV : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) =
      Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) := by
    rw [hE, finrank_real_of_complex, finrank_euclideanSpace_fin]
  set b0 := Module.finBasisOfFinrankEq ℝ (EuclideanSpace ℝ (Fin (2 * n))) hEV
  set c := graphAtlas b0 hD hΩ
  obtain ⟨σ⟩ := exists_graphAtlas b0 hΩ hb hD
  have hS : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨a, r, hr, hSa, hP, hrad⟩ := stable_rigidity_chartModel_radius hn hE hS c
    (isUnitNormal_unitN hD c) σ (vpStable_of_stable hΩ hb hne hD σ _ hst)
    (by rw [← volume_eq_Vc hΩ hb hD σ]; exact volume_pos_toReal hΩ hb hne)
  refine ⟨a, r, hr, hSa, ?_⟩
  have hV := (volume_pos_toReal hΩ hb hne).ne'
  rw [hrad, horizontalPerimeter_eq_Pc hΩ hb hD σ, ENNReal.toReal_ofReal hP.le,
    HPerimeterData.hStat, ← volume_eq_Vc hΩ hb hD σ, finrank_real_of_complex,
    finrank_euclideanSpace_fin]
  have hP' := hP.ne'
  push_cast
  field_simp

end PansuC2
