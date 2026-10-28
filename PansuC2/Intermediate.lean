/-
**Intermediate statement (not advertised).** CKL-RIG Theorem 1.1, direction (ii) ⇒ (i), in the
chart-functional model of the development (`C2_rigidity_general`), specialized to `ℍⁿ = ℂⁿ × ℝ` and with the
conclusion stated with the ordinary definitions of `PansuC2.Surface` (= `Challenge.lean`):
`S = a · δ_r 𝒮` with `heisMul`, `heisDil`, `pansuSphere`.

The hypotheses are still those of the chart model: `S` given by an atlas of `C²` charts with a
partition of unity (`HPerimeterData`) and a `C¹` unit normal, stability `VPStable` for the chart
functionals `P_c`, `V_c`, and `0 < V_c(Id)`. Connecting them to `HasC2Boundary`,
`horizontalPerimeter`, Lebesgue volume and `IsVolumePreservingStable` is target T1 of `PLAN.md`
(option A of the T0 design).
-/
module

public import PansuC2.Normalization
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

/-- The development's `modelSetDil a r = a · δ_r 𝒮`, written with the surface's operations. -/
theorem modelSetDil_eq {n : ℕ} (a : Heis (EuclideanSpace ℂ (Fin n))) (r : ℝ) :
    modelSetDil a r =
      (fun q => StableRigidity.heisMul (toProd a) (StableRigidity.heisDil r q)) ''
        StableRigidity.pansuSphere n := by
  rw [pansuSphere_eq_surfP]
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨toProd q, hq, by simp only [toProd_mul_eq_heisMul, toProd_dil_eq_heisDil]⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨Heis.ofProd q, hq, ?_⟩
    simp only [toProd_mul_eq_heisMul, toProd_dil_eq_heisDil, Heis.toProd_ofProd]

/-- **Intermediate form of CKL-RIG Theorem 1.1, (ii) ⇒ (i)** (chart-functional hypotheses, ordinary
conclusion). Let `n ≥ 2`, `S ⊆ ℍⁿ = ℂⁿ × ℝ` compact, covered by an atlas `c` of `C²` charts with a
partition of unity `σ` and a `C¹` unit normal `N`; suppose `S` is volume-preserving stable for the
chart functionals and the enclosed chart volume is positive. Then `S` is a left translate of a
Heisenberg dilate of the unit Pansu sphere: `S = a · δ_r 𝒮` for some `a ∈ ℍⁿ`, `r > 0`. -/
theorem stable_rigidity_chartModel {n : ℕ} (hn : 2 ≤ n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℝ E = 2 * n) {S : Set (StableRigidity.Heis n)} (hS : IsCompact S)
    {ι : Type*} (c : ι → C2Chart E S) {N : StableRigidity.Heis n → StableRigidity.Heis n}
    (hN : IsUnitNormal S c N) (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq (by rw [finrank_euclideanSpace_fin]; exact hE))) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq (by rw [finrank_euclideanSpace_fin]; exact hE))) N id) :
    ∃ a : StableRigidity.Heis n, ∃ r : ℝ, 0 < r ∧
      S = (fun q => StableRigidity.heisMul a (StableRigidity.heisDil r q)) ''
        StableRigidity.pansuSphere n := by
  have hn' : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rwa [finrank_euclideanSpace_fin]
  have hE' : Module.finrank ℝ E = 2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hE
  obtain ⟨a, r, hr, hSa, -, -⟩ := C2_rigidity_general hn' hE' hS c hN σ hst h0
  exact ⟨toProd a, r, hr, by rw [hSa, modelSetDil_eq]⟩

/-- `stable_rigidity_chartModel` with the radius: `r = 2n/h`, `h = (2n+1)P_c/((2n+2)V_c)` (`hStat`),
and `P_c(Id) > 0`. -/
theorem stable_rigidity_chartModel_radius {n : ℕ} (hn : 2 ≤ n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℝ E = 2 * n) {S : Set (StableRigidity.Heis n)} (hS : IsCompact S)
    {ι : Type*} (c : ι → C2Chart E S) {N : StableRigidity.Heis n → StableRigidity.Heis n}
    (hN : IsUnitNormal S c N) (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq (by rw [finrank_euclideanSpace_fin]; exact hE))) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq (by rw [finrank_euclideanSpace_fin]; exact hE))) N id) :
    ∃ a : StableRigidity.Heis n, ∃ r : ℝ, 0 < r ∧
      S = (fun q => StableRigidity.heisMul a (StableRigidity.heisDil r q)) ''
        StableRigidity.pansuSphere n ∧
      0 < σ.Pc (σ.cbasis (finrank_E_eq (by rw [finrank_euclideanSpace_fin]; exact hE))) id ∧
      r = 2 * (n : ℝ) /
        σ.hStat (σ.cbasis (finrank_E_eq (by rw [finrank_euclideanSpace_fin]; exact hE))) N := by
  have hn' : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rwa [finrank_euclideanSpace_fin]
  have hE' : Module.finrank ℝ E = 2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hE
  obtain ⟨a, r, hr, hSa, -, -, hP, hrad⟩ := C2_rigidity_general_radius hn' hE' hS c hN σ hst h0
  refine ⟨toProd a, r, hr, by rw [hSa, modelSetDil_eq], hP, ?_⟩
  rw [hrad, finrank_euclideanSpace_fin]

end PansuC2
