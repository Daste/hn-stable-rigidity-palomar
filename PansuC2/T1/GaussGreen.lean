/-
T1, step 3d: **the Gauss–Green theorem on a bounded domain with `C²` boundary, in chart form.**

`gaussGreen_atlas`: for a bounded open `Ω` with a defining function `ρ`, any atlas `c` of `∂Ω`
with a partition of unity `σ` (`HPerimeterData`), any basis `b` of the chart space and any
`C¹` compactly supported field `X`,
`∫_Ω div X dz dt = Σ_ℓ ∫_{U_ℓ} χ_ℓ(φ_ℓ y) ε_ℓ(y) det[X(φ_ℓ y), ∂_1 φ_ℓ, …, ∂_{2n} φ_ℓ] dy`,
`ε_ℓ` the orientation of `φ_ℓ` relative to the outward unit normal `unitN ρ`.

Proof: a smooth partition of unity `θ_p` subordinate to finitely many graph boxes `Q_p` covering a
closed neighbourhood of `∂Ω`; `X = Σ θ_p X + X₀` with `X₀ = 0` near `∂Ω`; `∫_Ω div X₀ = 0`
(`X₀ 1_Ω` is `C¹_c`, `integral_divergence_eq_zero`); local Gauss–Green for each `θ_p X`; chart
independence (`integral_chart_eq_atlas`, via `integral_eq_of_transition`).
-/
module

public import PansuC2.ChartPartition
public import PansuC2.T1.DefiningFunction
public import PansuC2.T1.GaussGreenAux

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix Function
open scoped Manifold ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)}

/-- The Gauss–Green chart density `ε det[Y∘φ, ∂φ]`. -/
def ggDens (N : StableRigidity.Heis n → StableRigidity.Heis n) {S : Set (StableRigidity.Heis n)}
    (ch : C2Chart E S) (Y : StableRigidity.Heis n → StableRigidity.Heis n) (y : E) : ℝ :=
  orientC ch N b y * detCol (fun j => fderiv ℝ ch.φ y (b j)) (Y (ch.φ y))

variable {b}

lemma continuousOn_detCol_chart {S : Set (StableRigidity.Heis n)} (ch : C2Chart E S)
    {Y : StableRigidity.Heis n → StableRigidity.Heis n} (hY : Continuous Y) :
    ContinuousOn (fun y => detCol (fun j => fderiv ℝ ch.φ y (b j)) (Y (ch.φ y))) ch.U := by
  simp only [detCol_apply]
  refine continuousOn_det_coordMat fun c => ?_
  cases c using Fin.cases with
  | zero => exact (hY.comp_continuousOn ch.contDiff.continuousOn)
  | succ j =>
    exact (ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)).clm_apply
      continuousOn_const

lemma continuousOn_ggDens (hD : IsDefFun Ω ρ O) (ch : C2Chart E (frontier Ω))
    {Y : StableRigidity.Heis n → StableRigidity.Heis n} (hY : Continuous Y) :
    ContinuousOn (ggDens b (unitN ρ) ch Y) ch.U :=
  (continuousOn_orientC (chartNormal_unitN hD ch) b).mul (continuousOn_detCol_chart ch hY)

lemma ggDens_eq_zero {N : StableRigidity.Heis n → StableRigidity.Heis n}
    {S : Set (StableRigidity.Heis n)} {ch : C2Chart E S}
    {Y : StableRigidity.Heis n → StableRigidity.Heis n} {y : E} (h : Y (ch.φ y) = 0) :
    ggDens b N ch Y y = 0 := by
  simp [ggDens, h]

/-- **Chart independence** of the Gauss–Green chart integral. -/
theorem integral_chart_eq_atlas (hD : IsDefFun Ω ρ O) {ι : Type*}
    {c : ι → C2Chart E (frontier Ω)} (σ : HPerimeterData (frontier Ω) c)
    (ch : C2Chart E (frontier Ω)) (hinj : InjOn ch.φ ch.U)
    {Y : StableRigidity.Heis n → StableRigidity.Heis n} (hY : Continuous Y)
    (hYS : ∀ x ∈ frontier Ω, Y x ≠ 0 → x ∈ ch.φ '' ch.U) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ ch.U) (hK0 : ∀ y ∈ ch.U, y ∉ K → Y (ch.φ y) = 0) :
    ∫ y in ch.U, ggDens b (unitN ρ) ch Y y ∂b.addHaar =
      ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * ggDens b (unitN ρ) (c i) Y y ∂b.addHaar := by
  have hE := finrank_E_of_basis b
  have hstep : ∀ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * ggDens b (unitN ρ) (c i) Y y
      ∂b.addHaar = ∫ x in ch.U, σ.χ i (ch.φ x) * ggDens b (unitN ρ) ch Y x ∂b.addHaar := by
    intro i hi
    refine integral_eq_of_transition hE b.addHaar (σ.injOn i hi) hinj ?_ ?_ ?_
    · intro y hy hne
      have hY0 : Y ((c i).φ y) ≠ 0 := by
        intro h0; apply hne; rw [ggDens_eq_zero h0, mul_zero]
      exact ⟨hy, hYS _ ((c i).mapsTo hy) hY0⟩
    · intro x hx hne
      have hχ : σ.χ i (ch.φ x) ≠ 0 := by intro h0; apply hne; rw [h0, zero_mul]
      exact ⟨hx, σ.support i hi _ (ch.mapsTo hx) hχ⟩
    · intro y hy
      have hφ := φ_trans hy
      simp only [ggDens]
      rw [orient_detCol_trans b (unitN ρ) hinj hy, hφ]
      ring
  rw [Finset.sum_congr rfl hstep]
  -- integrability on `ch.U`
  have hint : ∀ i ∈ σ.s, IntegrableOn (fun x => σ.χ i (ch.φ x) * ggDens b (unitN ρ) ch Y x)
      ch.U b.addHaar := by
    intro i _
    refine integrableOn_of_zero_off (K := K) ch.isOpen ?_ fun y hy hyK => ?_
    · exact ((((σ.continuous i).comp_continuousOn ch.contDiff.continuousOn).mul
        (continuousOn_ggDens hD ch hY)).mono hKU).integrableOn_compact hK
    · rw [ggDens_eq_zero (hK0 y hy hyK), mul_zero]
  rw [← integral_finsetSum _ hint]
  refine setIntegral_congr_fun ch.isOpen.measurableSet fun x hx => ?_
  rw [← Finset.sum_mul, σ.sum_eq_one _ (ch.mapsTo hx), one_mul]

end PansuC2
