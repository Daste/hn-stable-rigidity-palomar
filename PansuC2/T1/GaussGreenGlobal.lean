/-
T1, step 3d (statement): **Gauss–Green theorem on bounded `C²` domains, chart form**
(`gaussGreen_atlas`). See `GaussGreen.lean` for the strategy.
-/
module

public import PansuC2.ChartPartition
public import PansuC2.T1.GaussGreen
public import PansuC2.T1.GaussGreenAux

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix Function
open scoped Manifold ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ}

/-! ### The divergence -/

lemma divergence_eq_sum_basis (B : Module.Basis (Fin (Module.finrank ℝ (StableRigidity.Heis n))) ℝ
    (StableRigidity.Heis n)) (Y : StableRigidity.Heis n → StableRigidity.Heis n)
    (x : StableRigidity.Heis n) :
    StableRigidity.divergence Y x = ∑ c, B.coord c (fderiv ℝ Y x (B c)) := by
  classical
  rw [StableRigidity.divergence, LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace]
  simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply]

lemma continuous_divergence {Y : StableRigidity.Heis n → StableRigidity.Heis n}
    (hY : ContDiff ℝ 1 Y) : Continuous (StableRigidity.divergence Y) := by
  set B := Module.finBasis ℝ (StableRigidity.Heis n)
  have he : StableRigidity.divergence Y = fun x => ∑ c, B.coord c (fderiv ℝ Y x (B c)) :=
    funext (divergence_eq_sum_basis B Y)
  rw [he]
  have hd : Continuous (fderiv ℝ Y) := hY.continuous_fderiv (by norm_num)
  refine continuous_finsetSum _ fun c _ => ?_
  have hc : Continuous (B.coord c) := (B.coord c).continuous_of_finiteDimensional
  exact hc.comp (hd.clm_apply continuous_const)

lemma fderiv_eq_zero_of_notMem_tsupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : StableRigidity.Heis n → F} {x : StableRigidity.Heis n} (hx : x ∉ tsupport Y) :
    fderiv ℝ Y x = 0 := by
  have : Y =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds hx] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  rw [this.fderiv_eq]; exact fderiv_const_apply 0

lemma integrable_divergence {Y : StableRigidity.Heis n → StableRigidity.Heis n}
    (hY : ContDiff ℝ 1 Y) (hYc : HasCompactSupport Y) :
    Integrable (StableRigidity.divergence Y) := by
  refine (continuous_divergence hY).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro hYc.isCompact fun x hx => ?_
  simp [StableRigidity.divergence, fderiv_eq_zero_of_notMem_tsupport hx]

lemma divergence_sum {ι : Type*} (s : Finset ι) {Y : ι → StableRigidity.Heis n →
    StableRigidity.Heis n} (hY : ∀ i ∈ s, Differentiable ℝ (Y i)) (x : StableRigidity.Heis n) :
    StableRigidity.divergence (fun x => ∑ i ∈ s, Y i x) x =
      ∑ i ∈ s, StableRigidity.divergence (Y i) x := by
  rw [StableRigidity.divergence, fderiv_fun_sum fun i hi => hY i hi x]
  simp only [StableRigidity.divergence, ContinuousLinearMap.toLinearMap_sum, map_sum]

lemma divergence_add {Y Z : StableRigidity.Heis n → StableRigidity.Heis n}
    (hY : Differentiable ℝ Y) (hZ : Differentiable ℝ Z) (x : StableRigidity.Heis n) :
    StableRigidity.divergence (fun x => Y x + Z x) x =
      StableRigidity.divergence Y x + StableRigidity.divergence Z x := by
  rw [StableRigidity.divergence, fderiv_fun_add (hY x) (hZ x)]
  simp only [StableRigidity.divergence, ContinuousLinearMap.toLinearMap_add, map_add]

/-- If `Y ∈ C¹_c` vanishes near `∂Ω`, then `∫_Ω div Y = 0`. -/
theorem integral_divergence_eq_zero_of_vanish {Ω : Set (StableRigidity.Heis n)} (hΩ : IsOpen Ω)
    {Y : StableRigidity.Heis n → StableRigidity.Heis n} (hY : ContDiff ℝ 1 Y)
    (hYc : HasCompactSupport Y) {W : Set (StableRigidity.Heis n)} (hW : IsOpen W)
    (hSW : frontier Ω ⊆ W) (hY0 : ∀ x ∈ W, Y x = 0) :
    ∫ x in Ω, StableRigidity.divergence Y x = 0 := by
  classical
  set Y1 : StableRigidity.Heis n → StableRigidity.Heis n := fun x => if x ∈ Ω then Y x else 0
  have hin : ∀ x ∈ Ω, Y1 =ᶠ[𝓝 x] Y := fun x hx => by
    filter_upwards [hΩ.mem_nhds hx] with z hz
    simp [Y1, hz]
  have hout : ∀ x ∉ Ω, Y1 =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    by_cases hxW : x ∈ W
    · filter_upwards [hW.mem_nhds hxW] with z hz
      by_cases hzΩ : z ∈ Ω
      · simp [Y1, hzΩ, hY0 z hz]
      · simp [Y1, hzΩ]
    · have hxc : x ∉ closure Ω := by
        intro hcl
        exact hxW (hSW ⟨hcl, by rw [hΩ.interior_eq]; exact hx⟩)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with z hz
      have hzΩ : z ∉ Ω := fun h => hz (subset_closure h)
      simp [Y1, hzΩ]
  have hY1 : ContDiff ℝ 1 Y1 := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact hY.contDiffAt.congr_of_eventuallyEq (hin x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hout x hx)
  have hY1c : HasCompactSupport Y1 := by
    refine HasCompactSupport.intro hYc.isCompact fun x hx => ?_
    by_cases hxΩ : x ∈ Ω
    · simp [Y1, hxΩ, image_eq_zero_of_notMem_tsupport hx]
    · simp [Y1, hxΩ]
  have h1 : ∫ x in Ω, StableRigidity.divergence Y x = ∫ x in Ω, StableRigidity.divergence Y1 x := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    simp only [StableRigidity.divergence, (hin x hx).fderiv_eq]
  have h2 : ∫ x in Ω, StableRigidity.divergence Y1 x = ∫ x, StableRigidity.divergence Y1 x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    simp [StableRigidity.divergence, (hout x hx).fderiv_eq]
  rw [h1, h2, integral_divergence_eq_zero hY1 hY1c]

/-! ### Linearity of the chart side -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)}

/-- The chart side of the Gauss–Green formula, `Σ_ℓ ∫ χ_ℓ ε_ℓ det[Y∘φ_ℓ, ∂φ_ℓ]`. -/
def ggChart (N : StableRigidity.Heis n → StableRigidity.Heis n)
    {S : Set (StableRigidity.Heis n)} {ι : Type*} {c : ι → C2Chart E S}
    (σ : HPerimeterData S c) (Y : StableRigidity.Heis n → StableRigidity.Heis n) : ℝ :=
  ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * ggDens b N (c i) Y y ∂b.addHaar

variable {b}

lemma integrableOn_ggChart_term (hD : IsDefFun Ω ρ O) {ι : Type*}
    {c : ι → C2Chart E (frontier Ω)} (σ : HPerimeterData (frontier Ω) c) {i : ι} (hi : i ∈ σ.s)
    {Y : StableRigidity.Heis n → StableRigidity.Heis n} (hY : Continuous Y) :
    IntegrableOn (fun y => σ.χ i ((c i).φ y) * ggDens b (unitN ρ) (c i) Y y) (c i).U
      b.addHaar := by
  obtain ⟨K, hK, hKU, hK0⟩ := σ.compactSupport i hi
  refine integrableOn_of_zero_off (K := K) (c i).isOpen ?_ fun y hy hyK => ?_
  · exact ((((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mul
      (continuousOn_ggDens hD (c i) hY)).mono hKU).integrableOn_compact hK
  · rw [hK0 y hy hyK, zero_mul]

lemma ggDens_sum {N : StableRigidity.Heis n → StableRigidity.Heis n}
    {S : Set (StableRigidity.Heis n)} (ch : C2Chart E S) {κ : Type*} (t : Finset κ)
    (Y : κ → StableRigidity.Heis n → StableRigidity.Heis n) (y : E) :
    ggDens b N ch (fun x => ∑ k ∈ t, Y k x) y = ∑ k ∈ t, ggDens b N ch (Y k) y := by
  simp only [ggDens, map_sum, Finset.mul_sum]

lemma ggChart_sum (hD : IsDefFun Ω ρ O) {ι : Type*} {c : ι → C2Chart E (frontier Ω)}
    (σ : HPerimeterData (frontier Ω) c) {κ : Type*} (t : Finset κ)
    {Y : κ → StableRigidity.Heis n → StableRigidity.Heis n} (hY : ∀ k, Continuous (Y k)) :
    ggChart b (unitN ρ) σ (fun x => ∑ k ∈ t, Y k x) = ∑ k ∈ t, ggChart b (unitN ρ) σ (Y k) := by
  simp only [ggChart, ggDens_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact integral_finsetSum _ fun k _ => integrableOn_ggChart_term hD σ hi (hY k)

lemma ggChart_add (hD : IsDefFun Ω ρ O) {ι : Type*} {c : ι → C2Chart E (frontier Ω)}
    (σ : HPerimeterData (frontier Ω) c) {Y Z : StableRigidity.Heis n → StableRigidity.Heis n}
    (hY : Continuous Y) (hZ : Continuous Z) :
    ggChart b (unitN ρ) σ (fun x => Y x + Z x) =
      ggChart b (unitN ρ) σ Y + ggChart b (unitN ρ) σ Z := by
  simp only [ggChart, ggDens, map_add, mul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact integral_add (integrableOn_ggChart_term hD σ hi hY) (integrableOn_ggChart_term hD σ hi hZ)

lemma ggChart_eq_zero {N : StableRigidity.Heis n → StableRigidity.Heis n}
    {S : Set (StableRigidity.Heis n)} {ι : Type*} {c : ι → C2Chart E S}
    (σ : HPerimeterData S c) {Y : StableRigidity.Heis n → StableRigidity.Heis n}
    (hY : ∀ x ∈ S, Y x = 0) : ggChart b N σ Y = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have : ∫ y in (c i).U, σ.χ i ((c i).φ y) * ggDens b N (c i) Y y ∂b.addHaar =
      ∫ y in (c i).U, (0 : ℝ) ∂b.addHaar :=
    setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => by
      simp only [ggDens_eq_zero (hY _ ((c i).mapsTo hy)), mul_zero]
  rw [this, integral_zero]

end Chart

end PansuC2
