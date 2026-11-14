/-
T1, step 3 (end): **Gauss–Green theorem on bounded domains with `C²` boundary, chart form.**
-/
module

public import PansuC2.T1.GaussGreenGlobal
public import PansuC2.T1.LocalChart
public import PansuC2.T1.LocalGG
public import PansuC2.T1.LocalGGMain

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix Function
open scoped Manifold ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E}
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)}

namespace LocalGraph

variable {p : StableRigidity.Heis n} (L : LocalGraph b ρ O p)

lemma mem_image_of_mem_Q (hD : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) {x : StableRigidity.Heis n}
    (hxQ : x ∈ L.Q) (hxS : x ∈ frontier Ω) : x ∈ L.φ '' Metric.ball (0 : E) L.δ := by
  obtain ⟨q, hq, rfl⟩ := hxQ
  obtain ⟨hq1, hq2⟩ := L.mem_box.mp hq
  have h := (L.frontier_iff hD hΩ hq1 hq2).mp hxS
  refine ⟨q.1, hq1, ?_⟩
  show p + Aν b L.ν (q.1, L.g q.1) = p + L.e q
  rw [← h]; rfl

/-- The chart side of the local Gauss–Green formula equals the atlas side. -/
lemma integral_chart_eq_ggChart (hD : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) {ι : Type*}
    {c : ι → C2Chart E (frontier Ω)} (σ : HPerimeterData (frontier Ω) c)
    {Y : StableRigidity.Heis n → StableRigidity.Heis n} (hY : Continuous Y)
    (hYc : HasCompactSupport Y) (hYQ : tsupport Y ⊆ L.Q) :
    ∫ y in (L.chart hD hΩ).U, ggDens b (unitN ρ) (L.chart hD hΩ) Y y ∂b.addHaar =
      ggChart b (unitN ρ) σ Y := by
  set K : Set E := Prod.fst '' ((fun x => L.e.symm (x - p)) '' tsupport Y)
  have hK : IsCompact K := (hYc.isCompact.image
    (L.e.symm.continuous.comp (continuous_id.sub continuous_const))).image continuous_fst
  have hKU : K ⊆ (L.chart hD hΩ).U := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxQ := hYQ hx
    rw [Q_eq] at hxQ
    exact (L.mem_box.mp hxQ).1
  have hK0 : ∀ y ∈ (L.chart hD hΩ).U, y ∉ K → Y ((L.chart hD hΩ).φ y) = 0 := by
    intro y _ hyK
    by_contra hne
    apply hyK
    refine ⟨(y, L.g y), ⟨L.φ y, subset_tsupport _ hne, ?_⟩, rfl⟩
    show L.e.symm (p + Aν b L.ν (y, L.g y) - p) = (y, L.g y)
    rw [add_sub_cancel_left]
    exact L.e.symm_apply_apply _
  refine integral_chart_eq_atlas hD σ (L.chart hD hΩ) L.injOn_φ hY (fun x hxS hYx => ?_) hK hKU hK0
  exact L.mem_image_of_mem_Q hD hΩ (hYQ (subset_tsupport _ hYx)) hxS

end LocalGraph

/-- **Gauss–Green theorem on a bounded domain with `C²` boundary, chart form.** Let `Ω ⊆ ℍⁿ` be a
bounded open set with a `C²` defining function `ρ` (`Ω = {ρ < 0}` near `∂Ω`, `dρ ≠ 0` there), `c` an
atlas of `C²` charts of `∂Ω` with a partition of unity `σ`, `b` a basis of the chart space, and `X` a
compactly supported `C¹` vector field. Then
`∫_Ω div X dz dt = Σ_ℓ ∫_{U_ℓ} χ_ℓ(φ_ℓ y) ε_ℓ(y) det[X(φ_ℓ y), ∂_1 φ_ℓ(y), …, ∂_{2n} φ_ℓ(y)] dy`,
where `ε_ℓ = ±1` is the orientation of `φ_ℓ` relative to the outward unit normal `unitN ρ`, the
determinant is taken in Euclidean coordinates of `ℂⁿ × ℝ` and the partial derivatives and `dy` in
the basis `b`. -/
theorem gaussGreen_atlas (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hD : IsDefFun Ω ρ O)
    {ι : Type*} {c : ι → C2Chart E (frontier Ω)} (σ : HPerimeterData (frontier Ω) c)
    {X : StableRigidity.Heis n → StableRigidity.Heis n} (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) :
    ∫ x in Ω, StableRigidity.divergence X x = ggChart b (unitN ρ) σ X := by
  classical
  have hS : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- local graph data at every boundary point
  have hL : ∀ p : frontier Ω, LocalGraph b ρ O p.1 := fun p =>
    (exists_localGraph b hD p.2).some
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun p : frontier Ω => (hL p).Q)
    (fun p => (hL p).isOpen_Q) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hL ⟨x, hx⟩).mem_Q⟩)
  have hWo : IsOpen (⋃ p ∈ t, (hL p).Q) := isOpen_biUnion fun p _ => (hL p).isOpen_Q
  obtain ⟨δ, hδ, hδW⟩ := hS.exists_cthickening_subset_open hWo ht
  obtain ⟨θ, hθ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, StableRigidity.Heis n)
    Metric.isClosed_cthickening (fun p : t => (hL p.1).Q) (fun p => (hL p.1).isOpen_Q) (by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hδW hx)
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩)
  have hθc : ∀ p, ContDiff ℝ 1 (θ p) := fun p =>
    (contMDiff_iff_contDiff.mp (θ p).contMDiff).of_le (by simp)
  set Xp : t → StableRigidity.Heis n → StableRigidity.Heis n := fun p x => θ p x • X x
  set X0 : StableRigidity.Heis n → StableRigidity.Heis n :=
    fun x => (1 - ∑ p : t, θ p x) • X x
  have hdec : X = fun x => (∑ p : t, Xp p x) + X0 x := by
    funext x
    simp only [Xp, X0]
    rw [← Finset.sum_smul, ← add_smul]
    simp
  have hXp : ∀ p, ContDiff ℝ 1 (Xp p) := fun p => (hθc p).smul hX
  have hXpc : ∀ p, HasCompactSupport (Xp p) := fun p =>
    HasCompactSupport.intro hXc.isCompact fun x hx => by
      simp only [Xp, image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have hsumc : ContDiff ℝ 1 (fun x => ∑ p : t, θ p x) := ContDiff.sum fun p _ => hθc p
  have hX0 : ContDiff ℝ 1 X0 := (contDiff_const.sub hsumc).smul hX
  have hX0c : HasCompactSupport X0 :=
    HasCompactSupport.intro hXc.isCompact fun x hx => by
      simp only [X0, image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have hsum1 : ∀ x ∈ Metric.cthickening δ (frontier Ω), ∑ p : t, θ p x = 1 := by
    intro x hx
    rw [← finsum_eq_sum_of_fintype]
    exact θ.sum_eq_one hx
  have hX0zero : ∀ x ∈ Metric.thickening δ (frontier Ω), X0 x = 0 := by
    intro x hx
    simp only [X0, hsum1 x (Metric.thickening_subset_cthickening _ _ hx), sub_self, zero_smul]
  have hXpQ : ∀ p : t, tsupport (Xp p) ⊆ (hL p.1).Q := fun p =>
    (tsupport_smul_subset_left _ _).trans (hθ p)
  -- the left-hand side
  have hlhs : ∫ x in Ω, StableRigidity.divergence X x =
      (∑ p : t, ∫ x in Ω, StableRigidity.divergence (Xp p) x) +
        ∫ x in Ω, StableRigidity.divergence X0 x := by
    have hdiv : ∀ x, StableRigidity.divergence X x =
        (∑ p : t, StableRigidity.divergence (Xp p) x) + StableRigidity.divergence X0 x := by
      intro x
      conv_lhs => rw [hdec]
      rw [divergence_add (Differentiable.fun_sum fun p _ => (hXp p).differentiable (by norm_num))
        (hX0.differentiable (by norm_num)),
        divergence_sum _ fun p _ => (hXp p).differentiable (by norm_num)]
    simp_rw [hdiv]
    rw [integral_add (integrable_finsetSum _ fun p _ =>
        (integrable_divergence (hXp p) (hXpc p)).integrableOn)
        (integrable_divergence hX0 hX0c).integrableOn,
      integral_finsetSum _ fun p _ => (integrable_divergence (hXp p) (hXpc p)).integrableOn]
  have h0 : ∫ x in Ω, StableRigidity.divergence X0 x = 0 :=
    integral_divergence_eq_zero_of_vanish hΩ hX0 hX0c Metric.isOpen_thickening
      (fun x hx => Metric.self_subset_thickening hδ _ hx) hX0zero
  have hloc : ∀ p : t, ∫ x in Ω, StableRigidity.divergence (Xp p) x =
      ggChart b (unitN ρ) σ (Xp p) := by
    intro p
    rw [(hL p.1).gaussGreen hD hΩ (hXp p) (hXpc p) (hXpQ p)]
    exact (hL p.1).integral_chart_eq_ggChart hD hΩ σ (hXp p).continuous (hXpc p) (hXpQ p)
  -- the right-hand side
  have hrhs : ggChart b (unitN ρ) σ X =
      (∑ p : t, ggChart b (unitN ρ) σ (Xp p)) + ggChart b (unitN ρ) σ X0 := by
    conv_lhs => rw [hdec]
    rw [ggChart_add hD σ (continuous_finsetSum _ fun p _ => (hXp p).continuous) hX0.continuous,
      ggChart_sum hD σ _ fun p => (hXp p).continuous]
  have hrhs0 : ggChart b (unitN ρ) σ X0 = 0 :=
    ggChart_eq_zero σ fun x hx => hX0zero x (Metric.self_subset_thickening hδ _ hx)
  rw [hlhs, h0, hrhs, hrhs0, Finset.sum_congr rfl fun p _ => hloc p]

end PansuC2
