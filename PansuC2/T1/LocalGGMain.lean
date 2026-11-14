/-
T1, step 3b (statement): **local Gauss–Green theorem** in a graph chart (`LocalGraph.gaussGreen`).
-/
module

public import PansuC2.T1.LocalChart
public import PansuC2.T1.LocalGG3
public import PansuC2.T1.LocalGGPrelim

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix Function

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E}
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)} {p : StableRigidity.Heis n}

namespace LocalGraph

variable {L : LocalGraph b ρ O p} {X : StableRigidity.Heis n → StableRigidity.Heis n}

section Hyp

variable (hD : IsDefFun Ω ρ O) (hΩ : IsOpen Ω)
  (hX : ContDiff ℝ 1 X) (hXc : HasCompactSupport X) (hXQ : tsupport X ⊆ L.Q)

include hX hXc hXQ in
lemma continuous_Dt : Continuous (L.Dt X) := by
  have he : L.Dt X = fun q => ∑ j, b.coord j ((fderiv ℝ (L.Xt X) q (b j, 0)).1) +
      (fderiv ℝ (L.Xt X) q (0, 1)).2 := by
    funext q
    exact trace_prod_eq (E := E) b (fderiv ℝ (L.Xt X) q : (E × ℝ) →ₗ[ℝ] (E × ℝ))
  rw [he]
  have hd := (contDiff_Xt (L := L) hX).continuous_fderiv (by norm_num)
  refine Continuous.add (continuous_finsetSum _ fun j _ => ?_) (hd.clm_apply continuous_const).snd
  have hc : Continuous (b.coord j) := (b.coord j).continuous_of_finiteDimensional
  exact hc.comp (hd.clm_apply continuous_const).fst

include hX hXc hXQ in
lemma integrable_indicator_Dt :
    Integrable (L.Bsub.indicator (L.Dt X)) (b.addHaar.prod volume) := by
  refine Integrable.indicator ?_ isOpen_Bsub.measurableSet
  refine (continuous_Dt hX hXc hXQ).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (hasCompactSupport_Xt (L := L) hXc).isCompact fun q hq => ?_
  simp [Dt, fderiv_Xt_eq_zero hq]

include hD hΩ hX hXQ in
lemma lhs_eq : ∫ x in Ω, StableRigidity.divergence X x =
    |L.ν.2| * ∫ q, L.Bsub.indicator (L.Dt X) q ∂(b.addHaar.prod volume) := by
  rw [← integral_indicator hΩ.measurableSet, integral_eq_Aν (b := b) L.ν L.ν2 p]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  show Ω.indicator (StableRigidity.divergence X) (p + Aν b L.ν q) = L.Bsub.indicator (L.Dt X) q
  have hdiv : StableRigidity.divergence X (p + Aν b L.ν q) = L.Dt X q :=
    divergence_conj L.e p q (hX.differentiable (by norm_num) _)
  by_cases hq : q ∈ L.box
  · obtain ⟨hq1, hq2⟩ := L.mem_box.mp hq
    have hmem : p + Aν b L.ν q ∈ Ω ↔ q ∈ L.Bsub := by
      have := L.mem_iff hD hq1 hq2
      rw [show ((q.1, q.2) : E × ℝ) = q from rfl] at this
      rw [this]
      exact ⟨fun h => ⟨hq1, h⟩, fun h => h.2⟩
    by_cases hΩq : p + Aν b L.ν q ∈ Ω
    · rw [indicator_of_mem hΩq, indicator_of_mem (hmem.mp hΩq), hdiv]
    · rw [indicator_of_notMem hΩq, indicator_of_notMem (fun h => hΩq (hmem.mpr h))]
  · have hqK : q ∉ tsupport (L.Xt X) := fun h => hq (box_of_mem_tsupport hXQ h)
    have hD0 : L.Dt X q = 0 := by simp [Dt, fderiv_Xt_eq_zero hqK]
    have h1 : Ω.indicator (StableRigidity.divergence X) (p + Aν b L.ν q) = 0 := by
      by_cases hΩq : p + Aν b L.ν q ∈ Ω
      · rw [indicator_of_mem hΩq, hdiv, hD0]
      · rw [indicator_of_notMem hΩq]
    have h2 : L.Bsub.indicator (L.Dt X) q = 0 := by
      by_cases hB : q ∈ L.Bsub
      · rw [indicator_of_mem hB, hD0]
      · rw [indicator_of_notMem hB]
    rw [h1, h2]

include hX hXc hXQ in
lemma integrable_kf0 : Integrable (fun y => L.ext0 (L.kf X) (y, 0)) b.addHaar := by
  refine ((continuous_ext0_kf hX hXc hXQ).comp
    (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_P1 (L := L) hXc) fun y hy => ?_
  show L.ext0 (L.kf X) (y, 0) = 0
  unfold ext0
  split_ifs with h
  · exact kf_eq_zero (notMem_tsupport_of_notMem_P1 hy _)
  · rfl

include hD hΩ in
lemma rhs_eq :
    ∫ y in Metric.ball (0 : E) L.δ, orientC (L.chart hD hΩ) (unitN ρ) b y *
        detCol (fun j => fderiv ℝ (L.chart hD hΩ).φ y (b j)) (X ((L.chart hD hΩ).φ y))
          ∂b.addHaar =
      |L.ν.2| * ∫ y, L.ext0 (L.kf X) (y, 0) ∂b.addHaar := by
  rw [← integral_const_mul, ← integral_indicator Metric.isOpen_ball.measurableSet]
  congr 1
  funext y
  by_cases hy : y ∈ Metric.ball (0 : E) L.δ
  · rw [indicator_of_mem hy]
    have hX' : X ((L.chart hD hΩ).φ y) =
        Aν b L.ν ((L.Xt X (y, L.g y)).1, (L.Xt X (y, L.g y)).2) := by
      show X (p + Aν b L.ν (y, L.g y)) = L.e (L.e.symm (X (p + L.e (y, L.g y))))
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [hX', L.orient_detCol_A hD hΩ hy]
    simp [ext0, hy, kf]
  · rw [indicator_of_notMem hy]
    simp [ext0, hy]

include hD hΩ hX hXc hXQ in
/-- **Local Gauss–Green theorem.** For a `C¹` field `X` with compact support in the box `Q` of local
graph data at a boundary point,
`∫_Ω div X dz dt = ∫_{U} ε(y) det[X(φ y), ∂_1 φ(y), …, ∂_{2n} φ(y)] d(b.addHaar)(y)`,
where `φ : U → ∂Ω` is the graph chart and `ε` its orientation relative to the unit normal
`unitN ρ` (outward: `dρ(N) > 0`). -/
theorem gaussGreen :
    ∫ x in Ω, StableRigidity.divergence X x =
      ∫ y in (L.chart hD hΩ).U, orientC (L.chart hD hΩ) (unitN ρ) b y *
        detCol (fun j => fderiv ℝ (L.chart hD hΩ).φ y (b j)) (X ((L.chart hD hΩ).φ y))
          ∂b.addHaar := by
  rw [lhs_eq hD hΩ hX hXQ, chart_U, rhs_eq hD hΩ]
  congr 1
  rw [integral_prod _ (integrable_indicator_Dt hX hXc hXQ)]
  simp_rw [inner_eq hX hXc hXQ]
  rw [integral_add (integrable_J1 hX hXc hXQ) (integrable_kf0 hX hXc hXQ),
    integral_J1 hX hXc hXQ, zero_add]

end Hyp

end LocalGraph

end PansuC2
