/-
T1, step 3b (end): the local Gauss–Green theorem `LocalGraph.gaussGreen`.
-/
module

public import PansuC2.T1.LocalChart
public import PansuC2.T1.LocalGG2
public import PansuC2.T1.LocalGGPrelim

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix Function

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E}
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)} {p : StableRigidity.Heis n}

namespace LocalGraph

variable {L : LocalGraph b ρ O p} {X : StableRigidity.Heis n → StableRigidity.Heis n}

variable (L X) in
/-- The region `{(y, s) : y ∈ B_δ, s < g(y)}` (the image of `Ω` near `p`). -/
def Bsub : Set (E × ℝ) := {q | q.1 ∈ Metric.ball (0 : E) L.δ ∧ q.2 < L.g q.1}

variable (L X) in
/-- `D = tr DX̃`. -/
def Dt (q : E × ℝ) : ℝ := LinearMap.trace ℝ (E × ℝ) (fderiv ℝ (L.Xt X) q : (E × ℝ) →ₗ[ℝ] (E × ℝ))

lemma isOpen_Bsub : IsOpen (L.Bsub) := by
  have h : L.Bsub = (Metric.ball (0 : E) L.δ ×ˢ univ) ∩
      (fun q : E × ℝ => L.g q.1 - q.2) ⁻¹' Ioi 0 := by
    ext q; simp [Bsub, sub_pos]
  rw [h]
  refine ContinuousOn.isOpen_inter_preimage ?_ (Metric.isOpen_ball.prod isOpen_univ) isOpen_Ioi
  exact (L.g_cd.continuousOn.comp continuousOn_fst fun q hq => hq.1).sub continuousOn_snd

lemma hasDerivAt_shift (y : E) (σ : ℝ) :
    HasDerivAt (fun σ => ((y, L.g y + σ) : E × ℝ)) ((0 : E), (1 : ℝ)) σ :=
  (hasDerivAt_const (x := σ) (c := y)).prodMk ((hasDerivAt_id' σ).const_add (L.g y))

section Hyp

variable (hX : ContDiff ℝ 1 X) (hXc : HasCompactSupport X) (hXQ : tsupport X ⊆ L.Q)

include hX in
lemma hasDerivAt_kf (y : E) (σ : ℝ) : HasDerivAt (L.kf X y) (L.T2 X y σ) σ := by
  have h1 : HasDerivAt (fun σ => L.Xt X (y, L.g y + σ))
      (fderiv ℝ (L.Xt X) (y, L.g y + σ) ((0 : E), (1 : ℝ))) σ :=
    ((contDiff_Xt hX).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt σ
      (hasDerivAt_shift y σ)
  have h2 := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt σ h1
  have h3 := ((fderiv ℝ L.g y).comp (ContinuousLinearMap.fst ℝ E ℝ)).hasFDerivAt.comp_hasDerivAt σ h1
  exact h2.sub h3

include hXc hXQ in
lemma integrable_slice {F : E → ℝ → ℝ} (hF : Continuous (L.ext0 F))
    (hF0 : ∀ y σ, (y, L.g y + σ) ∉ tsupport (L.Xt X) → F y σ = 0) (y : E) :
    Integrable (fun σ => L.ext0 F (y, σ)) := by
  refine (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * L.η)) (b := 2 * L.η)) fun σ hσ => ?_
  show L.ext0 F (y, σ) = 0
  unfold ext0
  split_ifs with h
  · apply hF0
    intro hmem
    have := abs_lt_of_mem_tsupport hXQ h hmem
    rw [abs_lt] at this
    exact hσ ⟨this.1.le, this.2.le⟩
  · rfl

include hX hXc hXQ in
lemma ftc_kf {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ) :
    ∫ σ in Iio 0, L.T2 X y σ = L.kf X y 0 := by
  rw [← integral_Iic_eq_integral_Iio]
  have hint : IntegrableOn (L.T2 X y) (Iic 0) := by
    have := integrable_slice hXc hXQ (continuous_ext0_T2 hX hXc hXQ)
      (fun y σ h => T2_eq_zero h) y
    have he : (fun σ => L.ext0 (L.T2 X) (y, σ)) = L.T2 X y := by
      funext σ; simp [ext0, hy]
    rw [he] at this
    exact this.integrableOn
  have htend : Tendsto (L.kf X y) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iic_mem_atBot (-(2 * L.η))] with σ hσ
    symm
    apply kf_eq_zero
    intro hmem
    have := abs_lt_of_mem_tsupport hXQ hy hmem
    rw [abs_lt] at this
    have : σ ≤ -(2 * L.η) := hσ
    linarith
  have := integral_Iic_of_hasDerivAt_of_tendsto' (fun σ _ => hasDerivAt_kf hX y σ) hint htend
  rw [this, sub_zero]

include hX hXc hXQ in
/-- The inner integral over `s` of the density of `∫_Ω div X`. -/
lemma inner_eq (y : E) :
    ∫ s, L.Bsub.indicator (L.Dt X) (y, s) =
      (∫ σ in Iio 0, L.ext0 (L.T1 X) (y, σ)) + L.ext0 (L.kf X) (y, 0) := by
  by_cases hy : y ∈ Metric.ball (0 : E) L.δ
  · have he1 : ∀ σ, L.ext0 (L.T1 X) (y, σ) = L.T1 X y σ := fun σ => by simp [ext0, hy]
    have he2 : L.ext0 (L.kf X) (y, 0) = L.kf X y 0 := by simp [ext0, hy]
    simp only [he1, he2]
    have h1 : (fun s => L.Bsub.indicator (L.Dt X) (y, s)) =
        (Iio (L.g y)).indicator (fun s => L.Dt X (y, s)) := by
      funext s
      by_cases hs : s < L.g y
      · rw [indicator_of_mem (show (y, s) ∈ L.Bsub from ⟨hy, hs⟩),
          indicator_of_mem (show s ∈ Iio (L.g y) from hs)]
      · rw [indicator_of_notMem (show (y, s) ∉ L.Bsub from fun h => hs h.2),
          indicator_of_notMem (show s ∉ Iio (L.g y) from hs)]
    rw [h1, integral_indicator measurableSet_Iio]
    have h2 : ∫ s in Iio (L.g y), L.Dt X (y, s) = ∫ σ in Iio 0, L.Dt X (y, L.g y + σ) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_add_left_eq_self _ (L.g y)]
      congr 1
      funext σ
      by_cases hσ : σ < 0
      · rw [indicator_of_mem (show L.g y + σ ∈ Iio (L.g y) by simp [hσ]),
          indicator_of_mem (show σ ∈ Iio 0 from hσ)]
      · rw [indicator_of_notMem (show L.g y + σ ∉ Iio (L.g y) by simp; linarith),
          indicator_of_notMem (show σ ∉ Iio 0 from hσ)]
    rw [h2]
    have h3 : ∫ σ in Iio 0, L.Dt X (y, L.g y + σ) =
        ∫ σ in Iio 0, (L.T1 X y σ + L.T2 X y σ) :=
      setIntegral_congr_fun measurableSet_Iio fun σ _ => trace_eq_T1_add_T2 σ
    have hi1 : Integrable (L.T1 X y) := by
      have := integrable_slice hXc hXQ (continuous_ext0_T1 hX hXc hXQ)
        (fun y σ h => T1_eq_zero h) y
      simpa only [he1] using this
    have hi2 : Integrable (L.T2 X y) := by
      have := integrable_slice hXc hXQ (continuous_ext0_T2 hX hXc hXQ)
        (fun y σ h => T2_eq_zero h) y
      have he : (fun σ => L.ext0 (L.T2 X) (y, σ)) = L.T2 X y := by
        funext σ; simp [ext0, hy]
      rwa [he] at this
    rw [h3, integral_add hi1.integrableOn hi2.integrableOn, ftc_kf hX hXc hXQ hy]
  · have h0 : ∀ s, L.Bsub.indicator (L.Dt X) (y, s) = 0 := fun s =>
      indicator_of_notMem (fun h => hy h.1) _
    simp [h0, ext0, hy]

variable [MeasurableSpace E] [BorelSpace E]

include hX hXc hXQ in
lemma integrable_ext0_T1 : Integrable (L.ext0 (L.T1 X)) (b.addHaar.prod volume) :=
  (continuous_ext0_T1 hX hXc hXQ).integrable_of_hasCompactSupport
    (hasCompactSupport_ext0 hXc hXQ fun _ _ h => T1_eq_zero h)

include hX hXc hXQ in
lemma integrable_J1 :
    Integrable (fun y => ∫ σ in Iio 0, L.ext0 (L.T1 X) (y, σ)) b.addHaar := by
  have hI : Integrable ((univ ×ˢ Iio 0).indicator (L.ext0 (L.T1 X))) (b.addHaar.prod volume) :=
    (integrable_ext0_T1 hX hXc hXQ).indicator (MeasurableSet.univ.prod measurableSet_Iio)
  refine hI.integral_prod_left.congr (Eventually.of_forall fun y => ?_)
  show ∫ σ, (univ ×ˢ Iio 0).indicator (L.ext0 (L.T1 X)) (y, σ) =
    ∫ σ in Iio 0, L.ext0 (L.T1 X) (y, σ)
  rw [← integral_indicator measurableSet_Iio]
  congr 1
  funext σ
  by_cases hσ : σ ∈ Iio (0 : ℝ)
  · rw [indicator_of_mem (show (y, σ) ∈ univ ×ˢ Iio (0 : ℝ) from ⟨mem_univ _, hσ⟩),
      indicator_of_mem hσ]
  · rw [indicator_of_notMem (show (y, σ) ∉ univ ×ˢ Iio (0 : ℝ) from fun h => hσ h.2),
      indicator_of_notMem hσ]

lemma Af_eq_zero_of_notMem {σ : ℝ} {y : E} (hy : y ∉ L.P1 X) : L.Af X σ y = 0 := by
  unfold Af ext0
  split_ifs with h
  · show (L.Xt X (y, L.g y + σ)).1 = 0
    rw [image_eq_zero_of_notMem_tsupport (notMem_tsupport_of_notMem_P1 hy _)]
    rfl
  · rfl

include hXc in
lemma Af_eventually_zero {σ : ℝ} {y : E} (hy : y ∉ L.P1 X) :
    L.Af X σ =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [(isCompact_P1 (L := L) hXc).isClosed.isOpen_compl.mem_nhds hy] with z hz
  exact Af_eq_zero_of_notMem hz

lemma Af_eventually_eq {σ : ℝ} {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ) :
    L.Af X σ =ᶠ[𝓝 y] fun y' => (L.Xt X (y', L.g y' + σ)).1 := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with y' hy'
  simp [Af, ext0, hy']

include hX in
lemma hasFDerivAt_Af_core {σ : ℝ} {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ) :
    HasFDerivAt (fun y' => (L.Xt X (y', L.g y' + σ)).1)
      ((ContinuousLinearMap.fst ℝ E ℝ).comp ((fderiv ℝ (L.Xt X) (y, L.g y + σ)).comp
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ L.g y)))) y := by
  have h1 : HasFDerivAt (fun y' => ((y', L.g y' + σ) : E × ℝ))
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ L.g y)) y :=
    (hasFDerivAt_id y).prodMk ((L.hasFDerivAt_g hy).add_const σ)
  exact (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp y
    (((contDiff_Xt hX).differentiable (by norm_num) _).hasFDerivAt.comp y h1)

include hX hXc hXQ in
lemma ext0_T1_eq_divB (σ : ℝ) (y : E) : L.ext0 (L.T1 X) (y, σ) = divB b (L.Af X σ) y := by
  by_cases hy : y ∈ Metric.ball (0 : E) L.δ
  · rw [divB, (Af_eventually_eq hy).fderiv_eq, (hasFDerivAt_Af_core hX hy).fderiv]
    simp [ext0, hy, T1]
  · have hyP : y ∉ L.P1 X := fun h => hy (P1_subset hXQ h)
    rw [divB, (Af_eventually_zero hXc hyP).fderiv_eq]
    simp [ext0, hy]

include hX hXc hXQ in
lemma contDiff_Af (σ : ℝ) : ContDiff ℝ 1 (L.Af X σ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Metric.ball (0 : E) L.δ
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (Af_eventually_eq hy)
    have hg : ContDiffAt ℝ 1 L.g y :=
      (L.g_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (by norm_num)
    exact contDiffAt_fst.comp y ((contDiff_Xt hX).contDiffAt.comp y
      (contDiffAt_id.prodMk (hg.add contDiffAt_const)))
  · have hyP : y ∉ L.P1 X := fun h => hy (P1_subset hXQ h)
    exact contDiffAt_const.congr_of_eventuallyEq (Af_eventually_zero hXc hyP)

include hXc in
lemma hasCompactSupport_Af (σ : ℝ) : HasCompactSupport (L.Af X σ) :=
  HasCompactSupport.intro (isCompact_P1 (L := L) hXc) fun y hy => Af_eq_zero_of_notMem hy

include hX hXc hXQ in
lemma integral_J1 : ∫ y, (∫ σ in Iio 0, L.ext0 (L.T1 X) (y, σ)) ∂b.addHaar = 0 := by
  set f : E → ℝ → ℝ := fun y σ => (univ ×ˢ Iio 0).indicator (L.ext0 (L.T1 X)) (y, σ)
  have e1 : ∀ y, ∫ σ in Iio 0, L.ext0 (L.T1 X) (y, σ) = ∫ σ, f y σ := by
    intro y
    rw [← integral_indicator measurableSet_Iio]
    congr 1
    funext σ
    by_cases hσ : σ ∈ Iio (0 : ℝ)
    · rw [indicator_of_mem hσ]
      exact (indicator_of_mem (show (y, σ) ∈ univ ×ˢ Iio (0 : ℝ) from ⟨mem_univ _, hσ⟩) _).symm
    · rw [indicator_of_notMem hσ]
      exact (indicator_of_notMem (show (y, σ) ∉ univ ×ˢ Iio (0 : ℝ) from fun h => hσ h.2) _).symm
  simp_rw [e1]
  have hI : Integrable (uncurry f) (b.addHaar.prod volume) := by
    have := (integrable_ext0_T1 hX hXc hXQ).indicator
      (MeasurableSet.univ.prod (measurableSet_Iio (a := (0 : ℝ))))
    exact this.congr (Eventually.of_forall fun q => rfl)
  rw [integral_integral_swap hI]
  have h0 : ∀ σ, ∫ y, f y σ ∂b.addHaar = 0 := by
    intro σ
    by_cases hσ : σ ∈ Iio (0 : ℝ)
    · have : ∀ y, f y σ = divB b (L.Af X σ) y := by
        intro y
        rw [← ext0_T1_eq_divB hX hXc hXQ]
        exact indicator_of_mem (show (y, σ) ∈ univ ×ˢ Iio (0 : ℝ) from ⟨mem_univ _, hσ⟩) _
      simp_rw [this]
      exact integral_divB_eq_zero_of_hasCompactSupport b.addHaar (contDiff_Af hX hXc hXQ σ) (hasCompactSupport_Af hXc σ)
    · have : ∀ y, f y σ = 0 := fun y =>
        indicator_of_notMem (show (y, σ) ∉ univ ×ˢ Iio (0 : ℝ) from fun h => hσ h.2) _
      simp [this]
  simp [h0]

end Hyp

end LocalGraph

end PansuC2
