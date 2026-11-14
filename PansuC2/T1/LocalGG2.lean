/-
T1, step 3b (continued): the local Gauss–Green theorem `LocalGraph.gaussGreen`.
See `LocalGG.lean` for the strategy.
-/
module

public import PansuC2.T1.LocalGG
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

/-! ### The densities in the shifted coordinates `(y, σ)`, `s = g(y) + σ` -/

variable (L X) in
/-- `T₁(y, σ) = div_y` of `y ↦ X̃_E(y, g y + σ)` (chain rule form). -/
def T1 (y : E) (σ : ℝ) : ℝ :=
  ∑ j, b.coord j ((fderiv ℝ (L.Xt X) (y, L.g y + σ) (b j, fderiv ℝ L.g y (b j))).1)

variable (L X) in
/-- `T₂(y, σ) = ∂_σ [X̃_t − dg_y(X̃_E)](y, g y + σ)`. -/
def T2 (y : E) (σ : ℝ) : ℝ :=
  (fderiv ℝ (L.Xt X) (y, L.g y + σ) (0, 1)).2 -
    fderiv ℝ L.g y ((fderiv ℝ (L.Xt X) (y, L.g y + σ) (0, 1)).1)

variable (L X) in
/-- `k(y, σ) = [X̃_t − dg_y(X̃_E)](y, g y + σ)`. -/
def kf (y : E) (σ : ℝ) : ℝ :=
  (L.Xt X (y, L.g y + σ)).2 - fderiv ℝ L.g y ((L.Xt X (y, L.g y + σ)).1)

variable (L X) in
/-- `A_σ(y) = X̃_E(y, g y + σ)`, extended by `0`. -/
def Af (σ : ℝ) (y : E) : E := L.ext0 (fun y σ => (L.Xt X (y, L.g y + σ)).1) (y, σ)

/-- The trace of `DX̃` splits as `T₁ + T₂` along the graph (chain rule). -/
lemma trace_eq_T1_add_T2 {y : E} (σ : ℝ) :
    LinearMap.trace ℝ (E × ℝ) (fderiv ℝ (L.Xt X) (y, L.g y + σ) : (E × ℝ) →ₗ[ℝ] (E × ℝ)) =
      L.T1 X y σ + L.T2 X y σ := by
  rw [trace_prod_eq b]
  set T := fderiv ℝ (L.Xt X) (y, L.g y + σ)
  set dg := fderiv ℝ L.g y
  have h1 : ∀ j, (T (b j, 0)).1 = (T (b j, dg (b j))).1 - dg (b j) • (T (0, 1)).1 := by
    intro j
    have : ((b j, 0) : E × ℝ) = (b j, dg (b j)) - dg (b j) • ((0 : E), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [this, map_sub, map_smul]
    rfl
  have h2 : ∑ j, dg (b j) * b.coord j ((T (0, 1)).1) = dg ((T (0, 1)).1) := by
    conv_rhs => rw [← b.sum_repr ((T (0, 1)).1)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [ContinuousLinearMap.coe_coe]
  simp only [h1, map_sub, map_smul, smul_eq_mul, Finset.sum_sub_distrib]
  rw [h2]
  simp only [T1, T2, T, dg]
  ring

/-! ### Support and continuity -/

section Hyp

variable (hX : ContDiff ℝ 1 X) (hXc : HasCompactSupport X) (hXQ : tsupport X ⊆ L.Q)

include hXQ in
lemma box_of_mem_tsupport {q : E × ℝ} (hq : q ∈ tsupport (L.Xt X)) : q ∈ L.box :=
  tsupport_Xt hXQ hq

include hXQ in
/-- If `(y, g y + σ)` lies in the support then `|σ| < 2η`. -/
lemma abs_lt_of_mem_tsupport {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ) {σ : ℝ}
    (h : (y, L.g y + σ) ∈ tsupport (L.Xt X)) : |σ| < 2 * L.η := by
  have h1 := (L.mem_box.mp (box_of_mem_tsupport hXQ h)).2
  have h2 := L.g_lt y hy
  simp only at h1
  calc |σ| = |(L.g y + σ) - L.g y| := by ring_nf
    _ ≤ |L.g y + σ| + |L.g y| := abs_sub _ _
    _ < 2 * L.η := by linarith

variable (L X) in
/-- The projection of the support of `X̃` to `E`. -/
def P1 : Set E := Prod.fst '' tsupport (L.Xt X)

include hXc in
lemma isCompact_P1 : IsCompact (L.P1 X) :=
  (hasCompactSupport_Xt hXc).isCompact.image continuous_fst

include hXQ in
lemma P1_subset : L.P1 X ⊆ Metric.ball (0 : E) L.δ := by
  rintro _ ⟨q, hq, rfl⟩
  exact (L.mem_box.mp (box_of_mem_tsupport hXQ hq)).1

lemma notMem_tsupport_of_notMem_P1 {y : E} (hy : y ∉ L.P1 X) (s : ℝ) :
    (y, s) ∉ tsupport (L.Xt X) := fun h => hy ⟨(y, s), h, rfl⟩

lemma T1_eq_zero {y : E} {σ : ℝ} (h : (y, L.g y + σ) ∉ tsupport (L.Xt X)) : L.T1 X y σ = 0 := by
  simp [T1, fderiv_Xt_eq_zero h]

lemma T2_eq_zero {y : E} {σ : ℝ} (h : (y, L.g y + σ) ∉ tsupport (L.Xt X)) : L.T2 X y σ = 0 := by
  simp [T2, fderiv_Xt_eq_zero h]

lemma kf_eq_zero {y : E} {σ : ℝ} (h : (y, L.g y + σ) ∉ tsupport (L.Xt X)) : L.kf X y σ = 0 := by
  simp [kf, image_eq_zero_of_notMem_tsupport h]

lemma continuousOn_graph_shift :
    ContinuousOn (fun q : E × ℝ => ((q.1, L.g q.1 + q.2) : E × ℝ))
      (Metric.ball (0 : E) L.δ ×ˢ univ) :=
  continuousOn_fst.prodMk ((L.g_cd.continuousOn.comp continuousOn_fst fun q hq => hq.1).add
    continuousOn_snd)

lemma continuousOn_dg :
    ContinuousOn (fun q : E × ℝ => fderiv ℝ L.g q.1) (Metric.ball (0 : E) L.δ ×ˢ univ) :=
  (L.g_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).comp continuousOn_fst
    fun q hq => hq.1

include hX in
lemma continuousOn_T1 : ContinuousOn (uncurry (L.T1 X)) (Metric.ball (0 : E) L.δ ×ˢ univ) := by
  have hD : ContinuousOn (fun q : E × ℝ => fderiv ℝ (L.Xt X) (q.1, L.g q.1 + q.2))
      (Metric.ball (0 : E) L.δ ×ˢ univ) :=
    ((contDiff_Xt hX).continuous_fderiv (by norm_num)).comp_continuousOn continuousOn_graph_shift
  have he : uncurry (L.T1 X) = fun q : E × ℝ => ∑ j, b.coord j
      ((fderiv ℝ (L.Xt X) (q.1, L.g q.1 + q.2) (b j, fderiv ℝ L.g q.1 (b j))).1) := rfl
  rw [he]
  refine continuousOn_finsetSum _ fun j _ => ?_
  have hc : Continuous (b.coord j) := (b.coord j).continuous_of_finiteDimensional
  refine hc.comp_continuousOn ?_
  refine ContinuousOn.fst ?_
  exact hD.clm_apply (continuousOn_const.prodMk (continuousOn_dg.clm_apply continuousOn_const))

include hX in
lemma continuousOn_T2 : ContinuousOn (uncurry (L.T2 X)) (Metric.ball (0 : E) L.δ ×ˢ univ) := by
  have hD : ContinuousOn (fun q : E × ℝ => fderiv ℝ (L.Xt X) (q.1, L.g q.1 + q.2) (0, 1))
      (Metric.ball (0 : E) L.δ ×ˢ univ) :=
    (((contDiff_Xt hX).continuous_fderiv (by norm_num)).comp_continuousOn
      continuousOn_graph_shift).clm_apply continuousOn_const
  exact hD.snd.sub (continuousOn_dg.clm_apply hD.fst)

include hX in
lemma continuousOn_kf : ContinuousOn (uncurry (L.kf X)) (Metric.ball (0 : E) L.δ ×ˢ univ) := by
  have hD : ContinuousOn (fun q : E × ℝ => L.Xt X (q.1, L.g q.1 + q.2))
      (Metric.ball (0 : E) L.δ ×ˢ univ) :=
    (contDiff_Xt hX).continuous.comp_continuousOn continuousOn_graph_shift
  exact hD.snd.sub (continuousOn_dg.clm_apply hD.fst)

include hX hXc hXQ in
lemma continuous_ext0_T1 : Continuous (L.ext0 (L.T1 X)) :=
  continuous_ext0 (continuousOn_T1 hX) (isCompact_P1 (L := L) hXc).isClosed (P1_subset (L := L) hXQ)
    fun _ _ hyP σ => T1_eq_zero (notMem_tsupport_of_notMem_P1 hyP _)

include hX hXc hXQ in
lemma continuous_ext0_T2 : Continuous (L.ext0 (L.T2 X)) :=
  continuous_ext0 (continuousOn_T2 hX) (isCompact_P1 (L := L) hXc).isClosed (P1_subset (L := L) hXQ)
    fun _ _ hyP σ => T2_eq_zero (notMem_tsupport_of_notMem_P1 hyP _)

include hX hXc hXQ in
lemma continuous_ext0_kf : Continuous (L.ext0 (L.kf X)) :=
  continuous_ext0 (continuousOn_kf hX) (isCompact_P1 (L := L) hXc).isClosed (P1_subset (L := L) hXQ)
    fun _ _ hyP σ => kf_eq_zero (notMem_tsupport_of_notMem_P1 hyP _)

include hXc hXQ in
/-- The extended densities are supported in `P₁ × [−2η, 2η]`. -/
lemma hasCompactSupport_ext0 {F : E → ℝ → ℝ}
    (hF : ∀ y σ, (y, L.g y + σ) ∉ tsupport (L.Xt X) → F y σ = 0) :
    HasCompactSupport (L.ext0 F) := by
  refine HasCompactSupport.intro ((isCompact_P1 (L := L) hXc).prod (isCompact_Icc (a := -(2 * L.η))
    (b := 2 * L.η))) fun q hq => ?_
  unfold ext0
  split_ifs with h
  · by_contra hne
    apply hq
    have hmem : (q.1, L.g q.1 + q.2) ∈ tsupport (L.Xt X) := by
      by_contra hc; exact hne (hF _ _ hc)
    refine ⟨⟨_, hmem, rfl⟩, ?_⟩
    have := abs_lt_of_mem_tsupport hXQ h hmem
    rw [abs_lt] at this
    exact ⟨this.1.le, this.2.le⟩
  · rfl

end Hyp

end LocalGraph

end PansuC2
