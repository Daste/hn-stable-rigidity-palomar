/-
Lifts of horizontal vectors to a chart (`liftC`, Cramer's formula), the projection `projPerp` and the
quadratic forms behind the centre energy and `|E_u|²` (setting of CKL-RIG Theorem 4.1).
-/
module

public import PansuC2.MeanCurvatureChart

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### Frame sums through a fixed basis -/

section FrameSum

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The projection onto `ν^⊥`. -/
def projPerp (ν x : V) : V := x - inner ℝ ν x • ν

/-- **Frame sums do not depend on the frame**: for an orthonormal basis `E_a` of `ν^⊥` (`ν` a unit
vector) and a linear map `L`, `Σ_a ‖L E_a‖² = Σ_b ‖L(P e_b)‖²`, `e_b = eV`, `P = projPerp ν`. -/
theorem frame_sum_eq {ν : V} (hν : ‖ν‖ = 1) {H : Submodule ℝ V} (hH : H = (ℝ ∙ ν)ᗮ)
    {ι : Type*} [Fintype ι] (Eb : OrthonormalBasis ι ℝ H) (L : V →ₗ[ℝ] W) :
    ∑ a, ‖L (Eb a : V)‖ ^ 2 = ∑ b, ‖L (projPerp ν (eV b))‖ ^ 2 := by
  subst hH
  -- `P x = Σ_a ⟨E_a, x⟩ E_a`
  have hP : ∀ x : V, projPerp ν x = ∑ a, inner ℝ (Eb a : V) x • (Eb a : V) := by
    intro x
    have hmem : projPerp ν x ∈ (ℝ ∙ ν)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [projPerp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν]
      ring
    have h1 := Eb.sum_repr' ⟨projPerp ν x, hmem⟩
    have h2 := congrArg (Submodule.subtype _) h1
    simp only [map_sum, map_smul, Submodule.subtype_apply] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have hEa : inner ℝ (Eb a : V) ν = 0 := by
      have := (Eb a).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
      rw [real_inner_comm]; exact this
    rw [Submodule.coe_inner]
    simp only [projPerp, inner_sub_right, inner_smul_right, hEa, mul_zero, sub_zero]
  -- reduce to scalar functionals
  have key : ∀ h : V →ₗ[ℝ] ℝ, ∑ b, h (projPerp ν (eV b)) ^ 2 = ∑ a, h (Eb a : V) ^ 2 := by
    intro h
    set w : V := ∑ a, h (Eb a : V) • (Eb a : V)
    have hw : ∀ b, h (projPerp ν (eV b)) = inner ℝ (eV b) w := by
      intro b
      rw [hP, map_sum]
      simp only [map_smul, smul_eq_mul, w, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [real_inner_comm]; ring
    simp only [hw]
    rw [onb_sum_inner_sq eV w]
    have hwH : w ∈ (ℝ ∙ ν)ᗮ := Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Eb a).2
    have h2 := onb_sum_inner_sq Eb ⟨w, hwH⟩
    have h3 : ‖(⟨w, hwH⟩ : (ℝ ∙ ν)ᗮ)‖ = ‖w‖ := rfl
    rw [h3] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Submodule.coe_inner]
    simp only [w]
    have ho : Orthonormal ℝ fun a => (Eb a : V) :=
      Eb.orthonormal.comp_linearIsometry (Submodule.subtypeₗᵢ _)
    rw [ho.inner_right_fintype]
  set f := stdOrthonormalBasis ℝ W
  calc ∑ a, ‖L (Eb a : V)‖ ^ 2 = ∑ a, ∑ c, inner ℝ (f c) (L (Eb a : V)) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [onb_sum_inner_sq f]
    _ = ∑ c, ∑ a, inner ℝ (f c) (L (Eb a : V)) ^ 2 := Finset.sum_comm
    _ = ∑ c, ∑ b, inner ℝ (f c) (L (projPerp ν (eV b))) ^ 2 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        exact (key ((innerₗ W (f c)) ∘ₗ L)).symm
    _ = ∑ b, ∑ c, inner ℝ (f c) (L (projPerp ν (eV b))) ^ 2 := Finset.sum_comm
    _ = ∑ b, ‖L (projPerp ν (eV b))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [onb_sum_inner_sq f]

end FrameSum

/-! ### The lift by Cramer's rule -/

section Lift

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) [FiniteDimensional ℝ E]
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- Cramer's formula for the lift of `X`: `Σ_k det[n₀, ∂φ with ∂_kφ ← hor X] / det[n₀, ∂φ] · b_k`. -/
def liftC (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) (X : V) : E :=
  ∑ k, (detCol (Function.update (colsD b ch.φ y) k (hor (ch.φ y) X))
    (ofFrameC (ch.φ y) (N (ch.φ y))) / chartDet ch N b y) • b k

lemma liftC_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) {X : V} (hX : X ∈ horSpace (N (ch.φ y))) :
    liftC b ch N y X = lift ch y X := by
  set v := lift ch y X
  have hv : fderiv ℝ ch.φ y v = hor (ch.φ y) X := fderiv_lift hE hN hy hX
  have hsum : hor (ch.φ y) X = ∑ l, b.repr v l • colsD b ch.φ y l := by
    rw [← hv]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    simp only [map_smul]
    rfl
  have hc := chartDet_ne_zero hN b hy
  have hdet : detCol (colsD b ch.φ y) (ofFrameC (ch.φ y) (N (ch.φ y))) = chartDet ch N b y := rfl
  simp only [liftC, hsum, detCol_update_comb, hdet, mul_div_assoc, div_self hc, mul_one]
  exact b.sum_repr v

/-- The lift as a linear map. -/
def liftCL (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) : V →ₗ[ℝ] E where
  toFun := liftC b ch N y
  map_add' X X' := by
    simp only [liftC, hor_add, detCol_update_add, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' r X := by
    simp only [liftC, hor_smul, detCol_update_smul, RingHom.id_apply, Finset.smul_sum, smul_smul,
      mul_div_assoc]

lemma continuousOn_liftC (hN : ChartNormal ch N) :
    ContinuousOn (fun q : E × V => liftC b ch N q.1 q.2) (ch.U ×ˢ univ) := by
  intro q hq
  have hy : q.1 ∈ ch.U := hq.1
  have hU : ch.U ×ˢ (univ : Set V) ∈ 𝓝 q := (ch.isOpen.prod isOpen_univ).mem_nhds hq
  have hφ : ContinuousAt (fun q : E × V => ch.φ q.1) q :=
    (ch.continuousAt hy).comp continuousAt_fst
  refine ContinuousAt.continuousWithinAt ?_
  refine tendsto_finsetSum _ fun k _ => ContinuousAt.smul ?_ continuousAt_const
  refine ContinuousAt.div ?_ ?_ (chartDet_ne_zero hN b hy)
  · simp only [detCol_eq_detΩ]
    refine continuous_detΩ.continuousAt.comp (continuousAt_pi.mpr fun c => ?_)
    cases c using Fin.cases with
    | zero =>
      simpa [Function.comp_def] using (continuousAt_ofFrameC hN hy).comp (continuousAt_fst (p := q))
    | succ l =>
      simp only [Matrix.cons_val_succ]
      by_cases hl : l = k
      · subst hl
        simp only [Function.update_self]
        have : (fun q : E × V => hor (ch.φ q.1) q.2) =
            fun q => (q.2, -inner ℝ (I • (ch.φ q.1).1) q.2) := by
          funext q; simp [hor, rip_eq_real_inner]
        rw [this]
        exact continuousAt_snd.prodMk ((hφ.fst.const_smul I).inner continuousAt_snd).neg
      · simp only [Function.update_of_ne hl]
        exact (((contDiffOn_colsD_apply ch.isOpen ch.contDiff l).continuousOn).continuousAt
          (ch.isOpen.mem_nhds hy)).comp continuousAt_fst
  · exact ((continuousOn_chartDet hN b).continuousAt (ch.isOpen.mem_nhds hy)).comp
      continuousAt_fst

lemma continuousAt_liftC_comp (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) {X : E → V}
    (hX : ContinuousAt X y) : ContinuousAt (fun z => liftC b ch N z (X z)) y := by
  have h := (continuousOn_liftC b hN).continuousAt
    ((ch.isOpen.prod isOpen_univ).mem_nhds (show (y, X y) ∈ ch.U ×ˢ univ from ⟨hy, trivial⟩))
  exact ContinuousAt.comp (g := fun q : E × V => liftC b ch N q.1 q.2) (f := fun z => (z, X z))
    h (continuousAt_id.prodMk hX)

/-- The lift is bounded on compact parts of the chart (for `|X| ≤ R`). -/
lemma exists_liftC_bound (hN : ChartNormal ch N) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U)
    (R : ℝ) : ∃ B, 0 ≤ B ∧ ∀ y ∈ K, ∀ X : V, ‖X‖ ≤ R → ‖liftC b ch N y X‖ ≤ B := by
  have hc : IsCompact (K ×ˢ Metric.closedBall (0 : V) R) := hK.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn ((continuousOn_liftC b hN).mono
    (prod_mono hKU (subset_univ _)))
  refine ⟨max B 0, le_max_right _ _, fun y hy X hX => ?_⟩
  exact (hB (y, X) ⟨hy, by simpa using hX⟩).trans (le_max_left _ _)

end Lift

/-! ### The densities `|E_u|²` and `𝔢` through the fixed basis -/

section Densities

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) [FiniteDimensional ℝ E]
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- `|E_u|² = Σ_b (P e_b u + ⟨Z, P e_b⟩)²`, `P` the projection onto `𝒟 ∩ TΣ`. -/
def EuForm (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) : ℝ :=
  ∑ k, (uDer ch N y (liftC b ch N y (projPerp (nuC ch N y) (eV k))) +
    rip (I • nuC ch N y) (projPerp (nuC ch N y) (eV k))) ^ 2

/-- `|D^H_Σ z₀|² = Σ_b |P e_b z₀|²`. -/
def zForm (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) : ℝ :=
  ∑ k, ‖zDer ch N y (liftC b ch N y (projPerp (nuC ch N y) (eV k)))‖ ^ 2

lemma horSpace_eq {M : V × ℝ} (h0 : M.1 ≠ 0) : horSpace M = (ℝ ∙ nuOf M)ᗮ := by
  rw [horSpace, nuOf_eq_smul, Submodule.span_singleton_smul_eq
    (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.mpr h0)))]

lemma EuSqC_eq_form (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    EuSqC ch N y = EuForm b ch N y := by
  set L : V →ₗ[ℝ] ℝ := (uDer ch N y : E →ₗ[ℝ] ℝ) ∘ₗ liftCL b ch N y +
    innerₗ V (I • nuC ch N y)
  have hL : ∀ X, L X = uDer ch N y (liftC b ch N y X) + rip (I • nuC ch N y) X := by
    intro X; simp [L, liftCL, rip_eq_real_inner]
  have h := frame_sum_eq (ν := nuC ch N y) (norm_nuOf hreg) (horSpace_eq hreg)
    (hframe (N (ch.φ y))) L
  simp only [Real.norm_eq_abs, sq_abs, hL] at h
  rw [EuSqC, frameSum, EuForm]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans h
  rw [liftC_eq b hE hN hy (hframe (N (ch.φ y)) k).2]

lemma centreEnergyC_eq_form (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    centreEnergyC ch N y = zForm b ch N y + EuForm b ch N y := by
  set L : V →ₗ[ℝ] V := (zDer ch N y : E →ₗ[ℝ] V) ∘ₗ liftCL b ch N y
  have hL : ∀ X, L X = zDer ch N y (liftC b ch N y X) := fun X => rfl
  have h := frame_sum_eq (ν := nuC ch N y) (norm_nuOf hreg) (horSpace_eq hreg)
    (hframe (N (ch.φ y))) L
  simp only [hL] at h
  rw [← EuSqC_eq_form b hE hN hy hreg, centreEnergyC, EuSqC, frameSum, frameSum, zForm, ← h,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [liftC_eq b hE hN hy (hframe (N (ch.φ y)) k).2]

omit [FiniteDimensional ℂ V] in
lemma continuousAt_projPerp {ν : E → V} {y : E} (hν : ContinuousAt ν y) (x : V) :
    ContinuousAt (fun z => projPerp (ν z) x) y := by
  unfold projPerp
  have h1 : ContinuousAt (fun z => inner ℝ (ν z) x) y := hν.inner continuousAt_const
  exact continuousAt_const.sub (h1.smul hν)
