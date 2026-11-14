/-
Finiteness of `𝓔 = ∫_Σ 𝔢 dσ_H` and `∫_Σ |E_u|² dσ_H` (CKL-RIG Theorem 4.1: "by CKL-RIG Lemma 3.5,
`𝔢` and `|∇^H_Σ u|²` are bounded near the characteristic set").

The densities are frame sums over an orthonormal frame of `𝒟 ∩ TΣ` chosen point by point
(`hframe`), so their measurability is not automatic. We prove:
* `frame_sum_eq`: a frame sum `Σ_a ‖L E_a‖²` equals `Σ_b ‖L(P e_b)‖²` for a fixed orthonormal basis
  `e_b` of `V` and `P x = x − ⟨ν, x⟩ν` the projection onto `𝒟 ∩ TΣ = ν_H^⊥`;
* `liftC`: Cramer's formula for the lift of a horizontal vector to the chart, continuous in `y`;
* hence `𝔢` and `|E_u|²` are continuous on `Σ_reg` in every chart, and bounded on compact parts of the
  charts, because `|Du| ≤ 2|DN|` (`norm_fderiv_tiltC_le`, the bound of CKL-RIG Lemma 3.5 for
  `∇^H_Σ u`), the lift is bounded, and `z₀` is `C¹` (the properties of the reconstructed centre).
-/
module

public import PansuC2.CharNull
public import PansuC2.ChartDivergence
public import PansuC2.ChartPartition
public import PansuC2.FluxIdentity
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

lemma continuousOn_EuForm (hN : ChartNormal ch N) :
    ContinuousOn (EuForm b ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  intro y hyr
  obtain ⟨hy, hreg⟩ := hyr
  have hν := continuousAt_nuC hN hy hreg
  have hu : ContinuousAt (uDer ch N) y :=
    ((contDiffAt_tiltC hN hy hreg).fderiv_right (m := 0) le_rfl).continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  refine tendsto_finsetSum _ fun k _ => ContinuousAt.pow ?_ 2
  refine (hu.clm_apply (continuousAt_liftC_comp b hN hy (continuousAt_projPerp hν _))).add ?_
  simp only [rip_eq_real_inner]
  exact (hν.const_smul I).inner (continuousAt_projPerp hν _)

lemma continuousOn_zForm (hN : ChartNormal ch N) :
    ContinuousOn (zForm b ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  intro y hyr
  obtain ⟨hy, hreg⟩ := hyr
  have hν := continuousAt_nuC hN hy hreg
  have hz : ContinuousAt (zDer ch N) y :=
    ((contDiffAt_cenC_z hN hy).fderiv_right (m := 0) le_rfl).continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  refine tendsto_finsetSum _ fun k _ => ContinuousAt.pow ?_ 2
  exact (hz.clm_apply (continuousAt_liftC_comp b hN hy (continuousAt_projPerp hν _))).norm

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
/-- **`|∇u| ≤ 2|DN|`** at noncharacteristic points (`|Du| = |DN_T|/|N_H|` and
`|DN_T| ≤ 2|N_H||DN|` by `N_T DN_T = −⟨N_H, DN_H⟩`); this is the bound
`|∇^H_Σ u| ≤ C` of CKL-RIG Lemma 3.5, in every chart. -/
lemma norm_fderiv_tiltC_le (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    ‖fderiv ℝ (tiltC ch N) y‖ ≤ 2 * ‖fderiv ℝ (fun z => N (ch.φ z)) y‖ := by
  rw [(hasFDerivAt_tiltC hN hy hreg).fderiv]
  have hpos : 0 < ‖(N (ch.φ y)).1‖ := norm_pos_iff.mpr hreg
  have hu := hN.unit _ (ch.mapsTo hy)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, abs_norm]
  set D := fderiv ℝ (fun z => N (ch.φ z)) y
  set a := ‖(N (ch.φ y)).1‖
  set t := (N (ch.φ y)).2
  have hrel := snd_mul_fderiv_snd hN hy v
  have hDv : ‖D v‖ ≤ ‖D‖ * ‖v‖ := D.le_opNorm v
  have h1 : |(D v).2| ≤ ‖D v‖ := (Real.norm_eq_abs _).symm.le.trans (norm_snd_le _)
  have h2 : |t| * |(D v).2| ≤ a * ‖D v‖ := by
    rw [← abs_mul, hrel, abs_neg, rip_eq_real_inner]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg _))
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg t]
  have ht1 : |t| ≤ 1 := by
    have : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    rw [← sq_le_one_iff_abs_le_one]; exact this
  have hkey : |(D v).2| ≤ 2 * a * ‖D v‖ := by
    have e : |(D v).2| = |(D v).2| * (t ^ 2 + a ^ 2) := by rw [add_comm, hu]; ring
    have ht2 : t ^ 2 = |t| * |t| := by rw [abs_mul_abs_self, sq]
    rw [e, ht2]
    have : |(D v).2| * (|t| * |t| + a ^ 2) =
        |t| * (|t| * |(D v).2|) + a * (a * |(D v).2|) := by ring
    rw [this]
    have h3 : a * |(D v).2| ≤ a * ‖D v‖ := mul_le_mul_of_nonneg_left h1 hpos.le
    have h4 : |t| * (|t| * |(D v).2|) ≤ 1 * (a * ‖D v‖) :=
      mul_le_mul ht1 h2 (by positivity) zero_le_one
    have h5 : a * (a * |(D v).2|) ≤ 1 * (a * ‖D v‖) :=
      mul_le_mul ha1 h3 (by positivity) zero_le_one
    linarith
  rw [inv_mul_le_iff₀ hpos]
  calc |(D v).2| ≤ 2 * a * ‖D v‖ := hkey
    _ ≤ 2 * a * (‖D‖ * ‖v‖) := by gcongr
    _ = a * (2 * ‖D‖ * ‖v‖) := by ring

omit [FiniteDimensional ℂ V] in
lemma norm_projPerp_le {ν : V} (hν : ‖ν‖ = 1) (x : V) : ‖projPerp ν x‖ ≤ 2 * ‖x‖ := by
  unfold projPerp
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, hν, mul_one, Real.norm_eq_abs]
  have := abs_real_inner_le_norm ν x
  rw [hν, one_mul] at this
  linarith

/-- `|E_u|²` and `𝔢` are bounded on compact parts of the chart (CKL-RIG Lemma 3.5). -/
lemma exists_form_bound (hN : ChartNormal ch N) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ ch.U) : ∃ C, ∀ y ∈ K, (N (ch.φ y)).1 ≠ 0 →
      |EuForm b ch N y| ≤ C ∧ |zForm b ch N y| ≤ C := by
  obtain ⟨BL, hBL0, hBL⟩ := exists_liftC_bound b hN hK hKU 2
  obtain ⟨BN, hBN0, hBN⟩ := exists_nonneg_bound (F := E →L[ℝ] V × ℝ) hK
    ((hN.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl).mono hKU)
  have hzc : ContDiffOn ℝ 1 (fun y => (cenC ch N y).z) ch.U := fun y hy =>
    (contDiffAt_cenC_z hN hy).contDiffWithinAt
  obtain ⟨Bz, hBz0, hBz⟩ := exists_nonneg_bound (F := E →L[ℝ] V) hK
    ((hzc.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl).mono hKU)
  refine ⟨𝔪 * ((2 * BN * BL + 2) ^ 2 + (Bz * BL) ^ 2), fun y hy hreg => ?_⟩
  have hν : ‖nuC ch N y‖ = 1 := norm_nuOf hreg
  have hP : ∀ k, ‖projPerp (nuC ch N y) (eV k)‖ ≤ 2 := fun k =>
    (norm_projPerp_le hν _).trans (by rw [(eV (V := V)).orthonormal.1 k, mul_one])
  have hu : ‖uDer ch N y‖ ≤ 2 * BN :=
    (norm_fderiv_tiltC_le hN (hKU hy) hreg).trans (by
      have h := hBN y hy
      rw [show (N ∘ ch.φ) = fun z => N (ch.φ z) from rfl] at h
      linarith)
  have hterm1 : ∀ k, (uDer ch N y (liftC b ch N y (projPerp (nuC ch N y) (eV k))) +
      rip (I • nuC ch N y) (projPerp (nuC ch N y) (eV k))) ^ 2 ≤ (2 * BN * BL + 2) ^ 2 := by
    intro k
    have hl := hBL y hy _ (hP k)
    have a1 : |uDer ch N y (liftC b ch N y (projPerp (nuC ch N y) (eV k)))| ≤ 2 * BN * BL := by
      rw [← Real.norm_eq_abs]
      refine ((uDer ch N y).le_opNorm _).trans ?_
      exact mul_le_mul hu hl (norm_nonneg _) (by positivity)
    have a2 : |rip (I • nuC ch N y) (projPerp (nuC ch N y) (eV k))| ≤ 2 := by
      rw [rip_eq_real_inner]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_smul, norm_I, one_mul, hν, one_mul]; exact hP k
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add a1 a2)) 2
  have hterm2 : ∀ k, ‖zDer ch N y (liftC b ch N y (projPerp (nuC ch N y) (eV k)))‖ ^ 2 ≤
      (Bz * BL) ^ 2 := by
    intro k
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine ((zDer ch N y).le_opNorm _).trans ?_
    exact mul_le_mul (hBz y hy) (hBL y hy _ (hP k)) (norm_nonneg _) hBz0
  have hsum1 : EuForm b ch N y ≤ 𝔪 * (2 * BN * BL + 2) ^ 2 := by
    refine (Finset.sum_le_sum fun k _ => hterm1 k).trans ?_
    simp
  have hsum2 : zForm b ch N y ≤ 𝔪 * (Bz * BL) ^ 2 := by
    refine (Finset.sum_le_sum fun k _ => hterm2 k).trans ?_
    simp
  have hn1 : 0 ≤ EuForm b ch N y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn2 : 0 ≤ zForm b ch N y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : (0 : ℝ) ≤ 𝔪 := Nat.cast_nonneg _
  constructor
  · rw [abs_of_nonneg hn1]; nlinarith [sq_nonneg (Bz * BL)]
  · rw [abs_of_nonneg hn2]; nlinarith [sq_nonneg (2 * BN * BL + 2)]

end Densities

/-! ### Finiteness of `𝓔` and `∫|E_u|²` -/

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- A density which, on `Σ_reg`, agrees with a function continuous on `Σ_reg` and bounded on compact
parts of the charts is `σ_H`-integrable (the characteristic set is null). -/
lemma integrableOn_weight_of_form (hV : 0 < Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : IsUnitNormal S c N) {i : ι}
    (hi : i ∈ σ.s) {f g : E → ℝ}
    (hg : ContinuousOn g {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0})
    (hfg : ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 → f y = g y)
    (hbd : ∀ K, IsCompact K → K ⊆ (c i).U → ∃ C, ∀ y ∈ K, (N ((c i).φ y)).1 ≠ 0 → |g y| ≤ C) :
    IntegrableOn (fun y => σ.weight N i y * f y) (c i).U σ.basis.addHaar := by
  set μ := σ.basis.addHaar
  set U := (c i).U
  set Ur := {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0}
  have hUr : IsOpen Ur := isOpen_reg (hN.chart i)
  obtain ⟨K, hK, hKU, hK0⟩ := σ.compactSupport i hi
  have hFc : ContinuousOn (fun y => σ.weight N i y * f y) Ur := by
    refine ((σ.continuousOn_weight hN i).mono fun y hy => hy.1).mul ?_
    exact hg.congr fun y hy => hfg y hy.1 hy.2
  have hmeas : AEStronglyMeasurable (fun y => σ.weight N i y * f y) (μ.restrict Ur) :=
    hFc.aestronglyMeasurable hUr.measurableSet
  have hUeq : μ.restrict U = μ.restrict Ur := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun y hy => ?_) (addHaar_charSet_eq_zero hV hE (hN.chart i) μ)
      exact ⟨hy.1, by_contra fun h => hy.2 ⟨hy.1, h⟩⟩
    · convert measure_empty (μ := μ)
      ext y; simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
      intro hy; exact hy.1
  rw [← hUeq] at hmeas
  obtain ⟨Bw, hBw0, hBw⟩ := exists_nonneg_bound hK ((σ.continuousOn_weight hN i).mono hKU)
  obtain ⟨C, hC⟩ := hbd K hK hKU
  have hIK : IntegrableOn (fun y => σ.weight N i y * f y) K μ := by
    refine IntegrableOn.of_bound hK.measure_lt_top (hmeas.mono_set hKU) (Bw * max C 0) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    by_cases hreg : (N ((c i).φ y)).1 = 0
    · rw [weight_eq_zero hreg, zero_mul, norm_zero]
      exact mul_nonneg hBw0 (le_max_right _ _)
    · rw [norm_mul, hfg y (hKU hy) hreg, Real.norm_eq_abs]
      exact mul_le_mul (hBw y hy) ((hC y hy hreg).trans (le_max_left _ _)) (abs_nonneg _) hBw0
  refine integrableOn_of_zero_off (c i).isOpen hIK fun y hyU hyK => ?_
  simp [weight, hK0 y hyU hyK]

/-- **Finiteness (CKL-RIG Theorem 4.1)**: `∫_Σ |E_u|² dσ_H < ∞`. -/
theorem integrable_Eu (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) : σ.Integrable N fun i y => EuSqC (c i) N y := fun i hi => by
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  exact σ.integrableOn_weight_of_form hV hE hN hi (continuousOn_EuForm b (hN.chart i))
    (fun y hy hreg => EuSqC_eq_form b hE (hN.chart i) hy hreg)
    fun K hK hKU => by
      obtain ⟨C, hC⟩ := exists_form_bound b (hN.chart i) hK hKU
      exact ⟨C, fun y hy hreg => (hC y hy hreg).1⟩

/-- **Finiteness (CKL-RIG Theorem 4.1)**: `𝓔 = ∫_Σ 𝔢 dσ_H < ∞`. -/
theorem integrable_energy (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) : σ.Integrable N fun i y => centreEnergyC (c i) N y :=
  fun i hi => by
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  exact σ.integrableOn_weight_of_form hV hE hN hi
    ((continuousOn_zForm b (hN.chart i)).add (continuousOn_EuForm b (hN.chart i)))
    (fun y hy hreg => centreEnergyC_eq_form b hE (hN.chart i) hy hreg)
    fun K hK hKU => by
      obtain ⟨C, hC⟩ := exists_form_bound b (hN.chart i) hK hKU
      exact ⟨C + C, fun y hy hreg => (abs_add_le _ _).trans
        (add_le_add (hC y hy hreg).2 (hC y hy hreg).1)⟩

end HPerimeterData

end PansuC2
