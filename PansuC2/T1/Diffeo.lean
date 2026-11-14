/-
T1, step 1: **the families `Id + sU` and `δ_λ ∘ (Id + sU)` are diffeomorphisms with positive Jacobian
for small `|s|`** (`affHomeo`, `vpHomeo`, `isPosDiffeo_vpHomeo`), for a smooth compactly supported
field `U`; `det δ_λ = λ^{2n+2}` (`det_dilL`).
-/
module

public import PansuC2.ChartStability
public import PansuC2.T1.Transport

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped NNReal ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ}

/-! ### `Id + sU` -/

section Aff

variable {U : StableRigidity.Heis n → StableRigidity.Heis n}

/-- A Lipschitz constant of a compactly supported `C¹` field. -/
lemma exists_lipschitz_field (hU : ContDiff ℝ 1 U) (hUc : HasCompactSupport U) :
    ∃ L : ℝ≥0, LipschitzWith L U :=
  ContDiff.lipschitzWith_of_hasCompactSupport hUc hU (by norm_num)

lemma hasFDerivAt_affFam (hU : Differentiable ℝ U) (s : ℝ) (x : StableRigidity.Heis n) :
    HasFDerivAt (affFam U s) (ContinuousLinearMap.id ℝ _ + s • fderiv ℝ U x) x :=
  (hasFDerivAt_id x).add ((hU x).hasFDerivAt.const_smul s)

lemma injective_id_add {A : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n} {s : ℝ}
    {L : ℝ≥0} (hA : ‖A‖ ≤ L) (hs : |s| * L < 1) :
    Function.Injective (ContinuousLinearMap.id ℝ (StableRigidity.Heis n) + s • A) := by
  intro v w h
  simp only [add_apply, ContinuousLinearMap.id_apply,
    smul_apply] at h
  set d := v - w
  have hd : d = -(s • A d) := by
    simp only [d, map_sub, smul_sub]
    rw [eq_neg_iff_add_eq_zero]
    calc v - w + (s • A v - s • A w) = (v + s • A v) - (w + s • A w) := by abel
      _ = 0 := by rw [h, sub_self]
  have h1 : ‖d‖ ≤ |s| * L * ‖d‖ := by
    calc ‖d‖ = ‖-(s • A d)‖ := congrArg _ hd
      _ = ‖s • A d‖ := norm_neg _
      _ = |s| * ‖A d‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |s| * (L * ‖d‖) := mul_le_mul_of_nonneg_left
          ((A.le_opNorm d).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (abs_nonneg _)
      _ = |s| * L * ‖d‖ := by ring
  have : ‖d‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- The determinant of `id + sA` is positive when `|s| ‖A‖ < 1`. -/
lemma det_id_add_pos {A : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n} {s : ℝ}
    {L : ℝ≥0} (hA : ‖A‖ ≤ L) (hs : |s| * L < 1) :
    0 < LinearMap.det ((ContinuousLinearMap.id ℝ _ + s • A : StableRigidity.Heis n →L[ℝ] _) :
      StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) := by
  classical
  set B := Module.finBasis ℝ (StableRigidity.Heis n)
  set M := LinearMap.toMatrix B B (A : StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n)
  have hdet : ∀ t : ℝ, LinearMap.det ((ContinuousLinearMap.id ℝ _ + t • A :
      StableRigidity.Heis n →L[ℝ] _) : StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) =
      (1 + t • M).det := by
    intro t
    rw [← LinearMap.det_toMatrix B]
    congr 1
    simp [M, map_add, map_smul, LinearMap.toMatrix_id]
  have hcont : Continuous fun t : ℝ => (1 + t • M).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (1 + (t * s) • M).det ≠ 0 := by
    intro t ht h0
    rw [← hdet] at h0
    have hts : |t * s| * L < 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      calc t * |s| * L ≤ 1 * |s| * L := by
            have := ht.2; gcongr
        _ < 1 := by rw [one_mul]; exact hs
    have hinj := injective_id_add hA hts
    have hunit : IsUnit ((ContinuousLinearMap.id ℝ _ + (t * s) • A :
        StableRigidity.Heis n →L[ℝ] _) : StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) :=
      (Module.End.isUnit_iff _).mpr ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    exact (LinearMap.isUnit_det _ hunit).ne_zero h0
  rw [hdet]
  by_contra hle
  push Not at hle
  have hc : ContinuousOn (fun t : ℝ => (1 + (t * s) • M).det) (Icc 0 1) :=
    (hcont.comp (continuous_id.mul continuous_const)).continuousOn
  have hzero : (0 : ℝ) ∈ Icc ((fun t : ℝ => (1 + (t * s) • M).det) 1)
      ((fun t : ℝ => (1 + (t * s) • M).det) 0) := by
    simp only [zero_mul, zero_smul, add_zero, Matrix.det_one, one_mul]
    exact ⟨hle, zero_le_one⟩
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' zero_le_one hc hzero
  exact hne t ht h0

variable (hU : ContDiff ℝ ∞ U) (hUc : HasCompactSupport U)

include hU hUc

lemma approximatesLinearOn_affFam {L : ℝ≥0} (hL : LipschitzWith L U) (s : ℝ) :
    ApproximatesLinearOn (affFam U s)
      ((ContinuousLinearEquiv.refl ℝ (StableRigidity.Heis n) :
        StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n)) univ (‖s‖₊ * L) := by
  intro x _ y _
  simp only [affFam, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
  have : x + s • U x - (y + s • U y) - (x - y) = s • (U x - U y) := by
    rw [smul_sub]; abel
  rw [this, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
  have hd := hL.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hd
  exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)

/-- `Id + sU` as a homeomorphism (for `|s| L < 1`). -/
def affHomeo {L : ℝ≥0} (hL : LipschitzWith L U) {s : ℝ} (hs : |s| * L < 1) :
    StableRigidity.Heis n ≃ₜ StableRigidity.Heis n :=
  (approximatesLinearOn_affFam hU hUc hL s).toHomeomorph (affFam U s) (Or.inr (by
    have : ‖((ContinuousLinearEquiv.refl ℝ (StableRigidity.Heis n)).symm :
        StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n)‖₊ = 1 := by
      rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
        ContinuousLinearMap.nnnorm_id]
    rw [this, inv_one, ← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs,
      NNReal.coe_one]
    exact hs))

lemma coe_affHomeo {L : ℝ≥0} (hL : LipschitzWith L U) {s : ℝ} (hs : |s| * L < 1) :
    ⇑(affHomeo hU hUc hL hs) = affFam U s := rfl

lemma isPosDiffeo_affHomeo {L : ℝ≥0} (hL : LipschitzWith L U) {s : ℝ} (hs : |s| * L < 1) :
    IsPosDiffeo (affHomeo hU hUc hL hs) ∧ ContDiff ℝ ∞ (affHomeo hU hUc hL hs) ∧
      ContDiff ℝ ∞ (affHomeo hU hUc hL hs).symm := by
  have hUd : Differentiable ℝ U := hU.differentiable (by simp)
  have hfd : ∀ x, fderiv ℝ (affFam U s) x = ContinuousLinearMap.id ℝ _ + s • fderiv ℝ U x :=
    fun x => (hasFDerivAt_affFam hUd s x).fderiv
  have hA : ∀ x, ‖fderiv ℝ U x‖ ≤ L := fun x => norm_fderiv_le_of_lipschitz ℝ hL
  have hsmooth : ContDiff ℝ ∞ (affFam U s) := contDiff_id.add (hU.const_smul s)
  have hinj : ∀ x, Function.Injective (fderiv ℝ (affFam U s) x) := fun x => by
    rw [hfd]; exact injective_id_add (hA x) hs
  set f₀' : StableRigidity.Heis n → StableRigidity.Heis n ≃L[ℝ] StableRigidity.Heis n :=
    fun x => (LinearEquiv.ofInjectiveEndo _ (hinj x)).toContinuousLinearEquiv
  have hf₀' : ∀ x, HasFDerivAt (affHomeo hU hUc hL hs)
      ((f₀' x : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n)) x := by
    intro x
    have : ((f₀' x : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n)) =
        fderiv ℝ (affFam U s) x :=
      ContinuousLinearMap.ext fun v => by simp [f₀']
    rw [this, coe_affHomeo hU hUc hL hs]
    exact (hsmooth.differentiable (by simp) x).hasFDerivAt
  have hsymm : ContDiff ℝ ∞ (affHomeo hU hUc hL hs).symm :=
    (affHomeo hU hUc hL hs).contDiff_symm hf₀' hsmooth
  refine ⟨⟨hsmooth.of_le (by simp), hsymm.of_le (by simp), fun x => ?_⟩, hsmooth, hsymm⟩
  rw [coe_affHomeo hU hUc hL hs, hfd]
  exact det_id_add_pos (hA x) hs

end Aff

/-! ### Dilations -/

lemma dilL_eq_prodMap (r : ℝ) :
    ((dilL r : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n) :
      StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) =
      LinearMap.prodMap (r • LinearMap.id) ((r ^ 2) • LinearMap.id) := by
  ext p <;> simp [dilL_apply]

/-- `det δ_r = r^{2n+2}` in real dimension `2n + 1`. -/
lemma det_dilL (r : ℝ) :
    LinearMap.det ((dilL r : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n) :
      StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) =
      r ^ (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) + 2) := by
  rw [dilL_eq_prodMap, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
    LinearMap.det_id, LinearMap.det_id, Module.finrank_self]
  ring

/-- `δ_r` as a continuous linear equivalence (`r ≠ 0`). -/
def dilEquiv {r : ℝ} (hr : r ≠ 0) : StableRigidity.Heis n ≃L[ℝ] StableRigidity.Heis n :=
  ContinuousLinearEquiv.equivOfInverse (dilL r) (dilL r⁻¹)
    (fun p => by ext <;> simp [dilL_apply, smul_smul, hr, ← mul_assoc, ← mul_pow])
    (fun p => by ext <;> simp [dilL_apply, smul_smul, hr, ← mul_assoc, ← mul_pow])

@[simp] lemma dilEquiv_apply {r : ℝ} (hr : r ≠ 0) (p : StableRigidity.Heis n) :
    dilEquiv hr p = dilL r p := rfl

/-! ### `δ_r ∘ (Id + sU)` -/

section VP

variable {U : StableRigidity.Heis n → StableRigidity.Heis n} (hU : ContDiff ℝ ∞ U)
  (hUc : HasCompactSupport U)

include hU hUc

/-- `δ_r ∘ (Id + sU)` as a homeomorphism (`r > 0`, `|s| L < 1`). -/
def vpHomeo {L : ℝ≥0} (hL : LipschitzWith L U) {s : ℝ} (hs : |s| * L < 1) {r : ℝ} (hr : 0 < r) :
    StableRigidity.Heis n ≃ₜ StableRigidity.Heis n :=
  (affHomeo hU hUc hL hs).trans (dilEquiv hr.ne').toHomeomorph

lemma coe_vpHomeo {L : ℝ≥0} (hL : LipschitzWith L U) {s : ℝ} (hs : |s| * L < 1) {r : ℝ}
    (hr : 0 < r) : ⇑(vpHomeo hU hUc hL hs hr) = dilL r ∘ affFam U s := rfl

lemma isPosDiffeo_vpHomeo {L : ℝ≥0} (hL : LipschitzWith L U) {s : ℝ} (hs : |s| * L < 1) {r : ℝ}
    (hr : 0 < r) : IsPosDiffeo (vpHomeo hU hUc hL hs hr) := by
  obtain ⟨hA, hA1, hA2⟩ := isPosDiffeo_affHomeo hU hUc hL hs
  have hA1' : ContDiff ℝ ∞ (affFam U s) := hA1
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [coe_vpHomeo]
    exact (dilL r).contDiff.comp (hA1'.of_le (by simp) : ContDiff ℝ 2 (affFam U s))
  · have : ⇑(vpHomeo hU hUc hL hs hr).symm =
        (affHomeo hU hUc hL hs).symm ∘ (dilEquiv (n := n) hr.ne').symm := rfl
    rw [this]
    exact (hA2.of_le (by simp) : ContDiff ℝ 2 (affHomeo hU hUc hL hs).symm).comp
      (dilEquiv (n := n) hr.ne').symm.contDiff
  · rw [coe_vpHomeo]
    have hd : fderiv ℝ (dilL r ∘ affFam U s) x =
        (dilL r : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n).comp
          (fderiv ℝ (affFam U s) x) :=
      ((dilL r).hasFDerivAt.comp x ((hA1'.differentiable (by simp)) x).hasFDerivAt).fderiv
    rw [hd, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_dilL]
    have := hA.det_pos x
    rw [coe_affHomeo hU hUc hL hs] at this
    positivity

end VP

end PansuC2
