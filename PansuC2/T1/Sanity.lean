/-
T1, sanity and non-vacuity checks.

* The Euclidean unit ball `B = {|z|² + t² < 1}` of `ℂⁿ × ℝ` is a bounded nonempty open set with `C²`
  boundary (`hasC2Boundary_euclBall`): all hypotheses of `StableRigidity.stable_rigidity` except
  stability are satisfiable (so, by the theorem, `B` is not volume-preserving stable; that the
  stability hypothesis itself is satisfiable — by the Pansu sphere — is direction (i) ⇒ (ii) of
  CKL-RIG Theorem 1.1, not formalized here).
* The hypotheses of the Gauss–Green theorem `gaussGreen_atlas` (defining function, graph atlas with
  partition of unity) are satisfiable, for `B` (`gaussGreen_euclBall`).
* `div (t ∂_t) = 1` and `|Ω| = V_c(Id)` (`volume_eq_Vc`) fix the orientation convention: the charts
  are oriented by the outward normal.
-/
module

public import PansuC2.T1.Atlas
public import PansuC2.T1.GaussGreenGlobal
public import PansuC2.T1.GaussGreenThm
public import PansuC2.T1.Main

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

variable {n : ℕ}

/-- The Euclidean unit ball of `ℂⁿ × ℝ`. -/
def euclBall (n : ℕ) : Set (StableRigidity.Heis n) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1}

lemma contDiff_euclQuad :
    ContDiff ℝ ∞ (fun q : StableRigidity.Heis n => ‖q.1‖ ^ 2 + q.2 ^ 2 - 1) :=
  ((ContDiff.norm_sq ℂ contDiff_fst).add (contDiff_snd.pow 2)).sub contDiff_const

lemma isOpen_euclBall : IsOpen (euclBall n) :=
  isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add (continuous_snd.pow 2))
    continuous_const

lemma zero_mem_euclBall : (0 : StableRigidity.Heis n) ∈ euclBall n := by
  simp [euclBall]

lemma isBounded_euclBall : Bornology.IsBounded (euclBall n) := by
  refine (Metric.isBounded_closedBall (x := (0 : StableRigidity.Heis n)) (r := 1)).subset ?_
  intro p hp
  simp only [euclBall, mem_ofPred_eq] at hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  have h1 : ‖p.1‖ ≤ 1 := by nlinarith [sq_nonneg p.2, norm_nonneg p.1]
  have h2 : ‖p.2‖ ≤ 1 := by
    rw [Real.norm_eq_abs]; nlinarith [sq_nonneg ‖p.1‖, abs_nonneg p.2, sq_abs p.2]
  exact max_le h1 h2

/-- **The Euclidean unit ball has `C²` boundary** in the sense of `HasC2Boundary`. -/
theorem hasC2Boundary_euclBall : StableRigidity.HasC2Boundary (euclBall n) := by
  intro p hp
  set F : StableRigidity.Heis n → ℝ := fun q => ‖q.1‖ ^ 2 + q.2 ^ 2 - 1
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [isOpen_euclBall.frontier_eq] at hp
    exact hp.2 zero_mem_euclBall
  refine ⟨{q | q ≠ 0}, isOpen_ne, hp0, F,
    (contDiff_euclQuad.of_le (by simp) : ContDiff ℝ 2 F).contDiffOn, fun q hq => ?_, ?_⟩
  · intro h0
    have hF : Differentiable ℝ F := contDiff_euclQuad.differentiable (by simp)
    have hline : HasDerivAt (fun s : ℝ => F (s • q)) (fderiv ℝ F q q) 1 := by
      have hl : HasDerivAt (fun s : ℝ => s • q) q 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const q
      have hF' : HasFDerivAt F (fderiv ℝ F q) ((1 : ℝ) • q) := by
        rw [one_smul]; exact (hF q).hasFDerivAt
      exact hF'.comp_hasDerivAt (1 : ℝ) hl
    have hexp : (fun s : ℝ => F (s • q)) = fun s => s ^ 2 * (‖q.1‖ ^ 2 + q.2 ^ 2) - 1 := by
      funext s
      simp only [F, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul,
        mul_pow, sq_abs]
      ring
    have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 * (‖q.1‖ ^ 2 + q.2 ^ 2) - 1)
        (2 * (‖q.1‖ ^ 2 + q.2 ^ 2)) 1 := by
      have := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖q.1‖ ^ 2 + q.2 ^ 2)).sub_const 1
      simpa using this
    rw [hexp] at hline
    have heq := hline.unique hd2
    rw [h0] at heq
    simp only [zero_apply] at heq
    have hpos : 0 < ‖q.1‖ ^ 2 + q.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : ‖q.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖q.1‖, sq_nonneg q.2]
      have h2 : q.2 ^ 2 = 0 := by nlinarith [sq_nonneg ‖q.1‖, sq_nonneg q.2]
      exact hq (Prod.ext (by simpa using h1) (by simpa using h2))
    linarith
  · ext q
    simp only [euclBall, mem_inter_iff, mem_ofPred_eq, F, sub_neg]
    tauto

/-- **Non-vacuity of the main theorem's hypotheses other than stability.** -/
example (hn : 2 ≤ n) : 2 ≤ n ∧ IsOpen (euclBall n) ∧ Bornology.IsBounded (euclBall n) ∧
    (euclBall n).Nonempty ∧ StableRigidity.HasC2Boundary (euclBall n) :=
  ⟨hn, isOpen_euclBall, isBounded_euclBall, ⟨0, zero_mem_euclBall⟩, hasC2Boundary_euclBall⟩

/-- **Non-vacuity of the Gauss–Green theorem**: for the Euclidean ball there are a defining function
and a graph atlas with a partition of unity, so `gaussGreen_atlas` applies to every compactly
supported `C¹` field. -/
theorem gaussGreen_euclBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    {X : StableRigidity.Heis n → StableRigidity.Heis n} (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) :
    ∃ (ρ : StableRigidity.Heis n → ℝ) (O : Set (StableRigidity.Heis n))
      (hD : IsDefFun (euclBall n) ρ O)
      (σ : HPerimeterData (frontier (euclBall n)) (graphAtlas b hD isOpen_euclBall)),
      ∫ x in euclBall n, StableRigidity.divergence X x = ggChart b (unitN ρ) σ X := by
  obtain ⟨ρ, O, hD⟩ := exists_isDefFun isOpen_euclBall hasC2Boundary_euclBall
  obtain ⟨σ⟩ := exists_graphAtlas b isOpen_euclBall isBounded_euclBall hD
  exact ⟨ρ, O, hD, σ, gaussGreen_atlas isOpen_euclBall isBounded_euclBall hD σ hX hXc⟩

end PansuC2
