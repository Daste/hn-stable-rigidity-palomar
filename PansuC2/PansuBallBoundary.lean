/-
Sanity check of the statement surface: **the unit Pansu ball has `C²` boundary** in the sense of
`StableRigidity.HasC2Boundary` (`hasC2Boundary_pansuBall`). So the Pansu ball satisfies all
hypotheses of `StableRigidity.stable_rigidity` except stability (whose proof is direction
(i) ⇒ (ii) of CKL-RIG Theorem 1.1, target T2), and the conclusion of the theorem is attained.

Local defining functions (`h_P = gprof`, `t_P(u) = u/2 + sin(2u)/4`):
* on the caps `|z| < 1`, `±t > 0`: `f = ±t − h_P(|z|)`; `z ↦ h_P(|z|)` is `C²` on the open unit ball
  (`contDiffOn_gcap`; it is not `C³` at `z = 0`, where `h_P(r) = π/4 − r³/3 + …`);
* near the equator `|z| = 1`, `t = 0`: `f = |z| − cos(t_P⁻¹(t))`, with `t_P⁻¹` the local inverse of
  `t_P` at `0` (`t_P'(0) = 1`), since `Ω = {|z| < cos u}` in the meridian coordinates `t = t_P(u)`.
-/
module

public import PansuC2.SurfaceBridge
public import PansuC2.Model
public import PansuC2.ModelAtlas
public import PansuC2.Surface

@[expose] public section

open Complex Filter Topology Set
open scoped ContDiff

noncomputable section

namespace PansuC2

variable {n : ℕ}

/-- `|t_P(u)| = t_P(|u|)` for `|u| ≤ π/2`. -/
lemma abs_tP_eq_tP_abs {u : ℝ} (hu : |u| ≤ Real.pi / 2) : |tP u| = tP |u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (tP_nonneg h (by rwa [abs_of_nonneg h] at hu))]
  · have hu' : -u ≤ Real.pi / 2 := by rwa [abs_of_nonpos h] at hu
    have h1 : 0 ≤ tP (-u) := tP_nonneg (by linarith) hu'
    rw [tP_neg] at h1
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith), tP_neg]

/-- In meridian coordinates `t = t_P(u)`, `|u| < π/2`: the point `(z, t)` with `|z| = ρ ≥ 0` lies in
the unit Pansu ball iff `ρ < cos u`. -/
lemma mem_ball_iff_lt_cos {ρ u : ℝ} (hρ : 0 ≤ ρ) (hu : |u| < Real.pi / 2) :
    (ρ < 1 ∧ |tP u| < gprof ρ) ↔ ρ < Real.cos u := by
  rw [abs_tP_eq_tP_abs hu.le]
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hmem : |u| ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hu.le⟩
  have hcos : Real.cos |u| = Real.cos u := Real.cos_abs u
  constructor
  · rintro ⟨h1, h2⟩
    have hac : Real.arccos ρ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.arccos_nonneg ρ, Real.pi_pos], Real.arccos_le_pi_div_two.mpr hρ⟩
    rw [← tP_arccos (by linarith) h1.le] at h2
    have hlt : |u| < Real.arccos ρ := (tP_strictMonoOn.lt_iff_lt hmem hac).mp h2
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hu0 (Real.arccos_le_pi ρ) hlt
    rwa [Real.cos_arccos (by linarith) h1.le, hcos] at this
  · intro h
    have hc1 : Real.cos u ≤ 1 := Real.cos_le_one u
    have h1 : ρ < 1 := lt_of_lt_of_le h hc1
    refine ⟨h1, ?_⟩
    have hac : Real.arccos ρ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.arccos_nonneg ρ, Real.pi_pos], Real.arccos_le_pi_div_two.mpr hρ⟩
    have hlt : Real.arccos (Real.cos u) < Real.arccos ρ :=
      Real.arccos_lt_arccos (by linarith) h hc1
    rw [← hcos, Real.arccos_cos hu0 (by linarith [Real.pi_pos])] at hlt
    rw [← tP_arccos (by linarith) h1.le]
    exact tP_strictMonoOn hmem hac hlt

lemma tP_zero : tP 0 = 0 := by simp [tP]

/-- `t_P` has a local inverse `G` near `0`: on `(-ε, ε)` it is `C²`, `t_P ∘ G = id` and
`|G| < π/2`. -/
lemma exists_tP_localInverse :
    ∃ G : ℝ → ℝ, ∃ ε > 0, ∀ t, |t| < ε →
      ContDiffAt ℝ 2 G t ∧ tP (G t) = t ∧ |G t| < Real.pi / 2 := by
  have hf : ContDiffAt ℝ 2 tP 0 := (contDiff_tP.of_le (by simp)).contDiffAt
  have hf' : HasFDerivAt tP ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) 0 := by
    have h := (hasDerivAt_tP 0).hasFDerivAt
    convert h using 1
    ext; simp
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by simp
  set G := hf.localInverse hf' hn
  have hG0 : G 0 = 0 := by
    have := hf.localInverse_apply_image hf' hn
    rwa [tP_zero] at this
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 G t := by
    have := (hf.to_localInverse hf' hn).eventually (by simp)
    rwa [tP_zero] at this
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), tP (G t) = t := by
    have := (hf.hasStrictFDerivAt' hf' hn).eventually_right_inverse
    rwa [tP_zero] at this
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), |G t| < Real.pi / 2 := by
    have hc : ContinuousAt G 0 := by
      have := (hf.hasStrictFDerivAt' hf' hn).localInverse_continuousAt
      rwa [tP_zero] at this
    have : ∀ᶠ t in 𝓝 (0 : ℝ), G t ∈ Metric.ball (0 : ℝ) (Real.pi / 2) :=
      hc (by rw [hG0]; exact Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [this] with t ht
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
  refine ⟨G, ε, hε, fun t ht => ?_⟩
  have := hall (show dist t 0 < ε by rwa [Real.dist_eq, sub_zero])
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- A function with `HasFDerivAt f f' q` whose restriction to a line through `q` has nonzero
derivative has `f' ≠ 0`. -/
lemma fderiv_ne_zero_of_line {f : StableRigidity.Heis n → ℝ} {q v : StableRigidity.Heis n}
    {f' : StableRigidity.Heis n →L[ℝ] ℝ} (hf : HasFDerivAt f f' q) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ => f (q + s • v)) d 0) (hd0 : d ≠ 0) : f' ≠ 0 := by
  intro h0
  have hl : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hf0 : HasFDerivAt f f' (q + (0 : ℝ) • v) := by rwa [zero_smul, add_zero]
  have := hf0.comp_hasDerivAt (0 : ℝ) hl
  rw [h0] at this
  have h2 := hd.unique this
  simp at h2
  exact hd0 h2

/-- **The unit Pansu ball has `C²` boundary** (sanity check of `HasC2Boundary` on the model of the
conclusion of `stable_rigidity`). -/
theorem hasC2Boundary_pansuBall (n : ℕ) : StableRigidity.HasC2Boundary (StableRigidity.pansuBall n) := by
  intro p hp
  have hp' : p ∈ (surfP : Set (StableRigidity.Heis n)) := by
    rw [← pansuSphere_eq_surfP]; exact hp
  obtain ⟨hp1, hp2⟩ := hp'
  rcases hp1.lt_or_eq with hlt | heq
  · -- a cap point: `t ≠ 0`
    have hg : 0 < gprof ‖p.1‖ := gprof_pos (norm_nonneg _) hlt
    obtain ⟨σ, hσ, hσp⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * p.2 := by
      rcases lt_or_gt_of_ne (show p.2 ≠ 0 by rintro h; rw [h, abs_zero] at hp2; linarith)
        with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    have hσabs : ∀ t : ℝ, 0 < σ * t → |t| = σ * t := by
      intro t ht
      rcases hσ with rfl | rfl
      · rw [one_mul] at ht ⊢; exact abs_of_pos ht
      · rw [abs_of_neg (by linarith)]; ring
    set W : Set (StableRigidity.Heis n) := {q | ‖q.1‖ < 1 ∧ 0 < σ * q.2}
    have hW : IsOpen W :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
    set f : StableRigidity.Heis n → ℝ := fun q => σ * q.2 - gprof ‖q.1‖
    have hball : ∀ q ∈ W, q.1 ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      fun q hq => mem_ball_zero_iff.mpr hq.1
    have hfd : ∀ q ∈ W, HasFDerivAt f
        (σ • ContinuousLinearMap.snd ℝ _ ℝ - (gcapDeriv q.1).comp (ContinuousLinearMap.fst ℝ _ ℝ))
        q := by
      intro q hq
      exact ((hasFDerivAt_snd).const_smul σ).sub
        ((hasFDerivAt_gcap (V := EuclideanSpace ℂ (Fin n)) hq.1).comp q hasFDerivAt_fst)
    refine ⟨W, hW, ⟨hlt, hσp⟩, f, ?_, fun q hq => ?_, ?_⟩
    · exact (contDiffOn_const.mul contDiff_snd.contDiffOn).sub
        (contDiffOn_gcap.comp contDiff_fst.contDiffOn hball)
    · rw [(hfd q hq).fderiv]
      refine fderiv_ne_zero_of_line (hfd q hq) (v := (0, 1)) (d := σ) ?_
        (by rcases hσ with rfl | rfl <;> norm_num)
      have : (fun s : ℝ => f (q + s • ((0 : EuclideanSpace ℂ (Fin n)), (1 : ℝ)))) =
          fun s => σ * s + (σ * q.2 - gprof ‖q.1‖) := by
        funext s; simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_zero, add_zero, smul_eq_mul, mul_one]; ring
      rw [this]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).add_const (σ * q.2 - gprof ‖q.1‖)
    · ext q
      simp only [StableRigidity.pansuBall, StableRigidity.pansuProfile, mem_inter_iff,
        mem_ofPred_eq, W, f]
      constructor
      · rintro ⟨⟨h1, h2⟩, hq⟩
        refine ⟨hq, ?_⟩
        have := hσabs q.2 hq.2
        change |q.2| < gprof ‖q.1‖ at h2
        linarith
      · rintro ⟨hq, h⟩
        refine ⟨⟨hq.1, ?_⟩, hq⟩
        change |q.2| < gprof ‖q.1‖
        rw [hσabs q.2 hq.2]; linarith
  · -- an equator point: `|z| = 1`, `t = 0`
    have ht : p.2 = 0 := by rw [heq, gprof_one] at hp2; exact abs_eq_zero.mp hp2
    obtain ⟨G, ε, hε, hG⟩ := exists_tP_localInverse
    set W : Set (StableRigidity.Heis n) := {q | 1 / 2 < ‖q.1‖ ∧ |q.2| < ε}
    have hW : IsOpen W :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    set f : StableRigidity.Heis n → ℝ := fun q => ‖q.1‖ - Real.cos (G q.2)
    have hne : ∀ q ∈ W, q.1 ≠ 0 := by
      intro q hq h
      have h1 := hq.1
      rw [h, norm_zero] at h1
      linarith
    have hcd : ∀ q ∈ W, ContDiffAt ℝ 2 f q := by
      intro q hq
      exact ((contDiffAt_norm ℂ (hne q hq)).comp q contDiffAt_fst).sub
        (Real.contDiff_cos.contDiffAt.comp q ((hG q.2 hq.2).1.comp q contDiffAt_snd))
    refine ⟨W, hW, ⟨by rw [heq]; norm_num, by rw [ht, abs_zero]; exact hε⟩, f,
      fun q hq => (hcd q hq).contDiffWithinAt, fun q hq => ?_, ?_⟩
    · have hd : HasFDerivAt f (fderiv ℝ f q) q :=
        ((hcd q hq).differentiableAt (by simp)).hasFDerivAt
      refine fderiv_ne_zero_of_line hd (v := (q.1, 0)) (d := ‖q.1‖) ?_
        (norm_ne_zero_iff.mpr (hne q hq))
      have hev : (fun s : ℝ => f (q + s • (q.1, (0 : ℝ)))) =ᶠ[𝓝 0]
          fun s => (1 + s) * ‖q.1‖ - Real.cos (G q.2) := by
        filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
        simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
          add_zero]
        rw [show q.1 + s • q.1 = (1 + s) • q.1 by rw [add_smul, one_smul], norm_smul,
          Real.norm_eq_abs, abs_of_pos (by simp only [mem_Ioi] at hs; linarith)]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖q.1‖).sub_const
        (Real.cos (G q.2))
    · ext q
      simp only [StableRigidity.pansuBall, StableRigidity.pansuProfile, mem_inter_iff,
        mem_ofPred_eq, W, f]
      constructor
      · rintro ⟨⟨h1, h2⟩, hq⟩
        refine ⟨hq, ?_⟩
        obtain ⟨-, hinv, hu⟩ := hG q.2 hq.2
        have := (mem_ball_iff_lt_cos (norm_nonneg q.1) hu).mp
          ⟨h1, by rw [hinv]; exact h2⟩
        linarith
      · rintro ⟨hq, h⟩
        refine ⟨?_, hq⟩
        obtain ⟨-, hinv, hu⟩ := hG q.2 hq.2
        have := (mem_ball_iff_lt_cos (norm_nonneg q.1) hu).mpr (by linarith)
        rw [hinv] at this
        exact this

end PansuC2
