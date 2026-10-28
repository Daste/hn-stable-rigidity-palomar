/-
The field `V_F` of CKL-RIG Proposition 4.6 ("A vertical field with the same speed").

Given a `C¹` ambient extension `N̄` of the unit normal (`N̄ = N` on `Σ`):

  `V_F = κ 𝖦(N̄_T) T + (1 − κ) F(α̅) ν̃`, `κ = 1 − ψ(|N̄_H|/(1/3))`

(`κ = 1` on `{|N̄_H| ≤ 1/3}`, `κ = 0` on `{|N̄_H| ≥ 2/3}`; the source's `χ(|N_H|)` with thresholds
`1/2, 2/3`), with `𝖦` replaced by the `C¹` function `gVc` (equal to `𝖦` for `|s| ≥ 0.6`, which covers
`{κ ≠ 0}` on `Σ`), `α̅ = N̄_T/|N̄_H|` and `ν̃ = hor(N̄_H/|N̄_H|)`. `V_F` is a `C¹` field
(`contDiff_fieldV`) with normal component `g₁(N, V_F) = |N_H| + N_T arcsin N_T = g₁(N, X_F)` on all of `Σ`
(`g1pair_fieldV`).
-/
module

public import PansuC2.HessianXFLemmas

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

/-! ### Ambient cut-offs -/

/-- `ψ(|N̄_H|/τ)`: `0` on `{|N̄_H| ≤ τ}`, `1` on `{|N̄_H| ≥ 2τ}`. -/
def ambCut (Nb : V × ℝ → V × ℝ) (τ : ℝ) (p : V × ℝ) : ℝ := cutψ (‖(Nb p).1‖ / τ)

variable {Nb : V × ℝ → V × ℝ}

lemma ambCut_eq_zero {τ : ℝ} (hτ : 0 < τ) {p : V × ℝ} (h : ‖(Nb p).1‖ ≤ τ) : ambCut Nb τ p = 0 :=
  cutψ_eq_zero ((div_le_one hτ).mpr h)

lemma ambCut_eq_one {τ : ℝ} (hτ : 0 < τ) {p : V × ℝ} (h : 2 * τ ≤ ‖(Nb p).1‖) :
    ambCut Nb τ p = 1 :=
  cutψ_eq_one (by rw [le_div_iff₀ hτ]; linarith)

lemma ambCut_mem (τ : ℝ) (p : V × ℝ) : 0 ≤ ambCut Nb τ p ∧ ambCut Nb τ p ≤ 1 :=
  ⟨cutψ_nonneg _, cutψ_le_one _⟩

lemma contDiff_ambCut (hNb : ContDiff ℝ 1 Nb) {τ : ℝ} (hτ : 0 < τ) : ContDiff ℝ 1 (ambCut Nb τ) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases h0 : (Nb p).1 = 0
  · have hc : ContinuousAt (fun q => ‖(Nb q).1‖) p := hNb.continuous.continuousAt.fst.norm
    have hlt : ‖(Nb p).1‖ < τ := by rw [h0, norm_zero]; exact hτ
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (gt_mem_nhds hlt)] with q hq
    exact ambCut_eq_zero hτ hq.le
  · have hn : ContDiffAt ℝ 1 (fun q => ‖(Nb q).1‖) p :=
      (contDiffAt_norm ℝ h0).comp p hNb.contDiffAt.fst
    exact contDiff_cutψ.contDiffAt.comp p (hn.div_const τ)

/-- `ambCut = 0` near points with `|N̄_H| < τ`. -/
lemma ambCut_eventually_zero (hNb : Continuous Nb) {τ : ℝ} (hτ : 0 < τ) {p : V × ℝ}
    (h : ‖(Nb p).1‖ < τ) : ∀ᶠ q in 𝓝 p, ambCut Nb τ q = 0 := by
  filter_upwards [(hNb.continuousAt.fst.norm).eventually (gt_mem_nhds h)] with q hq
  exact ambCut_eq_zero hτ hq.le

/-- `ambCut = 1` near points with `|N̄_H| > 2τ`. -/
lemma ambCut_eventually_one (hNb : Continuous Nb) {τ : ℝ} (hτ : 0 < τ) {p : V × ℝ}
    (h : 2 * τ < ‖(Nb p).1‖) : ∀ᶠ q in 𝓝 p, ambCut Nb τ q = 1 := by
  filter_upwards [(hNb.continuousAt.fst.norm).eventually (lt_mem_nhds h)] with q hq
  exact ambCut_eq_one hτ hq.le

/-! ### The field `V_F` -/

/-- `κ = 1 − ψ(3|N̄_H|)`. -/
def kapF (Nb : V × ℝ → V × ℝ) (p : V × ℝ) : ℝ := 1 - ambCut Nb (1 / 3) p

/-- `a = 𝖦(N̄_T)` (with the `C¹` version `gVc` of `𝖦`). -/
def aF (Nb : V × ℝ → V × ℝ) (p : V × ℝ) : ℝ := gVc (Nb p).2

/-- The regular part `(1 − κ) F(α̅) ν̃`. -/
def fieldB (Nb : V × ℝ → V × ℝ) (p : V × ℝ) : V × ℝ :=
  ambCut Nb (1 / 3) p • (Fp ((Nb p).2 / ‖(Nb p).1‖) • hor p (‖(Nb p).1‖⁻¹ • (Nb p).1))

/-- **The field `V_F = κ 𝖦(N_T) T + (1 − κ) F ν_H`** of CKL-RIG Proposition 4.6. -/
def fieldV (Nb : V × ℝ → V × ℝ) : V × ℝ → V × ℝ :=
  vertF (fun p => kapF Nb p * aF Nb p) + fieldB Nb

lemma contDiff_aF (hNb : ContDiff ℝ 1 Nb) : ContDiff ℝ 1 (aF Nb) :=
  contDiff_gVc.comp hNb.snd

lemma contDiff_kapF (hNb : ContDiff ℝ 1 Nb) : ContDiff ℝ 1 (kapF Nb) :=
  contDiff_const.sub (contDiff_ambCut hNb (by norm_num))

lemma contDiff_hor_smul {f : V × ℝ → V} {p : V × ℝ} (hf : ContDiffAt ℝ 1 f p) :
    ContDiffAt ℝ 1 (fun q => hor q (f q)) p := by
  have : (fun q => hor q (f q)) = fun q => (f q, -inner ℝ (I • q.1) (f q)) := by
    funext q; simp [hor, rip_eq_real_inner]
  rw [this]
  exact hf.prodMk ((contDiffAt_fst.const_smul I).inner ℝ hf).neg

lemma contDiff_fieldB (hNb : ContDiff ℝ 1 Nb) : ContDiff ℝ 1 (fieldB Nb) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hlt : ‖(Nb p).1‖ < 1 / 3
  · refine contDiffAt_const (c := (0 : V × ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [ambCut_eventually_zero hNb.continuous (by norm_num) hlt] with q hq
    simp only [fieldB, hq, zero_smul]
  · have h0 : (Nb p).1 ≠ 0 := by
      intro h0; apply hlt; rw [h0, norm_zero]; norm_num
    have hNH : ContDiffAt ℝ 1 (fun q => (Nb q).1) p := hNb.contDiffAt.fst
    have hn : ContDiffAt ℝ 1 (fun q => ‖(Nb q).1‖) p := (contDiffAt_norm ℝ h0).comp p hNH
    have hn0 : ‖(Nb p).1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hα : ContDiffAt ℝ 1 (fun q => Fp ((Nb q).2 / ‖(Nb q).1‖)) p :=
      contDiff_Fp.contDiffAt.comp p (hNb.contDiffAt.snd.div hn hn0)
    have hν : ContDiffAt ℝ 1 (fun q => ‖(Nb q).1‖⁻¹ • (Nb q).1) p := (hn.inv hn0).smul hNH
    exact ((contDiff_ambCut hNb (by norm_num)).contDiffAt).smul (hα.smul (contDiff_hor_smul hν))

lemma contDiff_fieldV (hNb : ContDiff ℝ 1 Nb) : ContDiff ℝ 1 (fieldV Nb) :=
  (contDiff_vertF ((contDiff_kapF hNb).mul (contDiff_aF hNb))).add (contDiff_fieldB hNb)

variable {S : Set (V × ℝ)} {N : V × ℝ → V × ℝ}

lemma abs_snd_ge_of_norm_fst {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) (h : ‖M.1‖ < 2 / 3) :
    (0.6 : ℝ) ≤ |M.2| := by
  have h1 : (0.36 : ℝ) ≤ M.2 ^ 2 := by nlinarith [norm_nonneg M.1]
  rw [← sq_abs] at h1
  nlinarith [abs_nonneg M.2]

/-- `𝖦(N_T) N_T = Φ(N)` where `κ ≠ 0`. -/
lemma snd_mul_aF {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) (h : ‖M.1‖ < 2 / 3) :
    M.2 * gVc M.2 = PhiN M := by
  have h6 := abs_snd_ge_of_norm_fst hM h
  have h0 : M.2 ≠ 0 := by intro h0; rw [h0, abs_zero] at h6; norm_num at h6
  rw [gVc_eq h6, mul_gV h0, PhiN, show 1 - M.2 ^ 2 = ‖M.1‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _)]

/-- **The normal component of `V_F`** is that of `X_F`: `g₁(N, V_F) = |N_H| + N_T arcsin N_T` on `Σ`. -/
theorem g1pair_fieldV (hNbS : ∀ p ∈ S, Nb p = N p) (hu : ∀ p ∈ S, ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1)
    {p : V × ℝ} (hp : p ∈ S) : g1pair (ofProd p) (N p) (fieldV Nb p) = PhiN (N p) := by
  have hM := hu p hp
  have hNp := hNbS p hp
  set M := N p
  have hA : g1pair (ofProd p) M (vertF (fun q => kapF Nb q * aF Nb q) p) =
      kapF Nb p * (M.2 * gVc M.2) := by
    simp only [vertF, g1pair_eq, Θc, eT, aF, hNp, Prod.smul_fst, Prod.smul_snd, smul_zero,
      rip_zero_right, smul_eq_mul]
    simp [rip_zero_right]; ring
  have hB : g1pair (ofProd p) M (fieldB Nb p) =
      ambCut Nb (1 / 3) p * (Fp (M.2 / ‖M.1‖) * ‖M.1‖) := by
    simp only [fieldB, hNp]
    rw [← g1Lin_apply, map_smul, map_smul, g1Lin_apply, g1pair_hor, rip_rsmul_right, rip_self,
      smul_eq_mul, smul_eq_mul]
    by_cases h0 : ‖M.1‖ = 0
    · simp [h0]
    · field_simp
  rw [fieldV, Pi.add_apply, ← g1Lin_apply, map_add, g1Lin_apply, g1Lin_apply, hA, hB]
  have hκ : kapF Nb p ≠ 0 → M.2 * gVc M.2 = PhiN M := by
    intro hk
    refine snd_mul_aF hM ?_
    by_contra hge
    push Not at hge
    have : ambCut Nb (1 / 3) p = 1 := ambCut_eq_one (by norm_num) (by rw [hNp]; linarith)
    exact hk (by rw [kapF, this, sub_self])
  have hζ : ambCut Nb (1 / 3) p ≠ 0 → Fp (M.2 / ‖M.1‖) * ‖M.1‖ = PhiN M := by
    intro hz
    have hpos : (1 / 3 : ℝ) < ‖M.1‖ := by
      by_contra hle
      push Not at hle
      exact hz (ambCut_eq_zero (by norm_num) (by rw [hNp]; exact hle))
    have h0 : M.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hpos; norm_num at hpos
    rw [← tan_tiltOf_eq hM, ← PhiN_div hM h0]
    field_simp
  by_cases hk : kapF Nb p = 0
  · have h1 : ambCut Nb (1 / 3) p = 1 := by simp only [kapF] at hk; linarith
    rw [hk, zero_mul, zero_add, hζ (by rw [h1]; norm_num), h1, one_mul]
  · rw [hκ hk]
    by_cases hz : ambCut Nb (1 / 3) p = 0
    · simp only [kapF, hz, sub_zero, one_mul, zero_mul, add_zero]
    · rw [hζ hz]; simp only [kapF]; ring

end PansuC2
