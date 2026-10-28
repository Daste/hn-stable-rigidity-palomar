/-
T2, step R4b: **from a function on `𝒮` vanishing near the poles to a `C¹` function of `(u, ζ)`.**

For `f : V × ℝ → ℝ` with `f ∘ meridB` of class `C¹` on `0 < |w| < π` and `f = 0` on
`𝒮 ∩ {|z| < ε}`, the extension by zero `Φ` of `f ∘ meridB` is `C¹` on `V`, and
`φ̃(u, ζ) = Φ((u + π/2) ζ)` is jointly `C¹` on `ℝ × V` with `f(ι(u, ζ)) = φ̃(u, ζ)` (`|u| < π/2`,
`|ζ| = 1`), and `φ̃` vanishes near every `(u, ζ)` with `|ζ| = 1`, `−π/2 < u`, `|u| ≥ π/2 − δ₀`.
This is the chart pull-back of step R4b of the T2 plan.
-/
module

public import PansuC2.T2.BallPartition

@[expose] public section

open Complex Filter Topology Set Function

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

namespace MB

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

/-- The extension by zero of `f ∘ meridB`. -/
def extΦ (f : V × ℝ → ℝ) : V → ℝ := bigDom.indicator (fun w => f (meridB w))

/-- The pull-back `φ̃(u, ζ) = Φ((u + π/2) ζ)`. -/
def pullφ (f : V × ℝ → ℝ) (u : ℝ) (ζ : V) : ℝ := extΦ f ((u + Real.pi / 2) • ζ)

lemma norm_meridB_fst {w : V} (hw : w ∈ bigDom) :
    ‖(meridB w).1‖ = Real.cos (polarB w).1 :=
  norm_ι_z (abs_polarB_fst_lt hw).le (norm_polarB_snd (ne_zero_of_mem_bigDom hw))

variable {f : V × ℝ → ℝ} {ε : ℝ}

/-- `Φ` vanishes on `{a < ||w| − π/2|}`, `a = arccos ε`. -/
lemma extΦ_eq_zero (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf0 : ∀ p ∈ (surfP : Set (V × ℝ)), ‖p.1‖ < ε → f p = 0) {w : V}
    (hw : Real.arccos ε < |‖w‖ - Real.pi / 2|) : extΦ f w = 0 := by
  unfold extΦ
  by_cases hb : w ∈ bigDom
  · rw [indicator_of_mem hb]
    apply hf0 _ (meridB_mapsTo hb)
    rw [norm_meridB_fst hb, show (polarB w).1 = ‖w‖ - Real.pi / 2 from rfl]
    have hu : |‖w‖ - Real.pi / 2| < Real.pi / 2 := abs_polarB_fst_lt hb
    have ha0 : 0 ≤ Real.arccos ε := Real.arccos_nonneg _
    rw [← Real.cos_abs]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi ha0 (by linarith [hu]) hw
    rwa [Real.cos_arccos (by linarith) hε1] at this
  · exact indicator_of_notMem hb _

lemma isOpen_far : IsOpen {w : V | Real.arccos ε < |‖w‖ - Real.pi / 2|} :=
  isOpen_lt continuous_const ((continuous_norm.sub continuous_const).abs)

/-- `Φ ∈ C¹(V)`. -/
lemma contDiff_extΦ (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf0 : ∀ p ∈ (surfP : Set (V × ℝ)), ‖p.1‖ < ε → f p = 0)
    (hf : ContDiffOn ℝ 1 (fun w => f (meridB w)) bigDom) : ContDiff ℝ 1 (extΦ f) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  set a := Real.arccos ε
  have ha : a < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hε
  by_cases hw : a < |‖w‖ - Real.pi / 2|
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_far.mem_nhds hw] with x hx using extΦ_eq_zero hε hε1 hf0 hx
  · push Not at hw
    have hb : w ∈ bigDom := by
      rw [abs_le] at hw
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    refine (hf.contDiffAt (isOpen_bigDom.mem_nhds hb)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_bigDom.mem_nhds hb] with x hx
    exact indicator_of_mem hx _

lemma contDiff_pullφ (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf0 : ∀ p ∈ (surfP : Set (V × ℝ)), ‖p.1‖ < ε → f p = 0)
    (hf : ContDiffOn ℝ 1 (fun w => f (meridB w)) bigDom) : ContDiff ℝ 1 (uncurry (pullφ f)) :=
  (contDiff_extΦ hε hε1 hf0 hf).comp
    ((contDiff_fst.add contDiff_const).smul contDiff_snd)

lemma pullφ_polarB {w : V} (hw : w ∈ bigDom) :
    pullφ f (polarB w).1 (polarB w).2 = f (meridB w) := by
  unfold pullφ
  have e : ((polarB w).1 + Real.pi / 2) • (polarB w).2 = w :=
    polarB_leftInverse (ne_zero_of_mem_bigDom hw)
  rw [e, extΦ, indicator_of_mem hw]

/-- `φ̃` vanishes near `(u, ζ)` when `|ζ| = 1`, `−π/2 < u` and `|u| > arccos ε`. -/
lemma pullφ_eventually_zero (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf0 : ∀ p ∈ (surfP : Set (V × ℝ)), ‖p.1‖ < ε → f p = 0) {u : ℝ} {ζ : V}
    (hζ : ‖ζ‖ = 1) (hu : -(Real.pi / 2) < u) (hua : Real.arccos ε < |u|) :
    uncurry (pullφ f) =ᶠ[𝓝 (u, ζ)] fun _ => 0 := by
  have hc : Continuous fun q : ℝ × V => (q.1 + Real.pi / 2) • q.2 :=
    (continuous_fst.add continuous_const).smul continuous_snd
  have hmem : (u, ζ) ∈ (fun q : ℝ × V => (q.1 + Real.pi / 2) • q.2) ⁻¹'
      {w : V | Real.arccos ε < |‖w‖ - Real.pi / 2|} := by
    simp only [mem_preimage, mem_setOf_eq]
    rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg (by linarith), add_sub_cancel_right]
    exact hua
  filter_upwards [(isOpen_far.preimage hc).mem_nhds hmem] with q hq
  exact extΦ_eq_zero hε hε1 hf0 hq

end MB

end PansuC2
