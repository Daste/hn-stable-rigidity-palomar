/-
T2, step R4b: **a partition of unity of `∂𝔅` concentrating the caps near the poles.**

For `0 < δ ≤ 1/4`, `ballPart n δ : HPerimeterData (frontier (pansuBall n)) (ballAtlas n)` has the
meridian weight `χ_m = η(|z|/δ)` (`= 1` on `|z| ≥ 2δ`, `= 0` on `|z| ≤ δ`) and the cap weights
`(1 − η(|z|/δ)) ξ(±t)`, and an orthonormal basis of `V`. So every integrand supported in
`{|z| ≥ 2δ}` is integrated in the meridian chart alone.
-/
module

public import PansuC2.T2.MeridIntegral

@[expose] public section

open Complex Filter Topology Set Function

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

namespace MB

attribute [local instance] InnerProductSpace.complexToReal

/-- The ramp `η(x) = clamp(x − 1, 0, 1)`. -/
def ramp (x : ℝ) : ℝ := max 0 (min 1 (x - 1))

lemma continuous_ramp : Continuous ramp := by unfold ramp; fun_prop

lemma ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _

lemma ramp_le_one (x : ℝ) : ramp x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_eq_zero {x : ℝ} (hx : x ≤ 1) : ramp x = 0 := by
  unfold ramp; rw [max_eq_left]; exact (min_le_right _ _).trans (by linarith)

lemma ramp_eq_one {x : ℝ} (hx : 2 ≤ x) : ramp x = 1 := by
  unfold ramp; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma lt_of_ramp_ne_zero {x : ℝ} (h : ramp x ≠ 0) : 1 < x := by
  by_contra hc; exact h (ramp_eq_zero (not_lt.mp hc))

lemma lt_of_ramp_ne_one {x : ℝ} (h : ramp x ≠ 1) : x < 2 := by
  by_contra hc; exact h (ramp_eq_one (not_lt.mp hc))

/-- `τ₁ = g(1/2) > 0`, a lower bound of `|t|` on `𝒮 ∩ {|z| ≤ 1/2}`. -/
def tau1 : ℝ := gprof (1 / 2)

lemma tau1_pos : 0 < tau1 := gprof_pos (by norm_num) (by norm_num)

/-- `ξ(t) = clamp((t + τ₁)/(2τ₁), 0, 1)`. -/
def xiT (t : ℝ) : ℝ := max 0 (min 1 ((t + tau1) / (2 * tau1)))

lemma continuous_xiT : Continuous xiT := by unfold xiT; fun_prop

lemma xiT_nonneg (t : ℝ) : 0 ≤ xiT t := le_max_left _ _

lemma xiT_le_one (t : ℝ) : xiT t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma lt_of_xiT_ne_zero {t : ℝ} (h : xiT t ≠ 0) : -tau1 < t := by
  by_contra hc
  apply h
  unfold xiT
  rw [max_eq_left]
  refine (min_le_right _ _).trans ?_
  have := tau1_pos
  rw [div_le_iff₀ (by positivity)]; linarith

lemma lt_of_xiT_ne_one {t : ℝ} (h : xiT t ≠ 1) : t < tau1 := by
  by_contra hc
  apply h
  unfold xiT
  have := tau1_pos
  rw [min_eq_left, max_eq_right zero_le_one]
  rw [le_div_iff₀ (by positivity)]; linarith

lemma tau1_le_abs_t {n : ℕ} {p : StableRigidity.Heis n} (hp : p ∈ (surfP : Set _))
    (hz : ‖p.1‖ ≤ 1 / 2) : tau1 ≤ |p.2| := by
  rw [hp.2]
  exact gprof_antitoneOn ⟨norm_nonneg _, by linarith⟩ ⟨by norm_num, by norm_num⟩ hz

variable (n : ℕ)

/-- The weights of the partition. -/
def ballChi (δ : ℝ) : Option Bool → StableRigidity.Heis n → ℝ
  | none => fun p => ramp (‖p.1‖ / δ)
  | some true => fun p => (1 - ramp (‖p.1‖ / δ)) * xiT p.2
  | some false => fun p => (1 - ramp (‖p.1‖ / δ)) * (1 - xiT p.2)

variable {n}

lemma ballChi_none_eq_one {δ : ℝ} (hδ : 0 < δ) {p : StableRigidity.Heis n}
    (hp : 2 * δ ≤ ‖p.1‖) : ballChi n δ none p = 1 :=
  ramp_eq_one (by rw [le_div_iff₀ hδ]; linarith)

lemma ballChi_cap_eq_zero {δ : ℝ} (hδ : 0 < δ) {p : StableRigidity.Heis n}
    (hp : 2 * δ ≤ ‖p.1‖) (b : Bool) : ballChi n δ (some b) p = 0 := by
  have := ballChi_none_eq_one hδ hp
  simp only [ballChi] at this
  cases b <;> simp [ballChi, this]

/-- The orthonormal basis of `V = ℂⁿ` (real inner product `Re⟨·,·⟩`) used by `ballPart`. -/
def ballONB (n : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ (EuclideanSpace ℂ (Fin n)) :=
  stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin n))

/-- The partition of unity `ballPart n δ` (`0 < δ ≤ 1/4`) with the standard orthonormal basis. -/
def ballPart {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    HPerimeterData (frontier (StableRigidity.pansuBall n)) (ballAtlas n) where
  s := Finset.univ
  χ := ballChi n δ
  continuous i := by
    have hr : Continuous fun p : StableRigidity.Heis n => ramp (‖p.1‖ / δ) :=
      continuous_ramp.comp (continuous_fst.norm.div_const δ)
    rcases i with _ | _ | _
    · exact hr
    · exact (continuous_const.sub hr).mul (continuous_const.sub (continuous_xiT.comp continuous_snd))
    · exact (continuous_const.sub hr).mul (continuous_xiT.comp continuous_snd)
  nonneg i p := by
    have h1 := ramp_nonneg (‖p.1‖ / δ)
    have h2 := ramp_le_one (‖p.1‖ / δ)
    have h3 := xiT_nonneg p.2
    have h4 := xiT_le_one p.2
    rcases i with _ | _ | _
    · exact h1
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) h3
  sum_eq_one p _ := by
    simp only [Fintype.sum_option, Fintype.sum_bool, ballChi]
    ring
  support i _ p hp hχ := by
    have hpS : p ∈ (surfP : Set (StableRigidity.Heis n)) := by rw [surfP_eq_frontier]; exact hp
    rcases i with _ | _ | _
    · have h1 := lt_of_ramp_ne_zero hχ
      have hz : p.1 ≠ 0 := by
        intro h; rw [h, norm_zero, zero_div] at h1; linarith
      obtain ⟨w, hw, he⟩ := exists_meridB hpS hz
      exact ⟨w, hw, by rw [← he]; exact meridChartP_φ w⟩
    · -- southern cap
      have hχ' : (1 - ramp (‖p.1‖ / δ)) * (1 - xiT p.2) ≠ 0 := hχ
      have h1 : ramp (‖p.1‖ / δ) ≠ 1 := fun h => hχ' (by rw [h]; ring)
      have h2 : xiT p.2 ≠ 1 := fun h => hχ' (by rw [h]; ring)
      have hz := lt_of_ramp_ne_one h1
      rw [div_lt_iff₀ hδ] at hz
      have ht := lt_of_xiT_ne_one h2
      have habs := tau1_le_abs_t hpS (by linarith)
      have hneg : p.2 < 0 := by
        rcases le_or_gt 0 p.2 with h | h
        · rw [abs_of_nonneg h] at habs; linarith
        · exact h
      refine ⟨p.1, mem_ball_zero_iff.mpr (by linarith), ?_⟩
      show (capChartP (-1) (Or.inr rfl)).φ p.1 = p
      rw [capChartP_φ, ← hpS.2, abs_of_neg hneg]
      ext <;> simp
    · -- northern cap
      have hχ' : (1 - ramp (‖p.1‖ / δ)) * xiT p.2 ≠ 0 := hχ
      have h1 : ramp (‖p.1‖ / δ) ≠ 1 := fun h => hχ' (by rw [h]; ring)
      have h2 : xiT p.2 ≠ 0 := fun h => hχ' (by rw [h]; ring)
      have hz := lt_of_ramp_ne_one h1
      rw [div_lt_iff₀ hδ] at hz
      have ht := lt_of_xiT_ne_zero h2
      have habs := tau1_le_abs_t hpS (by linarith)
      have hpos : 0 ≤ p.2 := by
        rcases le_or_gt 0 p.2 with h | h
        · exact h
        · rw [abs_of_neg h] at habs; linarith
      refine ⟨p.1, mem_ball_zero_iff.mpr (by linarith), ?_⟩
      show (capChartP 1 (Or.inl rfl)).φ p.1 = p
      rw [capChartP_φ, ← hpS.2, abs_of_nonneg hpos, one_mul]
  injOn i _ := ballAtlas_injOn n i
  compactSupport i _ := by
    rcases i with _ | _ | _
    · -- the meridian chart: `K = {π/2 − a ≤ |w| ≤ π/2 + a}`, `a = arccos δ`
      set a := Real.arccos δ
      have ha0 : 0 < a := Real.arccos_pos.mpr (by linarith)
      have ha1 : a < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hδ
      refine ⟨{w | Real.pi / 2 - a ≤ ‖w‖ ∧ ‖w‖ ≤ Real.pi / 2 + a}, ?_, ?_, ?_⟩
      · refine Metric.isCompact_of_isClosed_isBounded
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)) ?_
        refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℂ (Fin n)))
          (r := Real.pi / 2 + a)).subset fun w hw => ?_
        rw [mem_closedBall_zero_iff]; exact hw.2
      · intro w hw
        exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
      · intro w hw hwK
        have hw' : w ∈ bigDom := hw
        have h0 := ne_zero_of_mem_bigDom hw'
        have hu := abs_polarB_fst_lt hw'
        have hlt : a < |(polarB w).1| := by
          simp only [mem_setOf_eq, not_and_or, not_le] at hwK
          simp only [polarB]
          rcases hwK with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hcos : Real.cos (polarB w).1 < δ := by
          rw [← Real.cos_abs]
          have := Real.cos_lt_cos_of_nonneg_of_le_pi ha0.le (by linarith [hu]) hlt
          rwa [Real.cos_arccos (by linarith) (by linarith)] at this
        show ramp (‖((ballAtlas n none).φ w).1‖ / δ) = 0
        have hφ : (ballAtlas n none).φ w = meridB w := meridChartP_φ w
        rw [hφ]
        have hn : ‖(meridB w).1‖ = Real.cos (polarB w).1 :=
          norm_ι_z hu.le (norm_polarB_snd h0)
        rw [hn]
        exact ramp_eq_zero (by rw [div_le_one hδ]; linarith)
    · refine ⟨Metric.closedBall 0 (2 * δ), isCompact_closedBall _ _, fun z hz => ?_, ?_⟩
      · rw [mem_closedBall_zero_iff] at hz
        show z ∈ Metric.ball 0 1
        rw [mem_ball_zero_iff]; linarith
      · intro z _ hz
        rw [mem_closedBall_zero_iff, not_le] at hz
        have hφ : ((ballAtlas n (some false)).φ z).1 = z := by
          show ((capChartP (-1) (Or.inr rfl)).φ z).1 = z
          rw [capChartP_φ]
        exact ballChi_cap_eq_zero hδ (by rw [hφ]; exact hz.le) false
    · refine ⟨Metric.closedBall 0 (2 * δ), isCompact_closedBall _ _, fun z hz => ?_, ?_⟩
      · rw [mem_closedBall_zero_iff] at hz
        show z ∈ Metric.ball 0 1
        rw [mem_ball_zero_iff]; linarith
      · intro z _ hz
        rw [mem_closedBall_zero_iff, not_le] at hz
        have hφ : ((ballAtlas n (some true)).φ z).1 = z := by
          show ((capChartP 1 (Or.inl rfl)).φ z).1 = z
          rw [capChartP_φ]
        exact ballChi_cap_eq_zero hδ (by rw [hφ]; exact hz.le) true
  basis := (ballONB n).toBasis

end MB

end PansuC2
