/-
The vertical speed function of CKL-RIG Proposition 4.6 ("A vertical field with the same speed"):

  `𝖦(s) = √(1−s²)/s + arcsin s`, `𝖦'(s) = −√(1−s²)/s²` (`gV`, `hasDerivAt_gV`),

so that `𝖦(N_T) α = F` near `Σ_char` and `𝖦` is `C¹` up to `s = ±1` (with the clamped `Real.sqrt`,
`Real.arcsin`, `𝖦` is constant `±π/2` for `|s| ≥ 1`; at `s = ±1` the one-sided derivatives are `0`).
`gVc = κ·𝖦` with a smooth `κ(s)` vanishing for `|s| ≤ 0.55` and equal to `1` for `|s| ≥ 0.6` is a `C¹`
function on `ℝ` (`contDiff_gVc`) with `|gVc'(s)| ≤ C √(1−s²)` for `|s| ≤ 1` (`exists_deriv_gVc_bound`).
Checked numerically beforehand (`/tmp/b9/lf.py`).
-/
module

public import PansuC2.WeakLF

@[expose] public section

open Filter Topology Set

noncomputable section

namespace PansuC2

/-- `𝖦(s) = √(1−s²)/s + arcsin s` (CKL-RIG Proposition 4.6). -/
def gV (s : ℝ) : ℝ := Real.sqrt (1 - s ^ 2) / s + Real.arcsin s

/-- `𝖦'(s) = −√(1−s²)/s²`. -/
def dgV (s : ℝ) : ℝ := -(Real.sqrt (1 - s ^ 2) / s ^ 2)

lemma gV_neg (s : ℝ) : gV (-s) = -gV s := by
  simp only [gV, neg_sq, Real.arcsin_neg, div_neg]; ring

lemma continuousOn_gV : ContinuousOn gV {s | s ≠ 0} := by
  refine ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn.div
    continuousOn_id fun s hs => hs).add Real.continuous_arcsin.continuousOn

lemma continuousOn_dgV : ContinuousOn dgV {s | s ≠ 0} := by
  refine ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn.div
    (continuous_pow 2).continuousOn fun s hs => pow_ne_zero 2 hs).neg

lemma hasDerivAt_gV_of_lt {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : HasDerivAt gV (dgV s) s := by
  have hpos : 0 < 1 - s ^ 2 := by nlinarith
  have hr : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hq : HasDerivAt (fun t => 1 - t ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub 1
  have hsq := hq.sqrt hpos.ne'
  have hdiv := hsq.div (hasDerivAt_id s) h0.ne'
  have has := Real.hasDerivAt_arcsin (x := s) (by linarith) h1.ne
  refine (hdiv.add has).congr_deriv ?_
  have hsq2 : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hpos.le
  simp only [dgV, id]
  field_simp
  nlinarith [hsq2]

lemma gV_of_one_le {s : ℝ} (h : 1 ≤ s) : gV s = Real.pi / 2 := by
  have : 1 - s ^ 2 ≤ 0 := by nlinarith
  rw [gV, Real.sqrt_eq_zero'.mpr this, zero_div, zero_add, Real.arcsin_of_one_le h]

lemma dgV_of_one_le {s : ℝ} (h : 1 ≤ s) : dgV s = 0 := by
  have : 1 - s ^ 2 ≤ 0 := by nlinarith
  rw [dgV, Real.sqrt_eq_zero'.mpr this, zero_div, neg_zero]

lemma hasDerivAt_gV_one : HasDerivAt gV (dgV 1) 1 := by
  rw [dgV_of_one_le le_rfl]
  have hR : HasDerivWithinAt gV 0 (Ici 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (Real.pi / 2)).congr (fun x hx => gV_of_one_le hx)
      (gV_of_one_le le_rfl)
  have hL : HasDerivWithinAt gV 0 (Iic 1) 1 := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (1 / 2) 1) ?_ ?_
      (Ioo_mem_nhdsLT (by norm_num)) ?_
    · intro x hx
      exact (hasDerivAt_gV_of_lt (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
    · exact ((continuousOn_gV.continuousAt (isOpen_ne.mem_nhds one_ne_zero))).continuousWithinAt
    · have hc : Tendsto dgV (𝓝[<] 1) (𝓝 0) := by
        have := (continuousOn_dgV.continuousAt (isOpen_ne.mem_nhds one_ne_zero)).tendsto
        rw [dgV_of_one_le le_rfl] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine hc.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
      exact ((hasDerivAt_gV_of_lt (by linarith [hx.1]) hx.2).deriv).symm
  have := hL.union hR
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

lemma hasDerivAt_gV_pos {s : ℝ} (h0 : 0 < s) : HasDerivAt gV (dgV s) s := by
  rcases lt_trichotomy s 1 with h | h | h
  · exact hasDerivAt_gV_of_lt h0 h
  · rw [h]; exact hasDerivAt_gV_one
  · rw [dgV_of_one_le h.le]
    refine (hasDerivAt_const s (Real.pi / 2)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact gV_of_one_le hx.le

/-- **`𝖦' = −√(1−s²)/s²`** on `s ≠ 0`. -/
theorem hasDerivAt_gV {s : ℝ} (h0 : s ≠ 0) : HasDerivAt gV (dgV s) s := by
  rcases lt_or_gt_of_ne h0 with h | h
  · have hp := hasDerivAt_gV_pos (neg_pos.mpr h)
    have hc : HasDerivAt (fun t => -gV (-t)) (-(dgV (-s) * -1)) s :=
      (hp.comp s (hasDerivAt_neg s)).neg
    have he : (fun t => -gV (-t)) = gV := funext fun t => by rw [gV_neg, neg_neg]
    rw [he] at hc
    convert hc using 1
    simp [dgV]
  · exact hasDerivAt_gV_pos h

/-! ### The cut-off version -/

/-- `κ(s) = 0` for `|s| ≤ 0.55`, `κ(s) = 1` for `|s| ≥ 0.6` (smooth). -/
def kapV (s : ℝ) : ℝ := Real.smoothTransition ((s ^ 2 - 0.55 ^ 2) / (0.6 ^ 2 - 0.55 ^ 2))

lemma contDiff_kapV : ContDiff ℝ 1 kapV :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

lemma kapV_eq_zero {s : ℝ} (h : |s| ≤ 0.55) : kapV s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  have := sq_abs s ▸ pow_le_pow_left₀ (abs_nonneg s) h 2
  linarith

lemma kapV_eq_one {s : ℝ} (h : 0.6 ≤ |s|) : kapV s = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr ?_)
  have := sq_abs s ▸ pow_le_pow_left₀ (by norm_num) h 2
  linarith

/-- `gVc = κ 𝖦`, a `C¹` function on `ℝ` equal to `𝖦` for `|s| ≥ 0.6`. -/
def gVc (s : ℝ) : ℝ := kapV s * gV s

/-- The derivative of `gVc`. -/
def dgVc (s : ℝ) : ℝ := deriv kapV s * gV s + kapV s * dgV s

lemma gVc_eq {s : ℝ} (h : 0.6 ≤ |s|) : gVc s = gV s := by rw [gVc, kapV_eq_one h, one_mul]

lemma kapV_eventually_zero {s : ℝ} (h : |s| < 0.55) : ∀ᶠ t in 𝓝 s, kapV t = 0 := by
  filter_upwards [(continuous_abs.continuousAt (x := s)).eventually (gt_mem_nhds h)] with t ht
  exact kapV_eq_zero ht.le

lemma hasDerivAt_gVc (s : ℝ) : HasDerivAt gVc (dgVc s) s := by
  rcases lt_or_ge |s| 0.55 with h | h
  · have hev := kapV_eventually_zero h
    have hd : deriv kapV s = 0 := by
      rw [(show kapV =ᶠ[𝓝 s] fun _ => (0 : ℝ) from hev).deriv_eq]; simp
    have hk : kapV s = 0 := hev.self_of_nhds
    rw [dgVc, hd, hk, zero_mul, zero_mul, add_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    simp [gVc, ht]
  · have h0 : s ≠ 0 := by intro h0; rw [h0, abs_zero] at h; norm_num at h
    have hk : HasDerivAt kapV (deriv kapV s) s :=
      (contDiff_kapV.differentiable one_ne_zero s).hasDerivAt
    exact (hk.mul (hasDerivAt_gV h0)).congr_deriv rfl

lemma continuous_dgVc : Continuous dgVc := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  rcases lt_or_ge |s| 0.55 with h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    have hev := kapV_eventually_zero h
    have hev' : ∀ᶠ t in 𝓝 s, ∀ᶠ r in 𝓝 t, kapV r = 0 := hev.eventually_nhds
    filter_upwards [hev, hev'] with t ht ht'
    have hd : deriv kapV t = 0 := by
      rw [(show kapV =ᶠ[𝓝 t] fun _ => (0 : ℝ) from ht').deriv_eq]; simp
    simp [dgVc, ht, hd]
  · have h0 : s ≠ 0 := by intro h0; rw [h0, abs_zero] at h; norm_num at h
    have hD : Continuous (deriv kapV) := contDiff_kapV.continuous_deriv le_rfl
    have hn : {t : ℝ | t ≠ 0} ∈ 𝓝 s := isOpen_ne.mem_nhds h0
    exact (hD.continuousAt.mul (continuousOn_gV.continuousAt hn)).add
      (contDiff_kapV.continuous.continuousAt.mul (continuousOn_dgV.continuousAt hn))

theorem contDiff_gVc : ContDiff ℝ 1 gVc := by
  have hd : ∀ s, deriv gVc s = dgVc s := fun s => (hasDerivAt_gVc s).deriv
  refine contDiff_one_iff_deriv.mpr ⟨fun s => (hasDerivAt_gVc s).differentiableAt, ?_⟩
  rw [show deriv gVc = dgVc from funext hd]
  exact continuous_dgVc

lemma deriv_gVc (s : ℝ) : deriv gVc s = dgVc s := (hasDerivAt_gVc s).deriv

/-- **`|gVc'(s)| ≤ C √(1−s²)` for `|s| ≤ 1`** (the bound `|𝖦'(s)| ≤ C√(1−s²)` of the source). -/
theorem exists_deriv_gVc_bound :
    ∃ C, 0 ≤ C ∧ ∀ s, |s| ≤ 1 → |dgVc s| ≤ C * Real.sqrt (1 - s ^ 2) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-0.65 : ℝ)) (b := 0.65)).exists_bound_of_continuousOn
    continuous_dgVc.continuousOn
  refine ⟨max 3 (2 * max M 0), by positivity, fun s hs => ?_⟩
  rcases le_or_gt |s| 0.65 with h | h
  · have hb : |dgVc s| ≤ max M 0 := by
      rw [← Real.norm_eq_abs]; exact (hM s (abs_le.mp h)).trans (le_max_left _ _)
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 - s ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith [sq_abs s, abs_nonneg s])]
      have := sq_abs s ▸ pow_le_pow_left₀ (abs_nonneg s) h 2
      nlinarith
    calc |dgVc s| ≤ max M 0 := hb
      _ = (2 * max M 0) * (1 / 2) := by ring
      _ ≤ max 3 (2 * max M 0) * Real.sqrt (1 - s ^ 2) :=
          mul_le_mul (le_max_right _ _) hsq (by norm_num) (by positivity)
  · have hk : kapV s = 1 := kapV_eq_one (by linarith)
    have hev : ∀ᶠ t in 𝓝 s, kapV t = 1 := by
      filter_upwards [(continuous_abs.continuousAt (x := s)).eventually (lt_mem_nhds
        (show (0.6 : ℝ) < |s| by linarith))] with t ht
      exact kapV_eq_one ht.le
    have hd : deriv kapV s = 0 := by
      rw [(show kapV =ᶠ[𝓝 s] fun _ => (1 : ℝ) from hev).deriv_eq]; simp
    rw [dgVc, hd, hk, zero_mul, zero_add, one_mul, dgV, abs_neg, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (sq_nonneg s)]
    have hs2 : (0.65 : ℝ) ^ 2 ≤ s ^ 2 := sq_abs s ▸ pow_le_pow_left₀ (by norm_num) h.le 2
    have hs2' : 0 < s ^ 2 := lt_of_lt_of_le (by norm_num) hs2
    rw [div_le_iff₀ hs2']
    have h3 : Real.sqrt (1 - s ^ 2) ≤ 3 * Real.sqrt (1 - s ^ 2) * s ^ 2 := by
      have := Real.sqrt_nonneg (1 - s ^ 2)
      nlinarith
    calc Real.sqrt (1 - s ^ 2) ≤ 3 * Real.sqrt (1 - s ^ 2) * s ^ 2 := h3
      _ ≤ max 3 (2 * max M 0) * Real.sqrt (1 - s ^ 2) * s ^ 2 := by
          gcongr; exact le_max_left _ _

/-- `𝖦(N_T) α = F` (`s = N_T`, `|N_H| = √(1 − s²) ≠ 0`): `s 𝖦(s) = √(1−s²) + s arcsin s`. -/
lemma mul_gV {s : ℝ} (h0 : s ≠ 0) : s * gV s = Real.sqrt (1 - s ^ 2) + s * Real.arcsin s := by
  rw [gV]; field_simp

end PansuC2
