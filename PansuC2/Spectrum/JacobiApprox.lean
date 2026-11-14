/-
T6 step S4 of `PLAN.md`, part c: **approximation of the eigenbasis by test functions**
(hypothesis `happrox` of `iSup_finrank_eq_encard`).

For `δ_m = 1/(m+2)` and the cut-off `χ_δ(u) = h(cos u / δ)` (`h = 0` on `(−∞, 1]`, `= 1` on
`[2, ∞)`; `chiD`, `h1`), `φ_m = χ_{δ_m} f_{q,k} Y_q` is a test function (`phiM`). Then
* `tendsto_jT_phiM`: `j φ_m → b_{q,k}` in `X` (dominated convergence);
* `Lop_phiM`: on `I × S`, `L φ_m = µ φ_m + Y E_m`, `E = −χ''f − 2χ'f' + 2n tan u χ'f`
  (`Lop_sep`, `radial_L`);
* `tendsto_defect`: `⟪j φ_i, A φ_k⟫ − µ_k ⟪j φ_i, j φ_k⟫ = ∫ cos^{2n} φ_i Y_k E → 0`: with
  `|cos^n f| ≤ K cos u`, `|cos^{n+1} f'| ≤ K cos u` (`radFun_bounds`, using `ϱ_q ≥ n − 1 ≥ 1`,
  `ϱq_ge`) and `|χ'| ≤ C/cos u`, `|χ''| ≤ C/cos²u` on the support of `χ'` (`abs_d1_le`,
  `abs_d2_le`), the integrand is bounded uniformly in `m` and tends to `0` pointwise.
* `happrox_prodBasis`: the statement of `happrox`.
-/
module

public import PansuC2.Spectrum.Jacobi
public import PansuC2.Spectrum.JacobiEigen

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace ContDiff

noncomputable section

namespace PansuC2.Spectrum

/-! ### The profile `h` of the cut-offs -/

/-- `h(x) = 0` for `x ≤ 1`, `= 1` for `x ≥ 2`, smooth. -/
def hh (x : ℝ) : ℝ := Real.smoothTransition (x - 1)

lemma contDiff_hh : ContDiff ℝ ∞ hh :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)

lemma hh_zero {x : ℝ} (hx : x ≤ 1) : hh x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma hh_one {x : ℝ} (hx : 2 ≤ x) : hh x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma hh_nonneg (x : ℝ) : 0 ≤ hh x := Real.smoothTransition.nonneg _
lemma hh_le_one (x : ℝ) : hh x ≤ 1 := Real.smoothTransition.le_one _

lemma hh_eventually_const {x : ℝ} (hx : x < 1 ∨ 2 < x) : ∃ c, hh =ᶠ[𝓝 x] fun _ => c := by
  rcases hx with h | h
  · refine ⟨0, ?_⟩
    filter_upwards [Iio_mem_nhds h] with y hy using hh_zero (le_of_lt hy)
  · refine ⟨1, ?_⟩
    filter_upwards [Ioi_mem_nhds h] with y hy using hh_one (le_of_lt hy)

lemma deriv_hh_zero {x : ℝ} (hx : x < 1 ∨ 2 < x) : deriv hh x = 0 := by
  obtain ⟨c, hc⟩ := hh_eventually_const hx
  rw [hc.deriv_eq]; simp

lemma deriv2_hh_zero {x : ℝ} (hx : x < 1 ∨ 2 < x) : deriv (deriv hh) x = 0 := by
  obtain ⟨c, hc⟩ := hh_eventually_const hx
  rw [hc.deriv.deriv_eq]; simp

lemma exists_bound_of_zero_outside {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ x, x < 1 ∨ 2 < x → g x = 0) : ∃ C, 0 ≤ C ∧ ∀ x, |g x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (1 : ℝ) 2
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [h0 x (by simp only [mem_Icc, not_and_or, not_le] at hx; exact hx), abs_zero]
    exact le_max_right _ _

lemma exists_bound_deriv_hh : ∃ C, 0 ≤ C ∧ ∀ x, |deriv hh x| ≤ C :=
  exists_bound_of_zero_outside (contDiff_hh.continuous_deriv (by simp)) fun _ h => deriv_hh_zero h

lemma exists_bound_deriv2_hh : ∃ C, 0 ≤ C ∧ ∀ x, |deriv (deriv hh) x| ≤ C := by
  have h1 := (contDiff_infty_iff_deriv.1 contDiff_hh).2
  exact exists_bound_of_zero_outside (h1.continuous_deriv (by simp)) fun _ h => deriv2_hh_zero h

lemma differentiable_hh : Differentiable ℝ hh := contDiff_hh.differentiable (by simp)
lemma differentiable_deriv_hh : Differentiable ℝ (deriv hh) :=
  (contDiff_infty_iff_deriv.1 contDiff_hh).2.differentiable (by simp)

/-! ### The cut-offs `χ_δ(u) = h(cos u / δ)` -/

/-- A fixed bump `β = 1` on `[−π/2, π/2]`, `0` for `|u| ≥ 3π/4`. -/
def βump : ContDiffBump (0 : ℝ) := ⟨π / 2, 3 * π / 4, by positivity, by linarith [pi_pos]⟩

/-- `χ_δ(u) = h(cos u / δ) β(u)`. -/
def chiD (δ : ℝ) (u : ℝ) : ℝ := hh (cos u / δ) * βump u

lemma contDiff_chiD (δ : ℝ) : ContDiff ℝ ∞ (chiD δ) :=
  (contDiff_hh.comp (contDiff_cos.div_const δ)).mul βump.contDiff

lemma chiD_zero {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {u : ℝ} (hu : π / 2 - δ ≤ |u|) :
    chiD δ u = 0 := by
  unfold chiD
  rcases le_or_gt (3 * π / 4) |u| with h | h
  · have : βump u = 0 := by
      refine Function.notMem_support.1 ?_
      rw [βump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
      exact h
    rw [this, mul_zero]
  · have hc : cos u ≤ δ := by
      rw [← cos_abs]
      calc cos |u| ≤ cos (π / 2 - δ) :=
            cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) hu
        _ = sin δ := cos_pi_div_two_sub δ
        _ ≤ δ := sin_le hδ.le
    rw [hh_zero ((div_le_one hδ).2 hc), zero_mul]

lemma βump_eq_one {u : ℝ} (hu : |u| ≤ π / 2) : βump u = 1 :=
  βump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hu)

/-- `h(cos u / δ)` (equal to `χ_δ` on `I`). -/
def h1 (δ u : ℝ) : ℝ := hh (cos u / δ)

/-- `(h(cos u / δ))'`. -/
def d1 (δ u : ℝ) : ℝ := deriv hh (cos u / δ) * (-sin u / δ)

/-- `(h(cos u / δ))''`. -/
def d2 (δ u : ℝ) : ℝ :=
  deriv (deriv hh) (cos u / δ) * (-sin u / δ) * (-sin u / δ) + deriv hh (cos u / δ) * (-cos u / δ)

lemma hasDerivAt_h1 (δ u : ℝ) : HasDerivAt (h1 δ) (d1 δ u) u := by
  have h := ((differentiable_hh (cos u / δ)).hasDerivAt).comp u ((hasDerivAt_cos u).div_const δ)
  exact h.congr_deriv (by simp only [d1])

lemma hasDerivAt_d1 (δ u : ℝ) : HasDerivAt (d1 δ) (d2 δ u) u := by
  have h := (((differentiable_deriv_hh (cos u / δ)).hasDerivAt).comp u
      ((hasDerivAt_cos u).div_const δ)).mul ((hasDerivAt_sin u).neg.div_const δ)
  exact h.congr_deriv (by simp only [d2, Function.comp, Pi.neg_apply])

lemma chiD_eq_h1 {δ u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) : chiD δ =ᶠ[𝓝 u] h1 δ := by
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  rw [chiD, h1, βump_eq_one (abs_le.2 ⟨hv.1.le, hv.2.le⟩), mul_one]


lemma abs_d1_le {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hb : ∀ x, |deriv hh x| ≤ C₁) {δ u : ℝ} (hδ : 0 < δ)
    (hc : 0 < cos u) : |d1 δ u| ≤ 2 * C₁ / cos u := by
  rcases lt_or_ge 2 (cos u / δ) with h | h
  · rw [d1, deriv_hh_zero (Or.inr h), zero_mul, abs_zero]; positivity
  · have h' : 1 / δ ≤ 2 / cos u := by
      rw [div_le_iff₀ hδ] at h
      rw [div_le_div_iff₀ hδ hc]; linarith
    have hs := abs_sin_le_one u
    rw [d1, abs_mul, abs_div, abs_neg, abs_of_pos hδ]
    calc |deriv hh (cos u / δ)| * (|sin u| / δ) ≤ C₁ * (1 / δ) := by
          gcongr
          exact hb _
      _ ≤ C₁ * (2 / cos u) := by gcongr
      _ = 2 * C₁ / cos u := by ring

lemma abs_d2_le {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hb₁ : ∀ x, |deriv hh x| ≤ C₁)
    (hb₂ : ∀ x, |deriv (deriv hh) x| ≤ C₂) {δ u : ℝ} (hδ : 0 < δ) (hc : 0 < cos u) :
    |d2 δ u| ≤ (4 * C₂ + 2 * C₁) / cos u ^ 2 := by
  have hc1 : cos u ≤ 1 := cos_le_one u
  rcases lt_or_ge 2 (cos u / δ) with h | h
  · rw [d2, deriv_hh_zero (Or.inr h), deriv2_hh_zero (Or.inr h)]
    simp only [zero_mul, add_zero, abs_zero]; positivity
  · have h' : 1 / δ ≤ 2 / cos u := by
      rw [div_le_iff₀ hδ] at h
      rw [div_le_div_iff₀ hδ hc]; linarith
    have hs := abs_sin_le_one u
    have hsd : |-sin u / δ| ≤ 2 / cos u := by
      rw [abs_div, abs_neg, abs_of_pos hδ]
      calc |sin u| / δ ≤ 1 / δ := by gcongr
        _ ≤ 2 / cos u := h'
    have hcd : |-cos u / δ| ≤ 2 := by
      rw [abs_div, abs_neg, abs_of_pos hδ, abs_of_pos hc]
      exact (div_le_iff₀ hδ).2 (by rw [div_le_iff₀ hδ] at h; linarith)
    have hinv : 1 ≤ 1 / cos u ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [d2]
    calc |deriv (deriv hh) (cos u / δ) * (-sin u / δ) * (-sin u / δ) +
          deriv hh (cos u / δ) * (-cos u / δ)|
        ≤ |deriv (deriv hh) (cos u / δ)| * |-sin u / δ| * |-sin u / δ| +
          |deriv hh (cos u / δ)| * |-cos u / δ| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ C₂ * (2 / cos u) * (2 / cos u) + C₁ * 2 := by
          gcongr
          · exact hb₂ _
          · exact hb₁ _
      _ ≤ (4 * C₂ + 2 * C₁) / cos u ^ 2 := by
          have : C₁ * 2 ≤ 2 * C₁ / cos u ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            have : cos u ^ 2 ≤ 1 := by nlinarith
            nlinarith
          calc C₂ * (2 / cos u) * (2 / cos u) + C₁ * 2 ≤
              C₂ * (2 / cos u) * (2 / cos u) + 2 * C₁ / cos u ^ 2 := by linarith
            _ = (4 * C₂ + 2 * C₁) / cos u ^ 2 := by field_simp; ring

/-- `δ_m = 1/(m+2)`. -/
def δs (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)

lemma δs_pos (m : ℕ) : 0 < δs m := by unfold δs; positivity

lemma δs_le (m : ℕ) : δs m ≤ 1 / 2 := by
  unfold δs
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma eventually_two_lt {c : ℝ} (hc : 0 < c) : ∀ᶠ m : ℕ in atTop, 2 < c / δs m := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [δs, div_div_eq_mul_div, div_one]
  have : (N : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 2 < c * N := by rw [div_lt_iff₀ hc] at hN; linarith
  nlinarith

lemma eventually_h1_one {u : ℝ} (hc : 0 < cos u) : ∀ᶠ m : ℕ in atTop, h1 (δs m) u = 1 := by
  filter_upwards [eventually_two_lt hc] with m hm using hh_one hm.le

lemma eventually_d1_zero {u : ℝ} (hc : 0 < cos u) : ∀ᶠ m : ℕ in atTop, d1 (δs m) u = 0 := by
  filter_upwards [eventually_two_lt hc] with m hm
  rw [d1, deriv_hh_zero (Or.inr hm), zero_mul]

lemma eventually_d2_zero {u : ℝ} (hc : 0 < cos u) : ∀ᶠ m : ℕ in atTop, d2 (δs m) u = 0 := by
  filter_upwards [eventually_two_lt hc] with m hm
  rw [d2, deriv_hh_zero (Or.inr hm), deriv2_hh_zero (Or.inr hm)]
  ring


/-! ### Radial facts -/

variable {n : ℕ}

theorem ϱq_ge (hn : 2 ≤ n) (q : AngIndex n) : (n : ℝ) - 1 ≤ ϱq q := by
  have h := ϱq_rel (by omega) q
  have hΛ := bigΛ_nonneg (n := n) (by omega) q.2.1
  have hh := half_le_ϱq q
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_pos (sub_pos.2 hlt) (show (0 : ℝ) < n + ϱq q - 2 by linarith)]

theorem one_le_ϱq (hn : 2 ≤ n) (q : AngIndex n) : 1 ≤ ϱq q := by
  have := ϱq_ge hn q
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma radFun_derivs (ϱ : ℝ) (k : ℕ) {u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (radFun n ϱ k) (deriv (radFun n ϱ k) u) u ∧
      HasDerivAt (deriv (radFun n ϱ k)) (deriv (deriv (radFun n ϱ k)) u) u := by
  have h := contDiffOn_radFun n ϱ k
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo] at h
  have h2 := h.2
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo] at h2
  have hn := isOpen_Ioo.mem_nhds hu
  exact ⟨((h.1.differentiableAt hn).hasDerivAt), ((h2.1.differentiableAt hn).hasDerivAt)⟩

/-- The radial equation in the form `−f'' + 2n tan f' + (Λ − 2n + 2) sec² f = µ f`. -/
theorem radial_L (hn : 2 ≤ n) (qk : AngIndex n × ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    -deriv (deriv (radFun n (ϱq qk.1) qk.2)) u +
      2 * n * (sin u / cos u) * deriv (radFun n (ϱq qk.1) qk.2) u +
      (JacobiSpectrum.bigΛ n qk.1.1.1 qk.1.1.2.1 - (2 * n - 2)) * radFun n (ϱq qk.1) qk.2 u /
        cos u ^ 2 = prodEig qk * radFun n (ϱq qk.1) qk.2 u := by
  set f := radFun n (ϱq qk.1) qk.2
  set Λ := JacobiSpectrum.bigΛ n qk.1.1.1 qk.1.1.2.1
  have hc : cos u ≠ 0 := (cos_pos_of_mem_Ioo hu).ne'
  have hdf := (radFun_derivs (n := n) (ϱq qk.1) qk.2 hu).2
  have hprod : HasDerivAt (fun v => cos v ^ (2 * n) * deriv f v) _ u :=
    ((hasDerivAt_cos u).pow (2 * n)).mul hdf
  have hode : -deriv (fun v => cos v ^ (2 * n) * deriv f v) u +
      (Λ - 2 * n + 2) * cos u ^ (2 * n - 2) * f u = prodEig qk * cos u ^ (2 * n) * f u :=
    prodBasis_radial_ode hn qk hu
  rw [hprod.deriv] at hode
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) - 2 = 2 * m by omega] at hode
  push_cast at hode ⊢
  simp only [Pi.pow_apply] at hode
  have key : cos u ^ (2 * m) * (-(cos u ^ 2 * deriv (deriv f) u) +
      (2 * m + 2) * sin u * cos u * deriv f u + (Λ - 2 * (m + 1) + 2) * f u -
      prodEig qk * cos u ^ 2 * f u) = 0 := by
    linear_combination hode
  have hk := (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ hc)
  field_simp
  linear_combination hk

/-- Boundary behaviour: `|cos^n f| ≤ K cos` and `|cos^{n+1} f'| ≤ K cos` on `I` (`ϱ ≥ 1`). -/
theorem radFun_bounds {ϱ : ℝ} (hϱ : 1 ≤ ϱ) (k : ℕ) : ∃ K, 0 ≤ K ∧
    ∀ u ∈ Ioo (-(π / 2)) (π / 2), |cos u ^ n * radFun n ϱ k u| ≤ K * cos u ∧
      |cos u ^ (n + 1) * deriv (radFun n ϱ k) u| ≤ K * cos u := by
  set P := gegPoly ϱ k
  set c₀ := gegConst ϱ k
  obtain ⟨Pm, hPm⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (P.continuous.continuousOn)
  obtain ⟨Pd, hPd⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Polynomial.derivative P).continuous.continuousOn)
  set K := |c₀| * ((|ϱ - n| + 1) * |Pm| + |Pd|)
  refine ⟨K, by positivity, fun u hu => ?_⟩
  have hc := cos_pos_of_mem_Ioo hu
  have hc1 := cos_le_one u
  have hsI : sin u ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_sin u, sin_le_one u⟩
  have hP := hPm _ hsI
  have hP' := hPd _ hsI
  rw [Real.norm_eq_abs] at hP hP'
  have hϱc : cos u ^ ϱ ≤ cos u := by
    have := Real.rpow_le_rpow_of_exponent_ge hc hc1 hϱ
    rwa [Real.rpow_one] at this
  have hϱ0 : 0 ≤ cos u ^ ϱ := Real.rpow_nonneg hc.le _
  constructor
  · rw [cos_pow_mul_radFun n ϱ k hu, abs_mul, abs_mul, abs_of_nonneg hϱ0]
    calc |c₀| * cos u ^ ϱ * |Polynomial.eval (sin u) P| ≤ |c₀| * cos u * |Pm| :=
          mul_le_mul (mul_le_mul_of_nonneg_left hϱc (abs_nonneg _)) (hP.trans (le_abs_self _))
            (abs_nonneg _) (by positivity)
      _ ≤ K * cos u := by
          have h1 := abs_nonneg (ϱ - n)
          have h2 := abs_nonneg Pd
          have h3 := abs_nonneg Pm
          have : |Pm| ≤ (|ϱ - n| + 1) * |Pm| + |Pd| := by nlinarith
          calc |c₀| * cos u * |Pm| = |c₀| * |Pm| * cos u := by ring
            _ ≤ |c₀| * ((|ϱ - n| + 1) * |Pm| + |Pd|) * cos u := by gcongr
  · rw [show deriv (radFun n ϱ k) u = _ from (hasDerivAt_radAux n ϱ c₀ P hu).deriv]
    have e1 : cos u ^ (n + 1) * cos u ^ (ϱ - n - 1) = cos u ^ ϱ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hc]; congr 1; push_cast; ring
    have e2 : cos u ^ (n + 1) * cos u ^ (ϱ - n) = cos u ^ ϱ * cos u := by
      rw [← Real.rpow_natCast, ← Real.rpow_add_one hc.ne', ← Real.rpow_add hc]
      congr 1; push_cast; ring
    have e : cos u ^ (n + 1) * (c₀ * (-sin u * (ϱ - n) * cos u ^ (ϱ - n - 1) * P.eval (sin u) +
        cos u ^ (ϱ - n) * ((Polynomial.derivative P).eval (sin u) * cos u))) =
        c₀ * cos u ^ ϱ * (-sin u * (ϱ - n) * P.eval (sin u) +
          (Polynomial.derivative P).eval (sin u) * cos u ^ 2) := by
      have : cos u ^ (n + 1) * (c₀ * (-sin u * (ϱ - n) * cos u ^ (ϱ - n - 1) * P.eval (sin u) +
          cos u ^ (ϱ - n) * ((Polynomial.derivative P).eval (sin u) * cos u))) =
          c₀ * (-sin u * (ϱ - n) * P.eval (sin u) * (cos u ^ (n + 1) * cos u ^ (ϱ - n - 1)) +
            (Polynomial.derivative P).eval (sin u) * cos u * (cos u ^ (n + 1) * cos u ^ (ϱ - n))) := by
        ring
      rw [this, e1, e2]; ring
    rw [e]
    have hs := abs_sin_le_one u
    have hc2 : cos u ^ 2 ≤ 1 := by nlinarith
    have hA : |-sin u * (ϱ - n) * P.eval (sin u)| ≤ |ϱ - n| * |Pm| := by
      rw [abs_mul, abs_mul, abs_neg]
      have := abs_nonneg (ϱ - n)
      have := abs_nonneg (P.eval (sin u))
      have h' : |P.eval (sin u)| ≤ |Pm| := hP.trans (le_abs_self _)
      calc |sin u| * |ϱ - n| * |P.eval (sin u)| ≤ 1 * |ϱ - n| * |Pm| :=
            mul_le_mul (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) h' (abs_nonneg _)
              (by positivity)
        _ = |ϱ - n| * |Pm| := by ring
    have hB : |(Polynomial.derivative P).eval (sin u) * cos u ^ 2| ≤ |Pd| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ cos u ^ 2)]
      calc |(Polynomial.derivative P).eval (sin u)| * cos u ^ 2 ≤ |Pd| * 1 :=
            mul_le_mul (hP'.trans (le_abs_self _)) hc2 (by positivity) (abs_nonneg _)
        _ = |Pd| := mul_one _
    have hAB := (abs_add_le _ _).trans (add_le_add hA hB)
    rw [abs_mul, abs_mul, abs_of_nonneg hϱ0]
    calc |c₀| * cos u ^ ϱ * |-sin u * (ϱ - n) * P.eval (sin u) +
          (Polynomial.derivative P).eval (sin u) * cos u ^ 2|
        ≤ |c₀| * cos u * (|ϱ - n| * |Pm| + |Pd|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hϱc (abs_nonneg _)) hAB (abs_nonneg _)
            (by positivity)
      _ ≤ K * cos u := by
          simp only [K]
          have : 0 ≤ |c₀| * |Pm| * cos u := by positivity
          nlinarith


/-! ### The approximating test functions -/

open PansuC2.CR in
attribute [local instance] InnerProductSpace.complexToReal in
/-- `φ^δ_{q,k}(u, ζ) = χ_δ(u) f_{q,k}(u) Y_q(ζ)`. -/
def gD (δ : ℝ) (qk : AngIndex n × ℕ) (u : ℝ) : ℝ := chiD δ u * radFun n (ϱq qk.1) qk.2 u

lemma contDiff_gD {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (qk : AngIndex n × ℕ) :
    ContDiff ℝ ∞ (gD (n := n) δ qk) :=
  contDiff_cutoff_mul (contDiff_chiD δ) (by linarith : π / 2 - δ < π / 2)
    (fun _ hu => chiD_zero hδ hδ' hu) (contDiffOn_radFun _ _ _)

lemma isTest_gD {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (qk : AngIndex n × ℕ) :
    JacobiSpectrum.IsTest (fun p : ℝ × JacobiSpectrum.V n => gD δ qk p.1 * angY qk.1 p.2) :=
  ⟨((contDiff_gD hδ hδ' qk).comp contDiff_fst).mul ((contDiff_angY qk.1).comp contDiff_snd),
    π / 2 - δ, by linarith, fun u ζ h => by simp [gD, chiD_zero hδ hδ' h]⟩

/-- The approximating test functions `φ_m = χ_{δ_m} f Y`, `δ_m = 1/(m+2)`. -/
def phiM (m : ℕ) (qk : AngIndex n × ℕ) : Tst n :=
  ⟨fun p => gD (δs m) qk p.1 * angY qk.1 p.2,
    isTest_gD (δs_pos m) ((δs_le m).trans (by linarith [pi_gt_three])) qk⟩

lemma phiM_apply (m : ℕ) (qk : AngIndex n × ℕ) (p : ℝ × JacobiSpectrum.V n) :
    (phiM m qk : ℝ × JacobiSpectrum.V n → ℝ) p = gD (δs m) qk p.1 * angY qk.1 p.2 := rfl

/-- Derivatives of `χ_δ f` on `I`. -/
lemma gD_derivs (δ : ℝ) (qk : AngIndex n × ℕ) {u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    gD (n := n) δ qk u = h1 δ u * radFun n (ϱq qk.1) qk.2 u ∧
    deriv (gD (n := n) δ qk) u = d1 δ u * radFun n (ϱq qk.1) qk.2 u +
      h1 δ u * deriv (radFun n (ϱq qk.1) qk.2) u ∧
    deriv (deriv (gD (n := n) δ qk)) u = d2 δ u * radFun n (ϱq qk.1) qk.2 u +
      2 * (d1 δ u * deriv (radFun n (ϱq qk.1) qk.2) u) +
      h1 δ u * deriv (deriv (radFun n (ϱq qk.1) qk.2)) u := by
  have hev : gD (n := n) δ qk =ᶠ[𝓝 u] fun v => h1 δ v * radFun n (ϱq qk.1) qk.2 v := by
    filter_upwards [chiD_eq_h1 (δ := δ) hu] with v hv
    simp only [gD, hv]
  have hD : ∀ v ∈ Ioo (-(π / 2)) (π / 2),
      HasDerivAt (fun v => h1 δ v * radFun n (ϱq qk.1) qk.2 v) (d1 δ v * radFun n (ϱq qk.1) qk.2 v + h1 δ v * deriv (radFun n (ϱq qk.1) qk.2) v) v := fun v hv =>
    (hasDerivAt_h1 δ v).mul (radFun_derivs (n := n) _ _ hv).1
  have hdev : deriv (gD (n := n) δ qk) =ᶠ[𝓝 u]
      fun v => d1 δ v * radFun n (ϱq qk.1) qk.2 v + h1 δ v * deriv (radFun n (ϱq qk.1) qk.2) v := by
    filter_upwards [hev.deriv, isOpen_Ioo.mem_nhds hu] with v h1v hv
    rw [h1v, (hD v hv).deriv]
  refine ⟨hev.self_of_nhds, hdev.self_of_nhds, ?_⟩
  rw [hdev.deriv_eq]
  have h2 := ((hasDerivAt_d1 δ u).mul (radFun_derivs (n := n) (ϱq qk.1) qk.2 hu).1).add
    ((hasDerivAt_h1 δ u).mul (radFun_derivs (n := n) (ϱq qk.1) qk.2 hu).2)
  have h2' : HasDerivAt (fun v => d1 δ v * radFun n (ϱq qk.1) qk.2 v + h1 δ v * deriv (radFun n (ϱq qk.1) qk.2) v) _ u := h2
  rw [h2'.deriv]
  ring

open PansuC2.CR in
/-- `L φ_m = µ φ_m + Y E_m` on `I × S`, `E = −χ''f − 2χ'f' + 2n tan χ' f`. -/
lemma Lop_phiM (hn : 2 ≤ n) (m : ℕ) (qk : AngIndex n × ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(π / 2)) (π / 2)) {ζ : JacobiSpectrum.V n} (hζ : ‖ζ‖ = 1) :
    Lop n (fun p => gD (δs m) qk p.1 * angY qk.1 p.2) (u, ζ) =
      prodEig qk * (gD (δs m) qk u * angY qk.1 ζ) +
      angY qk.1 ζ * (-(d2 (δs m) u * radFun n (ϱq qk.1) qk.2 u) -
        2 * (d1 (δs m) u * deriv (radFun n (ϱq qk.1) qk.2) u) +
        2 * n * (sin u / cos u) * (d1 (δs m) u * radFun n (ϱq qk.1) qk.2 u)) := by
  have hg := contDiff_gD (n := n) (δs_pos m) ((δs_le m).trans (by linarith [pi_gt_three])) qk
  have hΛY := Aop_angY (by omega : 1 ≤ n) qk.1 ζ hζ
  rw [Lop_sep hg (contDiff_angY qk.1) hΛY]
  obtain ⟨e0, e1, e2⟩ := gD_derivs (n := n) (δs m) qk hu
  rw [e0, e1, e2]
  have hR := radial_L hn qk hu
  have hc : cos u ≠ 0 := (cos_pos_of_mem_Ioo hu).ne'
  rw [show prodEig qk * (h1 (δs m) u * radFun n (ϱq qk.1) qk.2 u * angY qk.1 ζ) =
    h1 (δs m) u * angY qk.1 ζ * (prodEig qk * radFun n (ϱq qk.1) qk.2 u) by ring, ← hR]
  field_simp
  ring


/-! ### Convergence -/

instance (n : ℕ) : IsFiniteMeasure (JacobiSpectrum.μ n) := by
  unfold JacobiSpectrum.μ JacobiSpectrum.I; infer_instance

lemma ae_μ_mem (n : ℕ) : ∀ᵐ p ∂JacobiSpectrum.μ n, p.1 ∈ Ioo (-(π / 2)) (π / 2) :=
  (Measure.quasiMeasurePreserving_fst (μ := volume.restrict JacobiSpectrum.I)
    (ν := JacobiSpectrum.sphereMeasure n)).ae (ae_restrict_mem measurableSet_Ioo)

lemma integral_Xmeas_eq_μ (F : ℝ × JacobiSpectrum.Sph n → ℝ) :
    ∫ p, F p ∂Xmeas n = ∫ p, cos p.1 ^ (2 * n) * F p ∂JacobiSpectrum.μ n := by
  rw [Xmeas_eq, show (fun p : ℝ × JacobiSpectrum.Sph n => ENNReal.ofReal (cos p.1 ^ (2 * n))) =
      fun p => (((cos p.1 ^ (2 * n)).toNNReal : NNReal) : ENNReal) from rfl,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (cos_pow_two_mul_nonneg n p.1), smul_eq_mul]

lemma measurable_radFun (ϱ : ℝ) (k : ℕ) : Measurable (radFun n ϱ k) := by
  unfold radFun
  exact (measurable_const.mul (measurable_cos.pow_const _)).mul
    ((gegPoly ϱ k).continuous.measurable.comp measurable_sin)

lemma continuous_h1 (δ : ℝ) : Continuous (h1 δ) := contDiff_hh.continuous.comp
  (continuous_cos.div_const δ)

lemma continuous_d1 (δ : ℝ) : Continuous (d1 δ) :=
  ((contDiff_hh.continuous_deriv (by simp)).comp (continuous_cos.div_const δ)).mul
    (continuous_sin.neg.div_const δ)

lemma continuous_d2 (δ : ℝ) : Continuous (d2 δ) := by
  have h2 := ((contDiff_infty_iff_deriv.1 contDiff_hh).2.continuous_deriv (by simp))
  exact (((h2.comp (continuous_cos.div_const δ)).mul (continuous_sin.neg.div_const δ)).mul
    (continuous_sin.neg.div_const δ)).add
    (((contDiff_hh.continuous_deriv (by simp)).comp (continuous_cos.div_const δ)).mul
      (continuous_cos.neg.div_const δ))

lemma exists_bound_angY (q : AngIndex n) : ∃ C, 0 ≤ C ∧ ∀ ζ : JacobiSpectrum.Sph n,
    |angY q (ζ : JacobiSpectrum.V n)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := JacobiSpectrum.Sph n)).exists_bound_of_continuousOn
    ((contDiff_angY q).continuous.comp continuous_subtype_val).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun ζ => (hC ζ (mem_univ _)).trans (le_max_left _ _)⟩

/-- `j φ_m → b` in `X`. -/
theorem tendsto_jT_phiM (hn : 2 ≤ n) (qk : AngIndex n × ℕ) :
    Tendsto (fun m => jT n (phiM m qk)) atTop (𝓝 (prodBasis hn qk)) := by
  set f := radFun n (ϱq qk.1) qk.2 with hf
  set Y := angY qk.1 with hY
  obtain ⟨K, hK0, hK⟩ := radFun_bounds (n := n) (one_le_ϱq hn qk.1) qk.2
  obtain ⟨CY, hCY0, hCY⟩ := exists_bound_angY qk.1
  set F : ℕ → ℝ × JacobiSpectrum.Sph n → ℝ := fun m p =>
    cos p.1 ^ (2 * n) * ((h1 (δs m) p.1 - 1) * f p.1 * Y p.2) ^ 2
  have hnorm : ∀ m, ‖jT n (phiM m qk) - prodBasis hn qk‖ ^ 2 = ∫ p, F m p ∂JacobiSpectrum.μ n := by
    intro m
    have hrep : (jT n (phiM m qk) - prodBasis hn qk : X n) =ᵐ[Xmeas n]
        fun p => gD (δs m) qk p.1 * Y p.2 - f p.1 * Y p.2 := by
      filter_upwards [Lp.coeFn_sub (jT n (phiM m qk)) (prodBasis hn qk),
        coeFn_jX _ (phiM m qk).2.1.continuous, coeFn_prodBasis hn qk] with p h1 h2 h3
      rw [h1, Pi.sub_apply, jT_apply, h2, h3]
      rfl
    rw [← real_inner_self_eq_norm_sq, inner_X_eq hrep hrep, integral_Xmeas_eq_μ]
    refine integral_congr_ae ?_
    filter_upwards [ae_μ_mem n] with p hp
    rw [(gD_derivs (n := n) (δs m) qk hp).1]
    simp only [F]
    ring
  have hF : Tendsto (fun m => ∫ p, F m p ∂JacobiSpectrum.μ n) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := JacobiSpectrum.μ n) (F := F)
      (f := fun _ => 0) (fun _ => K ^ 2 * CY ^ 2) (fun m => ?_) (integrable_const _)
      (fun m => ?_) ?_
    · simpa using this
    · have m1 : Measurable fun p : ℝ × JacobiSpectrum.Sph n => f p.1 :=
        (measurable_radFun _ _).comp measurable_fst
      have m2 : Measurable fun p : ℝ × JacobiSpectrum.Sph n => Y p.2 :=
        ((contDiff_angY qk.1).continuous.comp (continuous_subtype_val.comp
          continuous_snd)).measurable
      have m3 : Measurable fun p : ℝ × JacobiSpectrum.Sph n => h1 (δs m) p.1 :=
        ((continuous_h1 _).comp continuous_fst).measurable
      exact (((measurable_cos.comp measurable_fst).pow_const _).mul
        ((((m3.sub measurable_const).mul m1).mul m2).pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_μ_mem n] with p hp
      have hc := cos_pos_of_mem_Ioo hp
      have hb := (hK p.1 hp).1
      have hh1 : |h1 (δs m) p.1 - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hh_nonneg (cos p.1 / δs m), hh_le_one (cos p.1 / δs m),
          show h1 (δs m) p.1 = hh (cos p.1 / δs m) from rfl]
      have hYb := hCY p.2
      have e : F m p = (h1 (δs m) p.1 - 1) ^ 2 * (cos p.1 ^ n * f p.1) ^ 2 * Y p.2 ^ 2 := by
        simp only [F]; ring
      rw [e, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hc1 := cos_le_one p.1
      have h1' : (h1 (δs m) p.1 - 1) ^ 2 ≤ 1 := by
        have a1 := abs_nonneg (h1 (δs m) p.1 - 1)
        have a2 := sq_abs (h1 (δs m) p.1 - 1)
        nlinarith
      have h2' : (cos p.1 ^ n * f p.1) ^ 2 ≤ K ^ 2 := by
        have : |cos p.1 ^ n * f p.1| ≤ K := hb.trans (by nlinarith)
        have a1 := sq_abs (cos p.1 ^ n * f p.1)
        have a2 := abs_nonneg (cos p.1 ^ n * f p.1)
        nlinarith
      have h3' : Y p.2 ^ 2 ≤ CY ^ 2 := by
        have a1 := sq_abs (Y p.2)
        have a2 := abs_nonneg (Y p.2)
        nlinarith
      calc (h1 (δs m) p.1 - 1) ^ 2 * (cos p.1 ^ n * f p.1) ^ 2 * Y p.2 ^ 2 ≤ 1 * K ^ 2 * CY ^ 2 := by
            gcongr
      _ = K ^ 2 * CY ^ 2 := by ring
    · filter_upwards [ae_μ_mem n] with p hp
      have hc := cos_pos_of_mem_Ioo hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_h1_one hc] with m hm
      simp [F, hm]
  have h2 : Tendsto (fun m => ‖jT n (phiM m qk) - prodBasis hn qk‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hF
    simp only [Real.sqrt_zero] at this
    refine this.congr fun m => ?_
    simp only [Function.comp, ← hnorm m, Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.2 h2


/-- The defect `⟪j φ_i, A φ_k⟫ − µ_k ⟪j φ_i, j φ_k⟫ → 0` (the cut-off terms vanish in the
limit; dominated convergence with a constant dominant, since `ϱ ≥ 1`). -/
theorem tendsto_defect (hn : 2 ≤ n) (i k : AngIndex n × ℕ) :
    Tendsto (fun m => ⟪jT n (phiM m i), AT n (phiM m k)⟫_ℝ -
      prodEig k * ⟪jT n (phiM m i), jT n (phiM m k)⟫_ℝ) atTop (𝓝 0) := by
  set fi := radFun n (ϱq i.1) i.2
  set fk := radFun n (ϱq k.1) k.2
  set Yi := angY i.1
  set Yk := angY k.1
  obtain ⟨Ki, hKi0, hKi⟩ := radFun_bounds (n := n) (one_le_ϱq hn i.1) i.2
  obtain ⟨Kk, hKk0, hKk⟩ := radFun_bounds (n := n) (one_le_ϱq hn k.1) k.2
  obtain ⟨Ci, hCi0, hCi⟩ := exists_bound_angY i.1
  obtain ⟨Ck, hCk0, hCk⟩ := exists_bound_angY k.1
  obtain ⟨C₁, hC₁0, hb₁⟩ := exists_bound_deriv_hh
  obtain ⟨C₂, hC₂0, hb₂⟩ := exists_bound_deriv2_hh
  set E : ℕ → ℝ → ℝ := fun m u => -(d2 (δs m) u * fk u) - 2 * (d1 (δs m) u * deriv fk u) +
    2 * n * (sin u / cos u) * (d1 (δs m) u * fk u)
  set G : ℕ → ℝ × JacobiSpectrum.Sph n → ℝ := fun m p =>
    cos p.1 ^ (2 * n) * ((h1 (δs m) p.1 * fi p.1 * Yi p.2) * (Yk p.2 * E m p.1))
  have hval : ∀ m, ⟪jT n (phiM m i), AT n (phiM m k)⟫_ℝ -
      prodEig k * ⟪jT n (phiM m i), jT n (phiM m k)⟫_ℝ = ∫ p, G m p ∂JacobiSpectrum.μ n := by
    intro m
    rw [← real_inner_smul_right, ← inner_sub_right]
    have hrep : (AT n (phiM m k) - prodEig k • jT n (phiM m k) : X n) =ᵐ[Xmeas n]
        fun p => Lop n (phiM m k : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) -
          prodEig k * (phiM m k : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) := by
      filter_upwards [Lp.coeFn_sub (AT n (phiM m k)) (prodEig k • jT n (phiM m k)),
        Lp.coeFn_smul (prodEig k) (jT n (phiM m k)),
        coeFn_jX _ (continuous_Lop (n := n) (phiM m k).2),
        coeFn_jX _ (phiM m k).2.1.continuous] with p h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, AT_apply, jT_apply, h3, h4, smul_eq_mul]
    rw [jT_apply, inner_X_eq (coeFn_jX _ (phiM m i).2.1.continuous) hrep, integral_Xmeas_eq_μ]
    refine integral_congr_ae ?_
    filter_upwards [ae_μ_mem n] with p hp
    have hL := Lop_phiM hn m k hp (ζ := (p.2 : JacobiSpectrum.V n)) (by simp)
    simp only [G, E]
    rw [show (phiM m k : ℝ × JacobiSpectrum.V n → ℝ) = fun p => gD (δs m) k p.1 * angY k.1 p.2
      from rfl, hL, phiM_apply, (gD_derivs (n := n) (δs m) i hp).1]
    ring
  rw [show (fun m => ⟪jT n (phiM m i), AT n (phiM m k)⟫_ℝ -
      prodEig k * ⟪jT n (phiM m i), jT n (phiM m k)⟫_ℝ) =
      fun m => ∫ p, G m p ∂JacobiSpectrum.μ n from funext hval]
  set D₁ := 2 * C₁
  set D₂ := 4 * C₂ + 2 * C₁
  set B := Ci * Ck * Ki * (D₂ * Kk + 2 * D₁ * Kk + 2 * n * D₁ * Kk)
  have := tendsto_integral_of_dominated_convergence (μ := JacobiSpectrum.μ n) (F := G)
    (f := fun _ => 0) (fun _ => B) (fun m => ?_) (integrable_const _) (fun m => ?_) ?_
  · simpa using this
  · have m1 : Measurable fun p : ℝ × JacobiSpectrum.Sph n => fi p.1 :=
      (measurable_radFun _ _).comp measurable_fst
    have m1k : Measurable fun p : ℝ × JacobiSpectrum.Sph n => fk p.1 :=
      (measurable_radFun _ _).comp measurable_fst
    have m1d : Measurable fun p : ℝ × JacobiSpectrum.Sph n => deriv fk p.1 :=
      (measurable_deriv _).comp measurable_fst
    have m2 : Measurable fun p : ℝ × JacobiSpectrum.Sph n => Yi p.2 :=
      ((contDiff_angY i.1).continuous.comp (continuous_subtype_val.comp continuous_snd)).measurable
    have m2k : Measurable fun p : ℝ × JacobiSpectrum.Sph n => Yk p.2 :=
      ((contDiff_angY k.1).continuous.comp (continuous_subtype_val.comp continuous_snd)).measurable
    have m3 : Measurable fun p : ℝ × JacobiSpectrum.Sph n => h1 (δs m) p.1 :=
      ((continuous_h1 _).comp continuous_fst).measurable
    have m4 : Measurable fun p : ℝ × JacobiSpectrum.Sph n => d1 (δs m) p.1 :=
      ((continuous_d1 _).comp continuous_fst).measurable
    have m5 : Measurable fun p : ℝ × JacobiSpectrum.Sph n => d2 (δs m) p.1 :=
      ((continuous_d2 _).comp continuous_fst).measurable
    have mc : Measurable fun p : ℝ × JacobiSpectrum.Sph n => cos p.1 :=
      measurable_cos.comp measurable_fst
    have msn : Measurable fun p : ℝ × JacobiSpectrum.Sph n => sin p.1 :=
      measurable_sin.comp measurable_fst
    have mE : Measurable fun p : ℝ × JacobiSpectrum.Sph n => E m p.1 :=
      (((m5.mul m1k).neg.sub (measurable_const.mul (m4.mul m1d))).add
        ((measurable_const.mul (msn.div mc)).mul (m4.mul m1k)))
    exact ((mc.pow_const _).mul (((m3.mul m1).mul m2).mul (m2k.mul mE))).aestronglyMeasurable
  · filter_upwards [ae_μ_mem n] with p hp
    have hc : 0 < cos p.1 := cos_pos_of_mem_Ioo hp
    have hc1 : cos p.1 ≤ 1 := cos_le_one p.1
    obtain ⟨hai, -⟩ := hKi p.1 hp
    obtain ⟨hak, hbk⟩ := hKk p.1 hp
    have he1 : |cos p.1 * d1 (δs m) p.1| ≤ D₁ := by
      rw [abs_mul, abs_of_pos hc]
      have := abs_d1_le hC₁0 hb₁ (δs_pos m) hc
      calc cos p.1 * |d1 (δs m) p.1| ≤ cos p.1 * (2 * C₁ / cos p.1) := by gcongr
        _ = D₁ := by simp only [D₁]; field_simp
    have he2 : |cos p.1 ^ 2 * d2 (δs m) p.1| ≤ D₂ := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have := abs_d2_le hC₁0 hC₂0 hb₁ hb₂ (δs_pos m) hc
      calc cos p.1 ^ 2 * |d2 (δs m) p.1| ≤ cos p.1 ^ 2 * ((4 * C₂ + 2 * C₁) / cos p.1 ^ 2) := by gcongr
        _ = D₂ := by simp only [D₂]; field_simp
    have hai' : |cos p.1 ^ n * fi p.1 / cos p.1| ≤ Ki := by
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]; exact hai
    have hak' : |cos p.1 ^ n * fk p.1 / cos p.1| ≤ Kk := by
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]; exact hak
    have hbk' : |cos p.1 ^ (n + 1) * deriv fk p.1 / cos p.1| ≤ Kk := by
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]; exact hbk
    have hh1 : |h1 (δs m) p.1| ≤ 1 := by
      show |hh (cos p.1 / δs m)| ≤ 1
      rw [abs_of_nonneg (hh_nonneg _)]; exact hh_le_one _
    have hs : |sin p.1| ≤ 1 := abs_sin_le_one p.1
    have e : G m p = h1 (δs m) p.1 * Yi p.2 * Yk p.2 * ((cos p.1 ^ n * fi p.1 / cos p.1) *
        (-(cos p.1 ^ 2 * d2 (δs m) p.1) * (cos p.1 ^ n * fk p.1 / cos p.1) -
          2 * (cos p.1 * d1 (δs m) p.1) * (cos p.1 ^ (n + 1) * deriv fk p.1 / cos p.1) +
          2 * n * sin p.1 * (cos p.1 * d1 (δs m) p.1) * (cos p.1 ^ n * fk p.1 / cos p.1))) := by
      simp only [G, E]
      field_simp
      ring
    rw [e, Real.norm_eq_abs]
    set ai := cos p.1 ^ n * fi p.1 / cos p.1
    set ak := cos p.1 ^ n * fk p.1 / cos p.1
    set bk := cos p.1 ^ (n + 1) * deriv fk p.1 / cos p.1
    set e1 := cos p.1 * d1 (δs m) p.1
    set e2 := cos p.1 ^ 2 * d2 (δs m) p.1
    have hinner : |-e2 * ak - 2 * e1 * bk + 2 * n * sin p.1 * e1 * ak| ≤
        D₂ * Kk + 2 * D₁ * Kk + 2 * n * D₁ * Kk := by
      have t1 : |-e2 * ak| ≤ D₂ * Kk := by
        rw [abs_mul, abs_neg]; exact mul_le_mul he2 hak' (abs_nonneg _) (by positivity)
      have t2 : |2 * e1 * bk| ≤ 2 * D₁ * Kk := by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left he1 (by norm_num)) hbk' (abs_nonneg _)
          (by positivity)
      have t3 : |2 * n * sin p.1 * e1 * ak| ≤ 2 * n * D₁ * Kk := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n)]
        have := mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * n)) he1
          (abs_nonneg _) (by positivity)
        have := mul_le_mul this hak' (abs_nonneg _) (by positivity)
        linarith
      calc |-e2 * ak - 2 * e1 * bk + 2 * n * sin p.1 * e1 * ak|
          ≤ |-e2 * ak| + |2 * e1 * bk| + |2 * n * sin p.1 * e1 * ak| := by
            have := abs_add_le (-e2 * ak - 2 * e1 * bk) (2 * n * sin p.1 * e1 * ak)
            have := abs_sub (-e2 * ak) (2 * e1 * bk)
            linarith
        _ ≤ _ := by linarith
    calc |h1 (δs m) p.1 * Yi ↑p.2 * Yk ↑p.2 * (ai * (-e2 * ak - 2 * e1 * bk + 2 * n * sin p.1 * e1 * ak))|
        = |h1 (δs m) p.1| * |Yi ↑p.2| * |Yk ↑p.2| * (|ai| *
            |-e2 * ak - 2 * e1 * bk + 2 * n * sin p.1 * e1 * ak|) := by
          simp only [abs_mul]
      _ ≤ 1 * Ci * Ck * (Ki * (D₂ * Kk + 2 * D₁ * Kk + 2 * n * D₁ * Kk)) := by
          gcongr
          · exact hCi p.2
          · exact hCk p.2
      _ = B := by ring
  · filter_upwards [ae_μ_mem n] with p hp
    have hc := cos_pos_of_mem_Ioo hp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_d1_zero hc, eventually_d2_zero hc] with m h1m h2m
    simp [G, E, h1m, h2m]


/-! ### The approximation hypothesis -/

instance (n : ℕ) : DecidableEq (AngIndex n) := by unfold AngIndex; infer_instance

/-- **S4c: the basis is approximable by test functions** (hypothesis `happrox` of
`iSup_finrank_eq_encard` for `T = Tst n`, `j = jT n`, `A = AT n`, `b = prodBasis hn`,
`μ = prodEig`). -/
theorem happrox_prodBasis (hn : 2 ≤ n) :
    ∀ (J : Finset (AngIndex n × ℕ)) (ε : ℝ), 0 < ε → ∃ φ : AngIndex n × ℕ → Tst n,
      ∀ i ∈ J, ∀ k ∈ J,
        |⟪jT n (φ i), jT n (φ k)⟫_ℝ - (if i = k then 1 else 0)| < ε ∧
        |⟪jT n (φ i), AT n (φ k)⟫_ℝ - (if i = k then prodEig i else 0)| < ε := by
  intro J ε hε
  have horth : ∀ i k, ⟪prodBasis hn i, prodBasis hn k⟫_ℝ = if i = k then 1 else 0 := fun i k =>
    orthonormal_iff_ite.1 (prodBasis hn).orthonormal i k
  have hT1 : ∀ i k, Tendsto (fun m => ⟪jT n (phiM m i), jT n (phiM m k)⟫_ℝ) atTop
      (𝓝 (if i = k then 1 else 0)) := fun i k => by
    rw [← horth]; exact (tendsto_jT_phiM hn i).inner (tendsto_jT_phiM hn k)
  have hT2 : ∀ i k, Tendsto (fun m => ⟪jT n (phiM m i), AT n (phiM m k)⟫_ℝ) atTop
      (𝓝 (if i = k then prodEig i else 0)) := fun i k => by
    have h := (tendsto_defect hn i k).add ((hT1 i k).const_mul (prodEig k))
    have e : (0 : ℝ) + prodEig k * (if i = k then 1 else 0) = if i = k then prodEig i else 0 := by
      split_ifs with h' <;> simp [h']
    rw [e] at h
    refine h.congr fun m => ?_
    ring
  have hev : ∀ᶠ m in atTop, ∀ i ∈ J, ∀ k ∈ J,
      |⟪jT n (phiM m i), jT n (phiM m k)⟫_ℝ - (if i = k then 1 else 0)| < ε ∧
      |⟪jT n (phiM m i), AT n (phiM m k)⟫_ℝ - (if i = k then prodEig i else 0)| < ε := by
    rw [eventually_all_finset]
    intro i _
    rw [eventually_all_finset]
    intro k _
    have h1 := Metric.tendsto_nhds.1 (hT1 i k) ε hε
    have h2 := Metric.tendsto_nhds.1 (hT2 i k) ε hε
    filter_upwards [h1, h2] with m hm1 hm2
    exact ⟨by rwa [Real.dist_eq] at hm1, by rwa [Real.dist_eq] at hm2⟩
  obtain ⟨m, hm⟩ := hev.exists
  exact ⟨phiM m, hm⟩

end PansuC2.Spectrum
