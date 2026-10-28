/-
T2, step R3: **the radial (constant angular sector) part of the stability inequality of the Pansu
sphere** (CKL-JS, CKL-JS Corollary 1.4 restricted to the sector `(d,m) = (0,0)` of
CKL-JS Proposition 6.1, with the dilation pairing CKL-JS (5.7)).

In the meridian coordinate `u ∈ I = (−π/2, π/2)` of the unit Pansu sphere (`dσ_H = cos^{2n}u du dω`,
CKL-JS Corollary 3.2), the Jacobi form CKL-JS (3.6) on functions of `u` alone is
`Q_rad(f) = ∫_I cos^{2n}u f'² − (2n−2) cos^{2n−2}u f²`, and the volume constraint is
`∫_I cos^{2n}u f = 0`. We prove `Q_rad(f) ≥ 0` under the constraint, for `f ∈ C¹(ℝ)` (`n ≥ 2`),
without the spectral theory of the source:

* `zonal_poincare`: `∫ cos^k F'² ≥ (k+1) ∫ cos^k F²` if `∫ cos^k F = 0` (`k ≥ 2`; the zonal Poincaré
  inequality of `S^{k+1}`). Proof: with `Φ = ∫_{−π/2}^u cos^k F` and `G = −Φ/cos^k`,
  `∫ cos^k F² = ∫ cos^k F' G` (integration by parts) and, from the pointwise ground-state identity
  `cos^k F² − (k+1) cos^k G² + (k+1)(cos^{k−1} sin G²)' = cos^{k−2}(G' cos + G sin)²`
  (`F = −G' + k tan G`), `∫ cos^k G² ≤ ∫ cos^k F² / (k+1)`.
* `radial_eq_zonal`: `Q_rad(f) = B(F) := ∫ cos^{2n−2}(F'² − (2n−1)F²)` for `F = f cos`.
* `zonalForm_dil_left`: the dilation pairing `B(F_D, F) = −2n ∫ cos^{2n−1} F`,
  `F_D = cos u + u sin u = cos u · φ_D`, `φ_D = 1 + u tan u` (CKL-JS (5.6)).
* `radial_stability`: the two-plane argument.

Numerical cross-check (mpmath, `n = 2, 3, 4`): the radial spectrum is `−(2n−1), 0, 2n+1, 4n+4, …`
and the constrained minimum of `Q_rad` is `0` (attained by `tan u`).
-/
module

public import Mathlib

@[expose] public section

open Real Set MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace PansuC2.Radial

/-! ### The primitive `Φ` and the partner function `G` -/

/-- `Φ(u) = ∫_{−π/2}^u cos^k F`. -/
def prim (k : ℕ) (F : ℝ → ℝ) (u : ℝ) : ℝ := ∫ t in (-(π / 2))..u, cos t ^ k * F t

/-- `G = −Φ / cos^k` (the partner function; `0` at `±π/2` by Lean's convention `x / 0 = 0`). -/
def partner (k : ℕ) (F : ℝ → ℝ) (u : ℝ) : ℝ := -prim k F u / cos u ^ k

lemma cos_pos_of_mem_Ioo' {u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) : 0 < cos u :=
  cos_pos_of_mem_Ioo hu

lemma cos_nonneg_of_mem_Icc' {u : ℝ} (hu : u ∈ Icc (-(π / 2)) (π / 2)) : 0 ≤ cos u :=
  cos_nonneg_of_mem_Icc hu

lemma hasDerivAt_prim (k : ℕ) {F : ℝ → ℝ} (hF : Continuous F) (u : ℝ) :
    HasDerivAt (prim k F) (cos u ^ k * F u) u := by
  have hc : Continuous fun t => cos t ^ k * F t := (continuous_cos.pow k).mul hF
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma continuous_prim (k : ℕ) {F : ℝ → ℝ} (hF : Continuous F) : Continuous (prim k F) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_prim k hF u).continuousAt

lemma prim_left (k : ℕ) (F : ℝ → ℝ) : prim k F (-(π / 2)) = 0 := by simp [prim]

/-- `cos` is monotone on `[−π/2, 0]`. -/
lemma cos_le_cos_left {t u : ℝ} (ht : -(π / 2) ≤ t) (htu : t ≤ u) (hu : u ≤ 0) :
    cos t ≤ cos u := by
  rw [← cos_neg t, ← cos_neg u]
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)

/-- `cos` is antitone on `[0, π/2]`. -/
lemma cos_le_cos_right {t u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ π / 2) :
    cos t ≤ cos u :=
  cos_le_cos_of_nonneg_of_le_pi hu (by linarith [pi_pos]) hut

/-- Near `−π/2`: `|Φ(u)| ≤ M (u + π/2) cos^k u` for `u ∈ [−π/2, 0]`. -/
lemma abs_prim_le_left (k : ℕ) {F : ℝ → ℝ} {M : ℝ}
    (hM : ∀ t ∈ Icc (-(π / 2)) (π / 2), |F t| ≤ M) {u : ℝ} (hu1 : -(π / 2) ≤ u) (hu2 : u ≤ 0) :
    |prim k F u| ≤ M * cos u ^ k * (u - -(π / 2)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(π / 2)) (b := u)
    (C := M * cos u ^ k) (f := fun t => cos t ^ k * F t) ?_
  · have h0 : 0 ≤ u + π / 2 := by linarith
    simpa [prim, abs_of_nonneg h0] using h
  intro t ht
  rw [uIoc_of_le hu1] at ht
  have ht0 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨ht.1.le, by linarith [ht.2, pi_pos]⟩
  have hct : cos t ≤ cos u := cos_le_cos_left ht.1.le ht.2 hu2
  have hFt : |F t| ≤ M := hM t ⟨ht.1.le, by linarith [ht.2, pi_pos]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht0, mul_comm]
  exact mul_le_mul hFt (pow_le_pow_left₀ ht0 hct k) (by positivity)
    ((abs_nonneg _).trans hFt)

lemma prim_eq_neg_right (k : ℕ) {F : ℝ → ℝ} (hF : Continuous F) (hmean : prim k F (π / 2) = 0)
    (u : ℝ) : prim k F u = -∫ t in u..(π / 2), cos t ^ k * F t := by
  have hc : Continuous fun t => cos t ^ k * F t := (continuous_cos.pow k).mul hF
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-(π / 2)) u) (hc.intervalIntegrable (μ := volume) u (π / 2))
  simp only [prim] at hmean ⊢
  linarith

/-- Near `π/2`: `|Φ(u)| ≤ M (π/2 − u) cos^k u` for `u ∈ [0, π/2]` (when `Φ(π/2) = 0`). -/
lemma abs_prim_le_right (k : ℕ) {F : ℝ → ℝ} (hF : Continuous F) (hmean : prim k F (π / 2) = 0)
    {M : ℝ} (hM : ∀ t ∈ Icc (-(π / 2)) (π / 2), |F t| ≤ M) {u : ℝ} (hu1 : 0 ≤ u)
    (hu2 : u ≤ π / 2) :
    |prim k F u| ≤ M * cos u ^ k * (π / 2 - u) := by
  rw [prim_eq_neg_right k hF hmean u, abs_neg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := π / 2)
    (C := M * cos u ^ k) (f := fun t => cos t ^ k * F t) ?_
  · have h0 : 0 ≤ π / 2 - u := by linarith
    simpa [abs_of_nonneg h0] using h
  intro t ht
  rw [uIoc_of_le hu2] at ht
  have ht0 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hct : cos t ≤ cos u := cos_le_cos_right hu1 ht.1.le ht.2
  have hFt : |F t| ≤ M := hM t ⟨by linarith [ht.1, pi_pos], ht.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht0, mul_comm]
  exact mul_le_mul hFt (pow_le_pow_left₀ ht0 hct k) (by positivity)
    ((abs_nonneg _).trans hFt)

lemma abs_neg_div_le {p c M d : ℝ} (hc : 0 ≤ c) (hMd : 0 ≤ M * d) (hp : |p| ≤ M * c * d) :
    |-p / c| ≤ M * d := by
  rcases hc.eq_or_lt with h | h
  · simp [← h, hMd]
  rw [abs_div, abs_neg, abs_of_pos h, div_le_iff₀ h]
  linarith

lemma abs_partner_le_left (k : ℕ) {F : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc (-(π / 2)) (π / 2), |F t| ≤ M) {u : ℝ} (hu1 : -(π / 2) ≤ u) (hu2 : u ≤ 0) :
    |partner k F u| ≤ M * (u - -(π / 2)) :=
  abs_neg_div_le (pow_nonneg (cos_nonneg_of_mem_Icc ⟨hu1, by linarith [pi_pos]⟩) k)
    (mul_nonneg hM0 (by linarith)) (abs_prim_le_left k hM hu1 hu2)

lemma abs_partner_le_right (k : ℕ) {F : ℝ → ℝ} (hF : Continuous F)
    (hmean : prim k F (π / 2) = 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc (-(π / 2)) (π / 2), |F t| ≤ M) {u : ℝ} (hu1 : 0 ≤ u) (hu2 : u ≤ π / 2) :
    |partner k F u| ≤ M * (π / 2 - u) :=
  abs_neg_div_le (pow_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hu2⟩) k)
    (mul_nonneg hM0 (by linarith)) (abs_prim_le_right k hF hmean hM hu1 hu2)

lemma exists_bound {F : ℝ → ℝ} (hF : Continuous F) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc (-(π / 2)) (π / 2), |F t| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(π / 2)) (b := π / 2)).exists_bound_of_continuousOn
    hF.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun t ht => (hC t ht).trans (le_max_left _ _)⟩

lemma partner_left (k : ℕ) (hk : 1 ≤ k) (F : ℝ → ℝ) : partner k F (-(π / 2)) = 0 := by
  simp [partner, cos_neg, cos_pi_div_two, zero_pow (by omega : k ≠ 0)]

lemma partner_right (k : ℕ) (hk : 1 ≤ k) (F : ℝ → ℝ) : partner k F (π / 2) = 0 := by
  simp [partner, cos_pi_div_two, zero_pow (by omega : k ≠ 0)]

/-- `G` is continuous on `[−π/2, π/2]` (it tends to `0` at both ends). -/
lemma continuousOn_partner (k : ℕ) (hk : 1 ≤ k) {F : ℝ → ℝ} (hF : Continuous F)
    (hmean : prim k F (π / 2) = 0) : ContinuousOn (partner k F) (Icc (-(π / 2)) (π / 2)) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound hF
  intro u hu
  rcases eq_or_lt_of_le hu.1 with h1 | h1
  · -- left end
    subst h1
    rw [ContinuousWithinAt, partner_left k hk]
    have hev : ∀ᶠ v in 𝓝[Icc (-(π / 2)) (π / 2)] (-(π / 2)),
        ‖partner k F v‖ ≤ M * (v - -(π / 2)) := by
      have : Iio (0 : ℝ) ∈ 𝓝 (-(π / 2)) := Iio_mem_nhds (by linarith [pi_pos])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with v hv hv0
      exact abs_partner_le_left k hM0 hM hv.1 (le_of_lt hv0)
    refine squeeze_zero_norm' hev ?_
    have : Tendsto (fun v : ℝ => M * (v - -(π / 2))) (𝓝 (-(π / 2))) (𝓝 (M * (-(π / 2) - -(π / 2)))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto _)
    simpa using this.mono_left nhdsWithin_le_nhds
  rcases eq_or_lt_of_le hu.2 with h2 | h2
  · -- right end
    subst h2
    rw [ContinuousWithinAt, partner_right k hk]
    have hev : ∀ᶠ v in 𝓝[Icc (-(π / 2)) (π / 2)] (π / 2),
        ‖partner k F v‖ ≤ M * (π / 2 - v) := by
      have : Ioi (0 : ℝ) ∈ 𝓝 (π / 2) := Ioi_mem_nhds (by linarith [pi_pos])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with v hv hv0
      exact abs_partner_le_right k hF hmean hM0 hM (le_of_lt hv0) hv.2
    refine squeeze_zero_norm' hev ?_
    have : Tendsto (fun v : ℝ => M * (π / 2 - v)) (𝓝 (π / 2)) (𝓝 (M * (π / 2 - π / 2))) :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto _)
    simpa using this.mono_left nhdsWithin_le_nhds
  -- interior
  have hc : 0 < cos u := cos_pos_of_mem_Ioo ⟨h1, h2⟩
  refine ContinuousAt.continuousWithinAt ?_
  exact ((continuous_prim k hF).continuousAt.neg).div ((continuous_cos.pow k).continuousAt)
    (pow_ne_zero _ hc.ne')

/-- `G' = −F + k tan G` on `(−π/2, π/2)`. -/
lemma hasDerivAt_partner (j : ℕ) {F : ℝ → ℝ} (hF : Continuous F) {u : ℝ}
    (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (partner (j + 1) F)
      (-F u + (j + 1 : ℝ) * (sin u / cos u) * partner (j + 1) F u) u := by
  have hc : 0 < cos u := cos_pos_of_mem_Ioo hu
  have h1 := (hasDerivAt_prim (j + 1) hF u).neg
  have h2 := (hasDerivAt_cos u).pow (j + 1)
  have h := h1.div h2 (pow_ne_zero _ hc.ne')
  unfold partner
  convert h using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, Pi.neg_apply]
  field_simp
  ring

lemma uIcc_I : uIcc (-(π / 2)) (π / 2) = Icc (-(π / 2)) (π / 2) :=
  uIcc_of_le (by linarith [pi_pos])

lemma intervalIntegrable_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-(π / 2)) (π / 2))) :
    IntervalIntegrable f volume (-(π / 2)) (π / 2) :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_I])

/-! ### The ground-state (Picone) identity -/

/-- The pointwise ground-state identity behind `integral_partner_sq_le`:
with `D = G' = −F + (k) tan G`, `k = j + 2`,
`(k+1) (cos^{k−1} sin G²)' − ((k+1) cos^k G² − cos^k F²) = cos^{k−2} (cos D + sin G)²`. -/
lemma picone_alg (j : ℕ) {c s G D F : ℝ} (hc : c ≠ 0) (hD : D = -F + ((j : ℝ) + 2) * (s / c) * G) :
    ((j : ℝ) + 3) * ((((j : ℝ) + 1) * c ^ j * (-s) * s + c ^ (j + 1) * c) * G ^ 2 +
        c ^ (j + 1) * s * (2 * G * D)) -
      (((j : ℝ) + 3) * c ^ (j + 2) * G ^ 2 - c ^ (j + 2) * F ^ 2) =
      c ^ j * (c * D + s * G) ^ 2 := by
  have hcF : c * F = ((j : ℝ) + 2) * s * G - c * D := by
    rw [hD]; field_simp; ring
  have h2 : c ^ (j + 2) * F ^ 2 = c ^ j * (c * F) ^ 2 := by ring
  rw [h2, hcF]
  ring

/-- `H = cos^{k−1} sin G²` (`k = j + 2`), the boundary term of the ground-state identity. -/
def bdry (j : ℕ) (F : ℝ → ℝ) (u : ℝ) : ℝ := cos u ^ (j + 1) * sin u * partner (j + 2) F u ^ 2

lemma hasDerivAt_bdry (j : ℕ) {F : ℝ → ℝ} (hF : Continuous F) {u : ℝ}
    (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (bdry j F)
      ((((j : ℝ) + 1) * cos u ^ j * (-sin u) * sin u + cos u ^ (j + 1) * cos u) *
          partner (j + 2) F u ^ 2 +
        cos u ^ (j + 1) * sin u *
          (2 * partner (j + 2) F u *
            (-F u + ((j : ℝ) + 2) * (sin u / cos u) * partner (j + 2) F u))) u := by
  have hG := hasDerivAt_partner (j + 1) hF hu
  have h1 := ((hasDerivAt_cos u).pow (j + 1)).mul (hasDerivAt_sin u)
  have h2 := hG.pow 2
  have h := h1.mul h2
  unfold bdry
  convert h using 1
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel]
  push_cast
  ring

/-- **Ground-state inequality for the partner function**:
`(k+1) ∫ cos^k G² ≤ ∫ cos^k F²` (`k = j + 2`), when `∫ cos^k F = 0`. -/
lemma integral_partner_sq_le (j : ℕ) {F : ℝ → ℝ} (hF : Continuous F)
    (hmean : prim (j + 2) F (π / 2) = 0) :
    ((j : ℝ) + 3) * ∫ u in (-(π / 2))..(π / 2), cos u ^ (j + 2) * partner (j + 2) F u ^ 2 ≤
      ∫ u in (-(π / 2))..(π / 2), cos u ^ (j + 2) * F u ^ 2 := by
  have hGc := continuousOn_partner (j + 2) (by omega) hF hmean
  set G := partner (j + 2) F
  have hab : -(π / 2) ≤ π / 2 := by linarith [pi_pos]
  have hcontH : ContinuousOn (fun u => ((j : ℝ) + 3) * bdry j F u) (Icc (-(π / 2)) (π / 2)) := by
    refine continuousOn_const.mul ?_
    exact (((continuous_cos.pow (j + 1)).mul continuous_sin).continuousOn).mul (hGc.pow 2)
  have hφc : ContinuousOn (fun u => ((j : ℝ) + 3) * (cos u ^ (j + 2) * G u ^ 2) -
      cos u ^ (j + 2) * F u ^ 2) (Icc (-(π / 2)) (π / 2)) := by
    refine (continuousOn_const.mul ((continuous_cos.pow _).continuousOn.mul (hGc.pow 2))).sub ?_
    exact ((continuous_cos.pow _).mul (hF.pow 2)).continuousOn
  have key := integral_le_sub_of_hasDeriv_right_of_le hab hcontH
    (fun u hu => (((hasDerivAt_bdry j hF hu).const_mul ((j : ℝ) + 3)).hasDerivWithinAt))
    (hφc.integrableOn_compact isCompact_Icc) (fun u hu => by
      have hc : cos u ≠ 0 := (cos_pos_of_mem_Ioo hu).ne'
      have := picone_alg j (c := cos u) (s := sin u) (G := G u) (F := F u)
        (D := -F u + ((j : ℝ) + 2) * (sin u / cos u) * G u) hc rfl
      have hnn : 0 ≤ cos u ^ j * (cos u * (-F u + ((j : ℝ) + 2) * (sin u / cos u) * G u) +
          sin u * G u) ^ 2 := mul_nonneg (pow_nonneg (cos_pos_of_mem_Ioo hu).le _) (sq_nonneg _)
      simp only [G] at this hnn ⊢
      nlinarith)
  have hbl : bdry j F (-(π / 2)) = 0 := by simp [bdry, cos_neg, cos_pi_div_two]
  have hbr : bdry j F (π / 2) = 0 := by simp [bdry, cos_pi_div_two]
  simp only [hbl, hbr, mul_zero, sub_zero, sub_self] at key
  have hi1 : IntervalIntegrable (fun u => cos u ^ (j + 2) * G u ^ 2) volume (-(π / 2)) (π / 2) :=
    intervalIntegrable_of_continuousOn ((continuous_cos.pow _).continuousOn.mul (hGc.pow 2))
  have hi2 : IntervalIntegrable (fun u => cos u ^ (j + 2) * F u ^ 2) volume (-(π / 2)) (π / 2) :=
    ((continuous_cos.pow _).mul (hF.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi1.const_mul _) hi2, intervalIntegral.integral_const_mul] at key
  linarith

/-- Integration by parts: `∫ cos^k F² = ∫ cos^k F' G` (when `∫ cos^k F = 0`). -/
lemma integral_sq_eq_integral_deriv_partner (k : ℕ) (hk : 1 ≤ k) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hmean : prim k F (π / 2) = 0) :
    ∫ u in (-(π / 2))..(π / 2), cos u ^ k * F u ^ 2 =
      ∫ u in (-(π / 2))..(π / 2), cos u ^ k * deriv F u * partner k F u := by
  have hFc : Continuous F := hF.continuous
  have hF'c : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -(π / 2)) (b := π / 2) (u := F) (v := prim k F) (u' := deriv F)
    (v' := fun t => cos t ^ k * F t) hFc.continuousOn (continuous_prim k hFc).continuousOn
    (fun x _ => (hFd x).hasDerivAt) (fun x _ => hasDerivAt_prim k hFc x)
    (hF'c.intervalIntegrable _ _) ((((continuous_cos.pow k).mul hFc)).intervalIntegrable _ _)
  rw [hmean, prim_left, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have h1 : ∫ u in (-(π / 2))..(π / 2), cos u ^ k * F u ^ 2 =
      ∫ u in (-(π / 2))..(π / 2), F u * (cos u ^ k * F u) :=
    intervalIntegral.integral_congr fun u _ => by ring
  have h2 : ∫ u in (-(π / 2))..(π / 2), cos u ^ k * deriv F u * partner k F u =
      ∫ u in (-(π / 2))..(π / 2), -(deriv F u * prim k F u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_I] at hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst h; simp [partner, prim_left, cos_neg, cos_pi_div_two, zero_pow (by omega : k ≠ 0)]
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · subst h'; simp [partner, hmean, cos_pi_div_two, zero_pow (by omega : k ≠ 0)]
    have hc : cos u ^ k ≠ 0 := pow_ne_zero _ (cos_pos_of_mem_Ioo ⟨h, h'⟩).ne'
    unfold partner
    field_simp
  rw [h1, hibp, h2, intervalIntegral.integral_neg]

/-- **Zonal Poincaré inequality** (the Poincaré inequality of `S^{k+1}` on zonal functions, the case
of the constant angular sector needed for CKL-JS Corollary 1.4): for `k ≥ 2` and
`F ∈ C¹(ℝ)` with `∫_{−π/2}^{π/2} cos^k u F(u) du = 0`,
`(k+1) ∫_{−π/2}^{π/2} cos^k F² ≤ ∫_{−π/2}^{π/2} cos^k F'²`. (Sharp: equality for `F = sin`.) -/
theorem zonal_poincare {k : ℕ} (hk : 2 ≤ k) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hmean : ∫ u in (-(π / 2))..(π / 2), cos u ^ k * F u = 0) :
    ((k : ℝ) + 1) * ∫ u in (-(π / 2))..(π / 2), cos u ^ k * F u ^ 2 ≤
      ∫ u in (-(π / 2))..(π / 2), cos u ^ k * deriv F u ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hm : prim (j + 2) F (π / 2) = 0 := hmean
  have hFc : Continuous F := hF.continuous
  have hF'c : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hGc := continuousOn_partner (j + 2) (by omega) hFc hm
  set G := partner (j + 2) F
  have hC := integral_partner_sq_le j hFc hm
  have hP := integral_sq_eq_integral_deriv_partner (j + 2) (by omega) hF hm
  set κ : ℝ := (j : ℝ) + 3
  have hw : Continuous fun u : ℝ => cos u ^ (j + 2) := continuous_cos.pow _
  -- `0 ≤ ∫ cos^k (F' − κ G)²`
  have hnn : 0 ≤ ∫ u in (-(π / 2))..(π / 2), cos u ^ (j + 2) * (deriv F u - κ * G u) ^ 2 := by
    refine intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun u hu => ?_
    exact mul_nonneg (pow_nonneg (cos_nonneg_of_mem_Icc hu) _) (sq_nonneg _)
  have hA : IntervalIntegrable (fun u => cos u ^ (j + 2) * deriv F u ^ 2) volume
      (-(π / 2)) (π / 2) := (hw.mul (hF'c.pow 2)).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun u => cos u ^ (j + 2) * deriv F u * G u) volume
      (-(π / 2)) (π / 2) :=
    intervalIntegrable_of_continuousOn ((hw.mul hF'c).continuousOn.mul hGc)
  have hCi : IntervalIntegrable (fun u => cos u ^ (j + 2) * G u ^ 2) volume (-(π / 2)) (π / 2) :=
    intervalIntegrable_of_continuousOn (hw.continuousOn.mul (hGc.pow 2))
  have hexp : ∫ u in (-(π / 2))..(π / 2), cos u ^ (j + 2) * (deriv F u - κ * G u) ^ 2 =
      (∫ u in (-(π / 2))..(π / 2), cos u ^ (j + 2) * deriv F u ^ 2) -
        2 * κ * (∫ u in (-(π / 2))..(π / 2), cos u ^ (j + 2) * deriv F u * G u) +
        κ ^ 2 * ∫ u in (-(π / 2))..(π / 2), cos u ^ (j + 2) * G u ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hA (hB.const_mul _),
      ← intervalIntegral.integral_add (hA.sub (hB.const_mul _)) (hCi.const_mul _)]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [hexp, ← hP] at hnn
  have hκ : (0 : ℝ) < κ := by positivity
  push_cast
  nlinarith

/-! ### The radial Jacobi form and the dilation pairing -/

/-- The zonal form `B(F, G) = ∫ cos^m (F'G' − (m+1) F G)` (`m = 2n − 2`); `Q_rad(f) = B(f cos, f cos)`. -/
def zonalForm (m : ℕ) (F G : ℝ → ℝ) : ℝ :=
  ∫ u in (-(π / 2))..(π / 2), cos u ^ m * (deriv F u * deriv G u - ((m : ℝ) + 1) * F u * G u)

/-- `F_D = cos u + u sin u = cos u · φ_D`, with `φ_D = 1 + u tan u` the normalized normal speed of
the dilation field on the unit Pansu sphere (CKL-JS (5.6)). -/
def dilZ (u : ℝ) : ℝ := cos u + u * sin u

lemma hasDerivAt_dilZ (u : ℝ) : HasDerivAt dilZ (u * cos u) u := by
  have h := (hasDerivAt_cos u).add ((hasDerivAt_id' u).mul (hasDerivAt_sin u))
  convert h using 1
  · funext v; simp [dilZ]
  · ring

lemma deriv_dilZ : deriv dilZ = fun u => u * cos u := funext fun u => (hasDerivAt_dilZ u).deriv

lemma contDiff_dilZ : ContDiff ℝ ⊤ dilZ :=
  contDiff_cos.add (contDiff_id.mul contDiff_sin)

lemma mul_sin_nonneg {u : ℝ} (hu : u ∈ Icc (-(π / 2)) (π / 2)) : 0 ≤ u * sin u := by
  rcases le_total 0 u with h | h
  · exact mul_nonneg h (sin_nonneg_of_nonneg_of_le_pi h (by linarith [hu.2, pi_pos]))
  · exact mul_nonneg_of_nonpos_of_nonpos h (sin_nonpos_of_nonpos_of_neg_pi_le h
      (by linarith [hu.1, pi_pos]))

lemma integral_cos_pow_mul_dilZ_pos (m : ℕ) :
    0 < ∫ u in (-(π / 2))..(π / 2), cos u ^ m * dilZ u := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (((continuous_cos.pow m).mul contDiff_dilZ.continuous).intervalIntegrable _ _)
    (fun u hu => ?_) (by linarith [pi_pos])
  have hc := cos_pos_of_mem_Ioo hu
  have := mul_sin_nonneg (Ioo_subset_Icc_self hu)
  exact mul_pos (pow_pos hc m) (by unfold dilZ; linarith)

/-- **Dilation pairing** (CKL-JS (5.7) on the constant angular sector):
`B(F_D, F) = −(m+2) ∫ cos^{m+1} F`, i.e. `Q(φ_D, φ) = −2n ∫ φ dσ_H` (`m = 2n − 2`). -/
theorem zonalForm_dil_left (m : ℕ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    zonalForm m dilZ F = -((m : ℝ) + 2) * ∫ u in (-(π / 2))..(π / 2), cos u ^ (m + 1) * F u := by
  have hFc : Continuous F := hF.continuous
  have hF'c : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  -- `∫ (u cos^{m+1}) F' = −∫ (cos^{m+1} − (m+1) u cos^m sin) F`
  have hv : ∀ x, HasDerivAt (fun u => u * cos u ^ (m + 1))
      (cos x ^ (m + 1) - ((m : ℝ) + 1) * x * cos x ^ m * sin x) x := by
    intro x
    have h := (hasDerivAt_id' x).mul ((hasDerivAt_cos x).pow (m + 1))
    convert h using 1
    simp only [Nat.add_sub_cancel, Pi.pow_apply]; push_cast; ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -(π / 2)) (b := π / 2) (u := fun u => u * cos u ^ (m + 1)) (v := F)
    (u' := fun x => cos x ^ (m + 1) - ((m : ℝ) + 1) * x * cos x ^ m * sin x) (v' := deriv F)
    ((continuous_id.mul (continuous_cos.pow _)).continuousOn) hFc.continuousOn
    (fun x _ => hv x) (fun x _ => (hFd x).hasDerivAt)
    (((continuous_cos.pow _).sub (((continuous_const.mul continuous_id).mul
      (continuous_cos.pow _)).mul continuous_sin)).intervalIntegrable _ _)
    (hF'c.intervalIntegrable _ _)
  simp only [cos_neg, cos_pi_div_two, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_mul,
    sub_zero] at hibp
  have hi1 : IntervalIntegrable (fun u => cos u ^ m * (u * cos u) * deriv F u) volume
      (-(π / 2)) (π / 2) :=
    (((continuous_cos.pow m).mul (continuous_id.mul continuous_cos)).mul hF'c).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u => cos u ^ m * (((m : ℝ) + 1) * dilZ u * F u)) volume
      (-(π / 2)) (π / 2) :=
    (((continuous_cos.pow m).mul ((continuous_const.mul contDiff_dilZ.continuous).mul
      hFc))).intervalIntegrable _ _
  have hi1' : IntervalIntegrable (fun u => u * cos u ^ (m + 1) * deriv F u) volume
      (-(π / 2)) (π / 2) :=
    (((continuous_id.mul (continuous_cos.pow _)).mul hF'c)).intervalIntegrable _ _
  have hsplit : zonalForm m dilZ F =
      (∫ u in (-(π / 2))..(π / 2), u * cos u ^ (m + 1) * deriv F u) -
        ∫ u in (-(π / 2))..(π / 2), cos u ^ m * (((m : ℝ) + 1) * dilZ u * F u) := by
    unfold zonalForm
    rw [← intervalIntegral.integral_sub hi1' hi2]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [deriv_dilZ]; ring
  have hi3 : IntervalIntegrable
      (fun x => (cos x ^ (m + 1) - ((m : ℝ) + 1) * x * cos x ^ m * sin x) * F x) volume
      (-(π / 2)) (π / 2) :=
    (((continuous_cos.pow _).sub (((continuous_const.mul continuous_id).mul
      (continuous_cos.pow _)).mul continuous_sin)).mul hFc).intervalIntegrable _ _
  have hsum : (∫ x in (-(π / 2))..(π / 2),
        (cos x ^ (m + 1) - ((m : ℝ) + 1) * x * cos x ^ m * sin x) * F x) +
      (∫ u in (-(π / 2))..(π / 2), cos u ^ m * (((m : ℝ) + 1) * dilZ u * F u)) =
      ((m : ℝ) + 2) * ∫ u in (-(π / 2))..(π / 2), cos u ^ (m + 1) * F u := by
    rw [← intervalIntegral.integral_add hi3 hi2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [dilZ]; ring
  rw [hsplit, hibp]
  linarith

lemma intervalIntegrable_zonal (m : ℕ) {F G : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    IntervalIntegrable (fun u => cos u ^ m * (deriv F u * deriv G u - ((m : ℝ) + 1) * F u * G u))
      volume (-(π / 2)) (π / 2) :=
  ((continuous_cos.pow m).mul (((hF.continuous_deriv le_rfl).mul (hG.continuous_deriv le_rfl)).sub
    ((continuous_const.mul hF.continuous).mul hG.continuous))).intervalIntegrable _ _

lemma zonalForm_comm (m : ℕ) (F G : ℝ → ℝ) : zonalForm m F G = zonalForm m G F := by
  unfold zonalForm
  exact intervalIntegral.integral_congr fun u _ => by ring

/-- Expansion of `B(αF − βD, αF − βD)`. -/
lemma zonalForm_comb (m : ℕ) {F D : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hD : ContDiff ℝ 1 D) (α β : ℝ) :
    zonalForm m (fun u => α * F u - β * D u) (fun u => α * F u - β * D u) =
      α ^ 2 * zonalForm m F F - 2 * α * β * zonalForm m D F + β ^ 2 * zonalForm m D D := by
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hDd : Differentiable ℝ D := hD.differentiable one_ne_zero
  have hder : deriv (fun u => α * F u - β * D u) = fun u => α * deriv F u - β * deriv D u := by
    funext u
    exact (((hFd u).hasDerivAt.const_mul α).sub ((hDd u).hasDerivAt.const_mul β)).deriv
  unfold zonalForm
  rw [hder]
  have i1 := intervalIntegrable_zonal m hF hF
  have i2 := intervalIntegrable_zonal m hD hF
  have i3 := intervalIntegrable_zonal m hD hD
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i1.const_mul _)
      (i2.const_mul _), ← intervalIntegral.integral_add ((i1.const_mul _).sub (i2.const_mul _))
      (i3.const_mul _)]
  exact intervalIntegral.integral_congr fun u _ => by ring

/-- `B(F, F) ≥ 0` when `∫ cos^m F = 0` (`m ≥ 2`): `zonal_poincare` in form language. -/
lemma zonalForm_self_nonneg (m : ℕ) (hm : 2 ≤ m) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hmean : ∫ u in (-(π / 2))..(π / 2), cos u ^ m * F u = 0) : 0 ≤ zonalForm m F F := by
  have h := zonal_poincare hm hF hmean
  have hsplit : zonalForm m F F = (∫ u in (-(π / 2))..(π / 2), cos u ^ m * deriv F u ^ 2) -
      ((m : ℝ) + 1) * ∫ u in (-(π / 2))..(π / 2), cos u ^ m * F u ^ 2 := by
    have hF'c : Continuous (deriv F) := hF.continuous_deriv le_rfl
    have hFc : Continuous F := hF.continuous
    unfold zonalForm
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (u := fun u => cos u ^ m * deriv F u ^ 2) (by fun_prop) _ _)
      (Continuous.intervalIntegrable (u := fun u => ((m : ℝ) + 1) * (cos u ^ m * F u ^ 2))
        (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun u _ => by ring
  linarith

/-- `Q_rad(f) = B(f cos, f cos)`: `∫ cos^{m+2} f'² − m cos^m f² = ∫ cos^m (F'² − (m+1)F²)`,
`F = f cos` (the boundary term `cos^{m+1} sin f²` vanishes at `±π/2`). -/
theorem radial_eq_zonal (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ u in (-(π / 2))..(π / 2), cos u ^ (m + 2) * deriv f u ^ 2 -
        (m : ℝ) * cos u ^ m * f u ^ 2) =
      zonalForm m (fun u => f u * cos u) (fun u => f u * cos u) := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hfc : Continuous f := hf.continuous
  have hf'c : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hder : deriv (fun u => f u * cos u) = fun u => deriv f u * cos u - f u * sin u := by
    funext u
    have h2 : HasDerivAt (fun u => f u * cos u) (deriv f u * cos u + f u * -sin u) u :=
      (hfd u).hasDerivAt.mul (hasDerivAt_cos u)
    rw [h2.deriv]; ring
  -- the boundary term
  set H : ℝ → ℝ := fun u => cos u ^ (m + 1) * sin u * f u ^ 2
  set H' : ℝ → ℝ := fun u => ((m : ℝ) + 1) * cos u ^ m * (-sin u) * sin u * f u ^ 2 +
    cos u ^ (m + 1) * cos u * f u ^ 2 + cos u ^ (m + 1) * sin u * (2 * f u * deriv f u)
  have hH : ∀ x, HasDerivAt H (H' x) x := by
    intro x
    have h := (((hasDerivAt_cos x).pow (m + 1)).mul (hasDerivAt_sin x)).mul
      ((hfd x).hasDerivAt.pow 2)
    convert h using 1
    simp only [H', Nat.add_sub_cancel, Pi.pow_apply, Pi.mul_apply]; push_cast; ring
  have hH'c : Continuous H' := by
    simp only [H']
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(π / 2)) (b := π / 2)
    (fun x _ => hH x) (hH'c.intervalIntegrable _ _)
  have hHl : H (-(π / 2)) = 0 := by simp [H, cos_neg, cos_pi_div_two]
  have hHr : H (π / 2) = 0 := by simp [H, cos_pi_div_two]
  rw [hHl, hHr, sub_zero] at hFTC
  unfold zonalForm
  rw [hder]
  have i1 : IntervalIntegrable (fun u => cos u ^ m * ((deriv f u * cos u - f u * sin u) *
      (deriv f u * cos u - f u * sin u) - ((m : ℝ) + 1) * (f u * cos u) * (f u * cos u)))
      volume (-(π / 2)) (π / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  have i2 : IntervalIntegrable (fun u => cos u ^ (m + 2) * deriv f u ^ 2 -
      (m : ℝ) * cos u ^ m * f u ^ 2) volume (-(π / 2)) (π / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  have hdiff : (∫ u in (-(π / 2))..(π / 2), cos u ^ (m + 2) * deriv f u ^ 2 -
      (m : ℝ) * cos u ^ m * f u ^ 2) -
      (∫ u in (-(π / 2))..(π / 2), cos u ^ m * ((deriv f u * cos u - f u * sin u) *
        (deriv f u * cos u - f u * sin u) - ((m : ℝ) + 1) * (f u * cos u) * (f u * cos u))) =
      ∫ u in (-(π / 2))..(π / 2), H' u := by
    rw [← intervalIntegral.integral_sub i2 i1]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [H']
    linear_combination ((m : ℝ) * cos u ^ m * f u ^ 2) * (sin_sq_add_cos_sq u)
  linarith

/-- **Radial stability inequality, `m`-form**: for `m ≥ 2`, `f ∈ C¹(ℝ)` with
`∫_{−π/2}^{π/2} cos^{m+2} f = 0`, `m ∫ cos^m f² ≤ ∫ cos^{m+2} f'²`. -/
theorem radial_stability_aux (m : ℕ) (hm : 2 ≤ m) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hvol : ∫ u in (-(π / 2))..(π / 2), cos u ^ (m + 2) * f u = 0) :
    (m : ℝ) * ∫ u in (-(π / 2))..(π / 2), cos u ^ m * f u ^ 2 ≤
      ∫ u in (-(π / 2))..(π / 2), cos u ^ (m + 2) * deriv f u ^ 2 := by
  set F : ℝ → ℝ := fun u => f u * cos u
  have hF : ContDiff ℝ 1 F := hf.mul contDiff_cos
  have hD : ContDiff ℝ 1 dilZ := contDiff_dilZ.of_le le_top
  set α := ∫ u in (-(π / 2))..(π / 2), cos u ^ m * dilZ u
  set β := ∫ u in (-(π / 2))..(π / 2), cos u ^ m * F u
  have hα : 0 < α := integral_cos_pow_mul_dilZ_pos m
  -- the combination `Ψ = αF − β F_D` has `∫ cos^m Ψ = 0`
  have hmean : ∫ u in (-(π / 2))..(π / 2), cos u ^ m * (α * F u - β * dilZ u) = 0 := by
    have e : (fun u => cos u ^ m * (α * F u - β * dilZ u)) =
        fun u => α * (cos u ^ m * F u) - β * (cos u ^ m * dilZ u) := by funext u; ring
    rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · ring
    · exact (((continuous_cos.pow m).mul hF.continuous).intervalIntegrable _ _).const_mul _
    · exact (((continuous_cos.pow m).mul hD.continuous).intervalIntegrable _ _).const_mul _
  have hΨ := zonalForm_self_nonneg m hm ((contDiff_const.mul hF).sub (contDiff_const.mul hD))
    hmean
  rw [zonalForm_comb m hF hD α β] at hΨ
  -- the dilation pairing
  have hDF : zonalForm m dilZ F = 0 := by
    rw [zonalForm_dil_left m hF]
    have : ∫ u in (-(π / 2))..(π / 2), cos u ^ (m + 1) * F u =
        ∫ u in (-(π / 2))..(π / 2), cos u ^ (m + 2) * f u :=
      intervalIntegral.integral_congr fun u _ => by simp only [F]; ring
    rw [this, hvol, mul_zero]
  have hDD : zonalForm m dilZ dilZ ≤ 0 := by
    rw [zonalForm_dil_left m hD]
    have := integral_cos_pow_mul_dilZ_pos (m + 1)
    have : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    nlinarith
  rw [hDF] at hΨ
  have hFF : 0 ≤ zonalForm m F F := by
    by_contra h
    replace h := not_le.mp h
    have : α ^ 2 * zonalForm m F F < 0 := mul_neg_of_pos_of_neg (by positivity) h
    nlinarith [sq_nonneg β]
  rw [← radial_eq_zonal m hf] at hFF
  have i1 : IntervalIntegrable (fun u => cos u ^ (m + 2) * deriv f u ^ 2) volume
      (-(π / 2)) (π / 2) :=
    ((continuous_cos.pow _).mul ((hf.continuous_deriv le_rfl).pow 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u => (m : ℝ) * cos u ^ m * f u ^ 2) volume
      (-(π / 2)) (π / 2) :=
    ((continuous_const.mul (continuous_cos.pow _)).mul (hf.continuous.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i1 i2] at hFF
  have e : ∫ u in (-(π / 2))..(π / 2), (m : ℝ) * cos u ^ m * f u ^ 2 =
      (m : ℝ) * ∫ u in (-(π / 2))..(π / 2), cos u ^ m * f u ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  linarith

/-- **Radial stability inequality of the unit Pansu sphere** (CKL-JS Corollary 1.4 on the
constant angular sector; `n ≥ 2`). For `f ∈ C¹(ℝ)` regarded as a function of the meridian coordinate
`u ∈ (−π/2, π/2)` with the volume constraint `∫_{−π/2}^{π/2} cos^{2n}u f(u) du = 0`
(`= ∫_𝒮 φ dσ_H / |S^{2n−1}|` for `φ = f(u)`), the radial Jacobi form is nonnegative:
`(2n−2) ∫ cos^{2n−2}u f² ≤ ∫ cos^{2n}u f'²`. Equality holds for `f = tan u` (the speed of the
vertical translation), which is not `C¹` on `ℝ`; see `radial_stability_aux` for the proof. -/
theorem radial_stability {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hvol : ∫ u in (-(π / 2))..(π / 2), cos u ^ (2 * n) * f u = 0) :
    (2 * (n : ℝ) - 2) * ∫ u in (-(π / 2))..(π / 2), cos u ^ (2 * n - 2) * f u ^ 2 ≤
      ∫ u in (-(π / 2))..(π / 2), cos u ^ (2 * n) * deriv f u ^ 2 := by
  have e : 2 * n = (2 * n - 2) + 2 := by omega
  have h := radial_stability_aux (2 * n - 2) (by omega) hf (by rw [← e]; exact hvol)
  rw [← e] at h
  have hc : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rwa [hc] at h

/-! ### Sanity checks -/

lemma integral_cos_pow_pos (k : ℕ) : 0 < ∫ u in (-(π / 2))..(π / 2), cos u ^ k := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_cos.pow k).intervalIntegrable _ _) (fun u hu => pow_pos (cos_pos_of_mem_Ioo hu) k)
    (by linarith [pi_pos])

/-- **Sanity check: the volume constraint is needed** in `radial_stability`: for `f = 1` (the
speed of the dilation-like constant mode, `∫ cos^{2n} f ≠ 0`) the inequality fails. -/
theorem radial_stability_fails_without_constraint {n : ℕ} (hn : 2 ≤ n) :
    ¬ ((2 * (n : ℝ) - 2) * ∫ u in (-(π / 2))..(π / 2), cos u ^ (2 * n - 2) * (fun _ => (1 : ℝ)) u ^ 2 ≤
      ∫ u in (-(π / 2))..(π / 2), cos u ^ (2 * n) * deriv (fun _ => (1 : ℝ)) u ^ 2) := by
  simp only [one_pow, mul_one, deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, intervalIntegral.integral_zero, not_le]
  have h := integral_cos_pow_pos (2 * n - 2)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) < 2 * (n : ℝ) - 2 := by linarith
  positivity

/-- An odd continuous function has zero integral over `[−π/2, π/2]`. -/
lemma integral_odd_eq_zero {g : ℝ → ℝ} (hg : ∀ u, g (-u) = -g u) :
    ∫ u in (-(π / 2))..(π / 2), g u = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -(π / 2)) (b := π / 2) g
  simp only [neg_neg, hg, intervalIntegral.integral_neg] at h
  linarith

/-- **Non-vacuity of `radial_stability`**: its hypotheses hold for `f = sin` (odd, so the volume
constraint holds). -/
theorem radial_stability_hyps_sin (n : ℕ) :
    ContDiff ℝ 1 sin ∧ ∫ u in (-(π / 2))..(π / 2), cos u ^ (2 * n) * sin u = 0 :=
  ⟨contDiff_sin, integral_odd_eq_zero fun u => by rw [cos_neg, sin_neg]; ring⟩

/-- **Sanity check: the mean condition is needed** in `zonal_poincare` (`F = 1`). -/
theorem zonal_poincare_fails_without_mean (k : ℕ) :
    ¬ (((k : ℝ) + 1) * ∫ u in (-(π / 2))..(π / 2), cos u ^ k * (fun _ => (1 : ℝ)) u ^ 2 ≤
      ∫ u in (-(π / 2))..(π / 2), cos u ^ k * deriv (fun _ => (1 : ℝ)) u ^ 2) := by
  simp only [one_pow, mul_one, deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, intervalIntegral.integral_zero, not_le]
  have h := integral_cos_pow_pos k
  positivity

end PansuC2.Radial
