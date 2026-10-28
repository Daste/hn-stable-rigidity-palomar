/-
The unit Pansu bubble and surface; the meridian chart (the unit Pansu ball, the parametrization Ψ(u,ζ) of CKL-JS §3.3, CKL-RIG Proposition 2.1 and CKL-JS Corollary 3.2).
-/
module

public import PansuC2.Heisenberg

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ### Trigonometric helpers -/

/-- simp set for complex expressions in `cos u`, `sin u`, `eJ θ`. -/
macro "trig_simp" : tactic => `(tactic| simp [← Complex.ofReal_cos, ← Complex.ofReal_sin,
  ← Complex.ofReal_pow, Real.cos_two_mul, Real.sin_two_mul, Real.cos_neg, Real.sin_neg])

lemma inner_self_unit {ζ : V} (hζ : ‖ζ‖ = 1) : inner ℂ ζ ζ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hζ]; simp

lemma rip_smul_smul_unit {ζ : V} (hζ : ‖ζ‖ = 1) (a b : ℂ) :
    rip (a • ζ) (b • ζ) = ((starRingEnd ℂ) a * b).re := by
  simp only [rip, inner_smul_left, inner_smul_right, inner_self_unit hζ]
  ring_nf

lemma rip_smul_smul (a b : ℂ) (ζ w : V) :
    rip (a • ζ) (b • w) = ((starRingEnd ℂ) a * b * inner ℂ ζ w).re := by
  simp only [rip, inner_smul_left, inner_smul_right]; ring_nf

lemma cos_pos_of_abs_lt {u : ℝ} (hu : |u| < Real.pi / 2) : 0 < Real.cos u := by
  rw [abs_lt] at hu; exact Real.cos_pos_of_mem_Ioo ⟨hu.1, hu.2⟩

/-! ### The model profile -/

/-- The model height function `t_𝒫(u) = u/2 + sin(2u)/4` (before the parametrization Ψ(u,ζ) of CKL-JS §3.3). -/
def tP (u : ℝ) : ℝ := u / 2 + Real.sin (2 * u) / 4

/-- The profile `½(arccos r + r√(1−r²))` of the bubble (the unit Pansu ball). -/
def gprof (r : ℝ) : ℝ := (Real.arccos r + r * Real.sqrt (1 - r ^ 2)) / 2

/-- The unit Pansu bubble `ℬ` (the unit Pansu ball). -/
def bubble : Set (Heis V) := {p | ‖p.z‖ < 1 ∧ |p.t| < gprof ‖p.z‖}

/-- The unit Pansu surface `𝒮`, described explicitly as `{|z| ≤ 1, |t| = g(|z|)}`.
(`𝒮` is defined as `∂ℬ` in CKL-RIG §2.1; see `Boundary.lean` for the identification.) -/
def surf : Set (Heis V) := {p | ‖p.z‖ ≤ 1 ∧ |p.t| = gprof ‖p.z‖}

lemma tP_eq (u : ℝ) : tP u = (u + Real.sin u * Real.cos u) / 2 := by
  unfold tP; rw [Real.sin_two_mul]; ring

lemma tP_neg (u : ℝ) : tP (-u) = - tP u := by
  unfold tP; rw [mul_neg, Real.sin_neg]; ring

lemma tP_arccos {r : ℝ} (h1 : -1 ≤ r) (h2 : r ≤ 1) : tP (Real.arccos r) = gprof r := by
  rw [tP_eq, gprof, Real.sin_arccos, Real.cos_arccos h1 h2]; ring

lemma gprof_zero : gprof 0 = Real.pi / 4 := by
  simp [gprof]; ring

lemma gprof_one : gprof 1 = 0 := by simp [gprof]

lemma gprof_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : 0 < gprof r := by
  unfold gprof
  have : 0 < Real.arccos r := Real.arccos_pos.mpr h1
  have : 0 ≤ r * Real.sqrt (1 - r ^ 2) := mul_nonneg h0 (Real.sqrt_nonneg _)
  linarith

lemma hasDerivAt_tP (u : ℝ) : HasDerivAt tP (Real.cos u ^ 2) u := by
  have h1 : HasDerivAt (fun u : ℝ => Real.sin (2 * u)) (Real.cos (2 * u) * 2) u := by
    refine HasDerivAt.congr_deriv ((Real.hasDerivAt_sin (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)) ?_
    simp
  have h2 := ((hasDerivAt_id u).div_const 2).add (h1.div_const 4)
  refine HasDerivAt.congr_deriv h2 ?_
  rw [Real.cos_two_mul]; simp; ring

lemma tP_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.pi / 2) : 0 ≤ tP u := by
  rw [tP_eq]
  have : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have : 0 ≤ Real.sin u * Real.cos u := by positivity
  linarith

/-- On the chart, `|t_𝒫(u)| = g(cos u)` (after the parametrization Ψ(u,ζ) of CKL-JS §3.3: "since `|z| = cos u` and
`t_𝒫(arccos r) = ½(arccos r + r√(1−r²))`"). -/
lemma abs_tP {u : ℝ} (hu : |u| ≤ Real.pi / 2) : |tP u| = gprof (Real.cos u) := by
  rcases le_total 0 u with h | h
  · have hu' : u ≤ Real.pi / 2 := by rw [abs_of_nonneg h] at hu; exact hu
    rw [abs_of_nonneg (tP_nonneg h hu'), ← tP_arccos (by linarith [Real.neg_one_le_cos u])
      (Real.cos_le_one u), Real.arccos_cos h (by linarith [Real.pi_pos])]
  · have hu' : -u ≤ Real.pi / 2 := by rw [abs_of_nonpos h] at hu; exact hu
    have := tP_nonneg (neg_nonneg.mpr h) hu'
    rw [tP_neg] at this
    rw [abs_of_nonpos (by linarith), ← Real.cos_neg u, ← tP_arccos (by linarith [Real.neg_one_le_cos (-u)])
      (Real.cos_le_one _), Real.arccos_cos (neg_nonneg.mpr h) (by linarith [Real.pi_pos]), tP_neg]

/-- `t_𝒫` is strictly increasing on `[-π/2, π/2]` (after the parametrization Ψ(u,ζ) of CKL-JS §3.3). -/
lemma tP_strictMonoOn : StrictMonoOn tP (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (fun u => (hasDerivAt_tP u).continuousAt) |> fun h =>
      continuousOn_of_forall_continuousAt (fun u _ => h u)
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_tP u).deriv]
    have := Real.cos_pos_of_mem_Ioo hu
    positivity

/-! ### The meridian chart -/

/-- The meridian chart `ι(u,ζ) = (cos u e^{-iu} ζ, t_𝒫(u))` (the parametrization Ψ(u,ζ) of CKL-JS §3.3). -/
def ι (u : ℝ) (ζ : V) : Heis V := ⟨((Real.cos u : ℂ) * eJ (-u)) • ζ, tP u⟩

/-- The second expression in the parametrization Ψ(u,ζ) of CKL-JS §3.3: `cos u e^{-iu} = ½(1 + e^{-2iu})`. -/
lemma chart_coeff (u : ℝ) : (Real.cos u : ℂ) * eJ (-u) = (1 + eJ (-(2 * u))) / 2 := by
  apply Complex.ext <;> trig_simp <;> ring

lemma norm_chart_coeff (u : ℝ) : ‖(Real.cos u : ℂ) * eJ (-u)‖ = |Real.cos u| := by
  rw [norm_mul, norm_eJ, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma norm_ι_z {u : ℝ} (hu : |u| ≤ Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    ‖(ι u ζ).z‖ = Real.cos u := by
  have hc : 0 ≤ Real.cos u := by
    rw [abs_le] at hu; exact Real.cos_nonneg_of_mem_Icc ⟨hu.1, hu.2⟩
  simp only [ι]
  rw [norm_smul, norm_chart_coeff, hζ, mul_one, abs_of_nonneg hc]

/-- `ι` maps into the unit Pansu surface. -/
lemma ι_mem_surf {u : ℝ} (hu : |u| ≤ Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) : ι u ζ ∈ surf := by
  refine ⟨?_, ?_⟩
  · rw [norm_ι_z hu hζ]; exact Real.cos_le_one u
  · rw [norm_ι_z hu hζ]; exact abs_tP hu

/-- `u > 0` is the upper cap. -/
lemma ι_t_pos {u : ℝ} (h0 : 0 < u) (h1 : u ≤ Real.pi / 2) {ζ : V} : 0 < (ι u ζ).t := by
  simp only [ι]; rw [tP_eq]
  have : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos])
  have : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have : 0 ≤ Real.sin u * Real.cos u := by positivity
  linarith

/-- The meridians end at the poles `(0, ±π/4)`. -/
lemma ι_pi_div_two (ζ : V) : ι (Real.pi / 2) ζ = ⟨0, Real.pi / 4⟩ := by
  ext
  · simp [ι]
  · simp only [ι, tP]; rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]; ring

lemma ι_neg_pi_div_two (ζ : V) : ι (-(Real.pi / 2)) ζ = ⟨0, -(Real.pi / 4)⟩ := by
  ext
  · simp [ι]
  · simp only [ι, tP]
    rw [show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi]; ring

/-- `ι` is injective on `(-π/2, π/2) × 𝕊^{2n-1}` (after the parametrization Ψ(u,ζ) of CKL-JS §3.3). -/
lemma ι_injective {u u' : ℝ} (hu : |u| < Real.pi / 2) (hu' : |u'| < Real.pi / 2) {ζ ζ' : V}
    (h : ι u ζ = ι u' ζ') : u = u' ∧ ζ = ζ' := by
  have ht := congrArg Heis.t h
  simp only [ι] at ht
  rw [abs_lt] at hu hu'
  have huu : u = u' := tP_strictMonoOn.injOn ⟨hu.1.le, hu.2.le⟩ ⟨hu'.1.le, hu'.2.le⟩ ht
  subst huu
  refine ⟨rfl, ?_⟩
  have hz := congrArg Heis.z h
  simp only [ι] at hz
  have hne : (Real.cos u : ℂ) * eJ (-u) ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_chart_coeff, norm_zero, abs_eq_zero] at this
    exact (Real.cos_pos_of_mem_Ioo ⟨hu.1, hu.2⟩).ne' this
  exact smul_right_injective V hne hz

/-- Every point of `𝒮` other than the poles lies on exactly one meridian: existence
(after the parametrization Ψ(u,ζ) of CKL-JS §3.3). -/
lemma surf_eq_ι {p : Heis V} (hp : p ∈ surf) (hz : p.z ≠ 0) :
    ∃ u ζ, |u| < Real.pi / 2 ∧ ‖ζ‖ = 1 ∧ ι u ζ = p := by
  obtain ⟨h1, h2⟩ := hp
  set r := ‖p.z‖ with hr
  have r0 : 0 < r := norm_pos_iff.mpr hz
  set u0 := Real.arccos r
  have hu0 : 0 ≤ u0 := Real.arccos_nonneg r
  have hu0' : u0 < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr r0
  have hcos : Real.cos u0 = r := Real.cos_arccos (by linarith) h1
  -- choose the sign of `u` from the sign of `t`
  obtain ⟨u, hu, hcu, htu⟩ : ∃ u, |u| < Real.pi / 2 ∧ Real.cos u = r ∧ tP u = p.t := by
    rcases le_total 0 p.t with ht | ht
    · refine ⟨u0, by rw [abs_of_nonneg hu0]; exact hu0', hcos, ?_⟩
      rw [abs_of_nonneg ht] at h2; rw [h2, ← hcos]
      rw [← abs_tP (by rw [abs_of_nonneg hu0]; linarith), abs_of_nonneg (tP_nonneg hu0 hu0'.le)]
    · refine ⟨-u0, by rw [abs_neg, abs_of_nonneg hu0]; exact hu0', by rw [Real.cos_neg, hcos], ?_⟩
      rw [abs_of_nonpos ht] at h2
      rw [tP_neg, ← abs_of_nonneg (tP_nonneg hu0 hu0'.le), abs_tP (by rw [abs_of_nonneg hu0]; linarith),
        hcos, ← h2]; ring
  have hc : (Real.cos u : ℂ) ≠ 0 := by rw [hcu]; exact_mod_cast r0.ne'
  refine ⟨u, (eJ u / (Real.cos u : ℂ)) • p.z, hu, ?_, ?_⟩
  · rw [norm_smul, norm_div, norm_eJ, Complex.norm_real, Real.norm_eq_abs, hcu, abs_of_pos r0, ← hr]
    field_simp
  · ext
    · simp only [ι, smul_smul]
      have : (Real.cos u : ℂ) * eJ (-u) * (eJ u / (Real.cos u : ℂ)) = 1 := by
        rw [eJ_neg]; field_simp; rw [mul_comm]; exact eJ_mul_conj u
      rw [this, one_smul]
    · simp [ι, htu]

/-- The poles: the points of `𝒮` with `z = 0` are `(0, ±π/4)`. -/
lemma surf_poles {p : Heis V} (hp : p ∈ surf) (hz : p.z = 0) :
    p.t = Real.pi / 4 ∨ p.t = -(Real.pi / 4) := by
  obtain ⟨_, h2⟩ := hp
  rw [hz, norm_zero, gprof_zero] at h2
  rcases abs_eq (by positivity) |>.mp h2 with h | h
  · exact Or.inl h
  · exact Or.inr h

/-! ### CKL-RIG Proposition 2.1: meridians are horizontal curves of unit speed -/

/-- The coordinate velocity of the meridian, `∂_u ι = (−i e^{−2iu} ζ, cos² u)`. -/
def dιu (u : ℝ) (ζ : V) : V × ℝ := ((-I * eJ (-(2 * u))) • ζ, Real.cos u ^ 2)

lemma hasDerivAt_chart_coeff (u : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.cos u : ℂ) * eJ (-u)) (-I * eJ (-(2 * u))) u := by
  have e : (fun u : ℝ => (Real.cos u : ℂ) * eJ (-u)) =
      fun u : ℝ => ((Real.cos u ^ 2 : ℝ) : ℂ) + ((-(Real.sin u * Real.cos u) : ℝ) : ℂ) * I := by
    funext u; apply Complex.ext <;> trig_simp <;> ring
  rw [e]
  have h1 : HasDerivAt (fun u : ℝ => Real.cos u ^ 2) (2 * Real.cos u * (-Real.sin u)) u := by
    refine HasDerivAt.congr_deriv ((Real.hasDerivAt_cos u).pow 2) ?_
    simp
  have h2 : HasDerivAt (fun u : ℝ => -(Real.sin u * Real.cos u))
      (-(Real.cos u * Real.cos u + Real.sin u * (-Real.sin u))) u :=
    ((Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u)).neg
  have := h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)
  refine HasDerivAt.congr_deriv this ?_
  apply Complex.ext <;> trig_simp <;> ring_nf <;>
    nlinarith [Real.sin_sq_add_cos_sq u]

/-- CKL-RIG Proposition 2.1: `∂_u ι` is the derivative of the meridian. -/
lemma hasDerivAt_ι (u : ℝ) (ζ : V) :
    HasDerivAt (fun u => toProd (ι u ζ)) (dιu u ζ) u := by
  simp only [toProd, ι, dιu]
  exact ((hasDerivAt_chart_coeff u).smul_const ζ).prodMk (hasDerivAt_tP u)

/-- CKL-RIG Proposition 2.1: meridians have unit speed. -/
lemma norm_dιu {ζ : V} (hζ : ‖ζ‖ = 1) (u : ℝ) : ‖(dιu u ζ).1‖ = 1 := by
  simp [dιu, norm_smul, norm_eJ, hζ]

/-- CKL-RIG Proposition 2.1: meridians are horizontal (`Θ(∂_u ι) = 0`). -/
lemma Θ_dιu {ζ : V} (hζ : ‖ζ‖ = 1) (u : ℝ) : Θ (ι u ζ) (dιu u ζ) = 0 := by
  simp only [Θ, ι, dιu, smul_smul]
  rw [rip_smul_smul_unit hζ]
  trig_simp
  ring_nf
  nlinarith [Real.sin_sq_add_cos_sq u]

/-! ### CKL-RIG Proposition 2.1: the normal -/

/-- The horizontal normal `ν_H = e^{−2iu} ζ`. -/
def nuH (u : ℝ) (ζ : V) : V := eJ (-(2 * u)) • ζ

/-- `Z = J ν_H`. -/
def Zm (u : ℝ) (ζ : V) : V := I • nuH u ζ

/-- The normal `N = cos u ν_H + sin u T` in frame coordinates `(N_H, N_T)`. -/
def Nm (u : ℝ) (ζ : V) : V × ℝ := ((Real.cos u : ℂ) • nuH u ζ, Real.sin u)

/-- Coordinate derivative of the chart in a sphere direction `w` (extension of `ι` off the sphere,
which is linear in `ζ`): `dι(w) = (cos u e^{−iu} w, 0)`. -/
def dιw (u : ℝ) (w : V) : V × ℝ := (((Real.cos u : ℂ) * eJ (-u)) • w, 0)

lemma hasDerivAt_ι_sphere (u : ℝ) (ζ w : V) :
    HasDerivAt (fun s : ℝ => toProd (ι u (ζ + s • w))) (dιw u w) 0 := by
  simp only [toProd, ι, dιw]
  refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
  have : (fun s : ℝ => ((Real.cos u : ℂ) * eJ (-u)) • (ζ + s • w)) =
      fun s : ℝ => ((Real.cos u : ℂ) * eJ (-u)) • ζ + s • (((Real.cos u : ℂ) * eJ (-u)) • w) := by
    funext s; rw [smul_add, smul_comm]
  rw [this]
  have := ((hasDerivAt_id (0 : ℝ)).smul_const (((Real.cos u : ℂ) * eJ (-u)) • w)).const_add
    (((Real.cos u : ℂ) * eJ (-u)) • ζ)
  simpa using this

lemma norm_nuH {ζ : V} (hζ : ‖ζ‖ = 1) (u : ℝ) : ‖nuH u ζ‖ = 1 := by
  rw [nuH, norm_eJ_smul, hζ]

lemma norm_Zm {ζ : V} (hζ : ‖ζ‖ = 1) (u : ℝ) : ‖Zm u ζ‖ = 1 := by
  rw [Zm, norm_smul, norm_I, one_mul, norm_nuH hζ]

/-- `N` is a unit vector. -/
lemma Nm_unit {ζ : V} (hζ : ‖ζ‖ = 1) (u : ℝ) : ‖(Nm u ζ).1‖ ^ 2 + (Nm u ζ).2 ^ 2 = 1 := by
  simp only [Nm]
  rw [norm_smul, norm_nuH hζ, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
  exact Real.cos_sq_add_sin_sq u

lemma norm_Nm_H {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    ‖(Nm u ζ).1‖ = Real.cos u := by
  simp only [Nm]
  rw [norm_smul, norm_nuH hζ, Complex.norm_real, Real.norm_eq_abs, mul_one,
    abs_of_pos (cos_pos_of_abs_lt hu)]

/-- CKL-RIG Proposition 2.1: `N ⊥ ∂_u ι`. -/
lemma Nm_perp_dιu {ζ : V} (hζ : ‖ζ‖ = 1) (u : ℝ) : g1pair (ι u ζ) (Nm u ζ) (dιu u ζ) = 0 := by
  unfold g1pair
  rw [Θ_dιu hζ, mul_zero, add_zero]
  simp only [Nm, nuH, dιu, smul_smul]
  rw [rip_smul_smul_unit hζ]
  trig_simp; ring

/-- CKL-RIG Proposition 2.1: `⟨N, dι(w)⟩ = cos³u ⟨ζ, w⟩` (proof of CKL-RIG Proposition 2.1). -/
lemma Nm_pair_dιw (u : ℝ) (ζ w : V) :
    g1pair (ι u ζ) (Nm u ζ) (dιw u w) = Real.cos u ^ 3 * rip ζ w := by
  simp only [g1pair, Θ, Nm, nuH, dιw, ι, smul_smul, rip_smul_smul]
  unfold rip
  set c := inner ℂ ζ w
  trig_simp
  linear_combination (c.im * Real.cos u ^ 2 * Real.sin u + 2 * Real.cos u ^ 3 * c.re) *
    Real.sin_sq_add_cos_sq u

/-- CKL-RIG Proposition 2.1: `N` is orthogonal to the tangent vectors `dι(w)`, `w ∈ T_ζ 𝕊^{2n−1}`. -/
lemma Nm_perp_dιw (u : ℝ) {ζ w : V} (hw : rip ζ w = 0) : g1pair (ι u ζ) (Nm u ζ) (dιw u w) = 0 := by
  rw [Nm_pair_dιw, hw, mul_zero]

/-- CKL-RIG Proposition 2.1: `Z = J ν_H = −∂_u ι`. -/
lemma Zm_eq_neg_dιu (u : ℝ) (ζ : V) : Zm u ζ = -(dιu u ζ).1 := by
  simp only [Zm, nuH, dιu, smul_smul, ← neg_smul]; ring_nf

/-- CKL-RIG Proposition 2.1: `α = N_T/|N_H| = tan u`. -/
lemma alpha_model {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    (Nm u ζ).2 / ‖(Nm u ζ).1‖ = Real.tan u := by
  rw [norm_Nm_H hu hζ, Real.tan_eq_sin_div_cos]; rfl

/-- CKL-RIG Proposition 2.1: `N_H ≠ 0` on the chart, so the poles are the only possible characteristic points. -/
lemma Nm_H_ne_zero {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) : (Nm u ζ).1 ≠ 0 := by
  intro h; have := norm_Nm_H hu hζ; rw [h, norm_zero] at this
  exact (cos_pos_of_abs_lt hu).ne this

/-- CKL-RIG Proposition 2.1, orientation: at `u = 0` the normal is `ζ = z/|z|` (in coordinates too), and
moving from `ι(0,ζ)` along it leaves the closed bubble while moving against it enters `ℬ`. -/
lemma Nm_zero_outward {ζ : V} (hζ : ‖ζ‖ = 1) :
    ι 0 ζ = (⟨ζ, 0⟩ : Heis V) ∧ ofFrame (ι 0 ζ) (Nm 0 ζ) = (ζ, 0) ∧
    (∀ s : ℝ, 0 < s → (⟨(1 + s : ℝ) • ζ, 0⟩ : Heis V) ∉ bubble ∪ surf) ∧
    (∀ s : ℝ, 0 < s → s < 1 → (⟨(1 - s : ℝ) • ζ, 0⟩ : Heis V) ∈ bubble) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [ι, eJ_zero, tP]
  · simp [ofFrame, ι, Nm, nuH, eJ_zero, tP, rip_I_self]
  · intro s hs h
    have hn : ‖(1 + s : ℝ) • ζ‖ = 1 + s := by
      rw [norm_smul, hζ, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rcases h with h | h
    · have := h.1; rw [hn] at this; linarith
    · have := h.1; rw [hn] at this; linarith
  · intro s hs hs1
    have hn : ‖(1 - s : ℝ) • ζ‖ = 1 - s := by
      rw [norm_smul, hζ, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    refine ⟨by rw [hn]; linarith, ?_⟩
    simp only [abs_zero]; rw [hn]; exact gprof_pos (by linarith) (by linarith)

end PansuC2
