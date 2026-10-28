/-
The inverse Gauss map of the unit Pansu surface (the inverse Gauss map of the Pansu sphere, the inverse Gauss map of the Pansu sphere).

A unit vector `N ∈ 𝕊^{2n}` is a pair `(N_H, N_T) ∈ V × ℝ` with `|N_H|² + N_T² = 1` (frame
coordinates). The Gauss map of `𝒮` on the chart is `(u,ζ) ↦ Nm u ζ` (CKL-RIG Proposition 2.1).
-/
module

public import PansuC2.Frames

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- the inverse Gauss map of the Pansu sphere: `𝒢⁻¹(N) = (|N_H| N_H + N_T J N_H, ½(arcsin N_T + N_T |N_H|))`. -/
def IG (N : V × ℝ) : Heis V :=
  ⟨((‖N.1‖ : ℝ) : ℂ) • N.1 + ((N.2 : ℝ) : ℂ) • (I • N.1),
    (Real.arcsin N.2 + N.2 * ‖N.1‖) / 2⟩

/-- On the chart: `𝒢⁻¹(N(ι(u,ζ))) = ι(u,ζ)`. -/
theorem IG_Nm {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) : IG (Nm u ζ) = ι u ζ := by
  have hNH := norm_Nm_H hu hζ
  have hu' := abs_lt.mp hu
  ext
  · simp only [IG, hNH, ι]
    simp only [Nm, nuH, smul_smul, ← add_smul]
    congr 1
    apply Complex.ext <;> trig_simp <;> ring_nf <;> try nlinarith [Real.sin_sq_add_cos_sq u]
  · simp only [IG, hNH, ι]
    rw [show (Nm u ζ).2 = Real.sin u from rfl, Real.arcsin_sin hu'.1.le hu'.2.le, tP_eq]

/-- The tilt and the meridian of a normal with `N_H ≠ 0`: `u = arcsin N_T`, `ζ = e^{2iu} ν_H`. -/
def tiltOf (N : V × ℝ) : ℝ := Real.arcsin N.2
def zetaOf (N : V × ℝ) : V := (eJ (2 * tiltOf N) / (‖N.1‖ : ℂ)) • N.1

lemma cos_tiltOf {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) : Real.cos (tiltOf N) = ‖N.1‖ := by
  rw [tiltOf, Real.cos_arcsin, show 1 - N.2 ^ 2 = ‖N.1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]

lemma abs_tiltOf {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) :
    |tiltOf N| < Real.pi / 2 := by
  have hc : 0 < Real.cos (tiltOf N) := by rw [cos_tiltOf hN]; exact norm_pos_iff.mpr h0
  rw [abs_lt]
  have h1 := Real.neg_pi_div_two_le_arcsin N.2
  have h2 := Real.arcsin_le_pi_div_two N.2
  constructor
  · rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [tiltOf, ← h] at hc; simp at hc
  · rcases h2.lt_or_eq with h | h
    · exact h
    · exfalso; rw [tiltOf, h] at hc; simp at hc

lemma norm_zetaOf {N : V × ℝ} (h0 : N.1 ≠ 0) : ‖zetaOf N‖ = 1 := by
  have : ‖N.1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  rw [zetaOf, norm_smul, norm_div, norm_eJ, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  field_simp

/-- Surjectivity of the Gauss map off the poles: every unit `N` with `N_H ≠ 0` is the normal of
`𝒮` at `ι(arcsin N_T, e^{2iu} N_H/|N_H|)`. -/
theorem Nm_tiltOf {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) :
    Nm (tiltOf N) (zetaOf N) = N := by
  have hn : (‖N.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  ext
  · simp only [Nm, nuH, zetaOf, smul_smul, cos_tiltOf hN]
    conv_rhs => rw [← one_smul ℂ N.1]
    congr 1
    field_simp
    rw [mul_comm, ← eJ_add]; simp [eJ_zero]
  · simp only [Nm, tiltOf]
    exact Real.sin_arcsin (by nlinarith [norm_nonneg N.1]) (by nlinarith [norm_nonneg N.1])

/-- Injectivity of the Gauss map on the chart. -/
theorem Nm_injective {u u' : ℝ} (hu : |u| < Real.pi / 2) (hu' : |u'| < Real.pi / 2) {ζ ζ' : V}
    (h : Nm u ζ = Nm u' ζ') : u = u' ∧ ζ = ζ' := by
  have h2 := congrArg Prod.snd h
  simp only [Nm] at h2
  have hu1 := abs_lt.mp hu; have hu1' := abs_lt.mp hu'
  have : u = u' := by
    have := congrArg Real.arcsin h2
    rwa [Real.arcsin_sin hu1.1.le hu1.2.le, Real.arcsin_sin hu1'.1.le hu1'.2.le] at this
  subst this
  refine ⟨rfl, ?_⟩
  have h1 := congrArg Prod.fst h
  simp only [Nm, nuH, smul_smul] at h1
  have hne : (Real.cos u : ℂ) * eJ (-(2 * u)) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (cos_pos_of_abs_lt hu).ne'
    · intro h0; have := congrArg norm h0; simp [norm_eJ] at this
  exact smul_right_injective V hne h1

/-- the inverse Gauss map of the Pansu sphere: for every unit `N` with `N_H ≠ 0` there is exactly one chart point with
normal `N`, and it is `𝒢⁻¹(N)`. -/
theorem inverse_gauss {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) :
    (∃ u ζ, |u| < Real.pi / 2 ∧ ‖ζ‖ = 1 ∧ Nm u ζ = N ∧ ι u ζ = IG N) ∧
    ∀ u ζ u' ζ', |u| < Real.pi / 2 → ‖ζ‖ = 1 → |u'| < Real.pi / 2 → ‖ζ'‖ = 1 →
      Nm u ζ = N → Nm u' ζ' = N → ι u ζ = ι u' ζ' := by
  refine ⟨⟨tiltOf N, zetaOf N, abs_tiltOf hN h0, norm_zetaOf h0, Nm_tiltOf hN h0, ?_⟩, ?_⟩
  · rw [← IG_Nm (abs_tiltOf hN h0) (norm_zetaOf h0), Nm_tiltOf hN h0]
  · intro u ζ u' ζ' hu _ hu' _ h1 h2
    obtain ⟨rfl, rfl⟩ := Nm_injective hu hu' (h1.trans h2.symm)
    rfl

/-- the inverse Gauss map of the Pansu sphere: at `N = ±T` the formula gives the poles `(0, ±π/4)`. -/
lemma IG_poles : IG ((0 : V), (1 : ℝ)) = ⟨0, Real.pi / 4⟩ ∧
    IG ((0 : V), (-1 : ℝ)) = ⟨0, -(Real.pi / 4)⟩ := by
  constructor <;> ext <;> simp [IG] <;> ring

/-- the inverse Gauss map of the Pansu sphere, tilt form: `𝒢⁻¹(N) = (cos u e^{uJ} ν_H, t_𝒫(u))`, `u = arcsin N_T`,
`ν_H = N_H/|N_H|`. -/
theorem IG_tilt {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) :
    IG N = ⟨((Real.cos (tiltOf N) : ℂ) * eJ (tiltOf N)) • ((1 / (‖N.1‖ : ℂ)) • N.1),
      tP (tiltOf N)⟩ := by
  have hn : (‖N.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  have hs : Real.sin (tiltOf N) = N.2 :=
    Real.sin_arcsin (by nlinarith [norm_nonneg N.1]) (by nlinarith [norm_nonneg N.1])
  ext
  · have hc := cos_tiltOf hN
    set t := tiltOf N
    simp only [IG, smul_smul, ← add_smul]
    congr 1
    rw [← hc, ← hs]
    have hc0 : (Real.cos t : ℂ) ≠ 0 := by rw [hc]; exact hn
    rw [mul_comm ((Real.cos t : ℂ)) (eJ t), mul_assoc, mul_one_div_cancel hc0, mul_one]
    apply Complex.ext <;> simp [eJ, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · have hc := cos_tiltOf hN
    simp only [tiltOf] at hs hc
    simp only [IG, tP_eq, tiltOf, hs, hc]

end PansuC2
