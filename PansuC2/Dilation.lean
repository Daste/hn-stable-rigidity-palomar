/-
Dilations on the model (the dilation field D, F(α) = 1 + α arctan α, CKL-JS (5.6),
the derivatives of F) and the model Jacobi computation (CKL-RIG §4.1, CKL-JS (3.4), `LF = −2n`).
-/
module

public import PansuC2.Gauss

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- F(α) = 1 + α arctan α: the dilation profile `F(α) = 1 + α arctan α`. -/
def Fp (α : ℝ) : ℝ := 1 + α * Real.arctan α

/-- `dF/dα = arctan α + α/(1+α²)`. -/
def dFp (α : ℝ) : ℝ := Real.arctan α + α / (1 + α ^ 2)

/-- `d²F/dα² = 2/(1+α²)²`. -/
def d2Fp (α : ℝ) : ℝ := 2 / (1 + α ^ 2) ^ 2

lemma one_add_sq_pos (α : ℝ) : 0 < 1 + α ^ 2 := by positivity

lemma hasDerivAt_Fp (α : ℝ) : HasDerivAt Fp (dFp α) α := by
  have := ((hasDerivAt_id α).mul (Real.hasDerivAt_arctan α)).const_add 1
  refine HasDerivAt.congr_deriv this ?_
  simp [dFp] <;> field_simp <;> ring

lemma hasDerivAt_dFp (α : ℝ) : HasDerivAt dFp (d2Fp α) α := by
  have h1 := Real.hasDerivAt_arctan α
  have h2 : HasDerivAt (fun α : ℝ => α / (1 + α ^ 2)) ((1 * (1 + α ^ 2) - α * (2 * α)) / (1 + α ^ 2) ^ 2) α := by
    have hd : HasDerivAt (fun α : ℝ => 1 + α ^ 2) (2 * α) α := by
      have := ((hasDerivAt_id α).pow 2).const_add 1
      refine HasDerivAt.congr_deriv this ?_; simp
    exact (hasDerivAt_id α).div hd (one_add_sq_pos α).ne'
  refine HasDerivAt.congr_deriv (h1.add h2) ?_
  have := one_add_sq_pos α
  simp only [d2Fp]; field_simp; ring

lemma one_add_tan_sq {u : ℝ} (hu : |u| < Real.pi / 2) : 1 + Real.tan u ^ 2 = 1 / Real.cos u ^ 2 := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  rw [Real.tan_eq_sin_div_cos]; field_simp; linarith [Real.sin_sq_add_cos_sq u]

lemma arctan_tan' {u : ℝ} (hu : |u| < Real.pi / 2) : Real.arctan (Real.tan u) = u := by
  have := abs_lt.mp hu; exact Real.arctan_tan this.1 this.2

/-- F(α) = 1 + α arctan α: `F = 1 + u tan u` when `α = tan u`. -/
lemma Fp_tan {u : ℝ} (hu : |u| < Real.pi / 2) : Fp (Real.tan u) = 1 + u * Real.tan u := by
  rw [Fp, arctan_tan' hu]; ring

/-- the derivatives of F. -/
theorem F_derivatives {u : ℝ} (hu : |u| < Real.pi / 2) :
    dFp (Real.tan u) = u + Real.sin u * Real.cos u ∧ dFp (Real.tan u) = 2 * tP u ∧
    d2Fp (Real.tan u) = 2 * Real.cos u ^ 4 ∧
    Fp (Real.tan u) - Real.tan u * dFp (Real.tan u) = Real.cos u ^ 2 := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  have h1 : dFp (Real.tan u) = u + Real.sin u * Real.cos u := by
    rw [dFp, arctan_tan' hu, one_add_tan_sq hu, Real.tan_eq_sin_div_cos]; field_simp
  refine ⟨h1, by rw [h1, tP_eq]; ring, ?_, ?_⟩
  · rw [d2Fp, one_add_tan_sq hu]; field_simp
  · rw [Fp, dFp, arctan_tan' hu, one_add_tan_sq hu, Real.tan_eq_sin_div_cos]
    field_simp; linear_combination (-(Real.cos u)) * Real.sin_sq_add_cos_sq u

/-- `du/dα = cos² u` (proof of CKL-JS (5.6)): the derivative of `arctan` at `α = tan u`. -/
lemma dudα {u : ℝ} (hu : |u| < Real.pi / 2) :
    HasDerivAt Real.arctan (Real.cos u ^ 2) (Real.tan u) := by
  have := Real.hasDerivAt_arctan (Real.tan u)
  rw [one_add_tan_sq hu] at this; simpa using this

/-- CKL-JS (5.6): the physical speed of `Dil` on `𝒮` is `⟨Dil, N⟩ = cos u + u sin u`. -/
theorem physical_speed_model {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    g1pair (ι u ζ) (Nm u ζ) (Dil (ι u ζ)) = Real.cos u + u * Real.sin u := by
  have h : g1pair (ι u ζ) (Nm u ζ) (Dil (ι u ζ)) = rip (Nm u ζ).1 (ι u ζ).z + (Nm u ζ).2 * (2 * tP u) := by
    have := congrArg Prod.snd (frame_Dil (ι u ζ))
    simp only [frame] at this
    unfold g1pair; rw [this]; rfl
  rw [h]
  simp only [Nm, nuH, ι, smul_smul, rip_smul_smul_unit hζ, tP_eq]
  trig_simp
  linear_combination (Real.cos u + 2 * Real.cos u ^ 3) * Real.sin_sq_add_cos_sq u

/-- CKL-JS (5.6): the normalized speed of `Dil` on `𝒮` is `φ_Dil = F(α)`. -/
theorem normalized_speed_model {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    g1pair (ι u ζ) (Nm u ζ) (Dil (ι u ζ)) / ‖(Nm u ζ).1‖ = Fp ((Nm u ζ).2 / ‖(Nm u ζ).1‖) := by
  rw [alpha_model hu hζ, physical_speed_model hu hζ, norm_Nm_H hu hζ, Fp_tan hu,
    Real.tan_eq_sin_div_cos]
  have hc := (cos_pos_of_abs_lt hu).ne'
  field_simp

/-- CKL-JS (5.6): the physical speed is bounded, with minimum `1` at `u = 0`. -/
theorem physical_speed_bounds {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    1 ≤ Real.cos u + u * Real.sin u ∧ Real.cos u + u * Real.sin u ≤ 1 + Real.pi / 2 := by
  -- `f(u) = cos u + u sin u` is even and increasing on `[0, π/2]` (`f' = u cos u`)
  have hd : ∀ x, HasDerivAt (fun u => Real.cos u + u * Real.sin u) (x * Real.cos x) x := by
    intro x
    have := (Real.hasDerivAt_cos x).add ((hasDerivAt_id x).mul (Real.hasDerivAt_sin x))
    refine HasDerivAt.congr_deriv this ?_; simp <;> ring
  have mono : MonotoneOn (fun u => Real.cos u + u * Real.sin u) (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact continuousOn_of_forall_continuousAt fun x _ => (hd x).continuousAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      exact mul_nonneg hx.1.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩)
  have even : Real.cos u + u * Real.sin u = Real.cos |u| + |u| * Real.sin |u| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg, Real.sin_neg]; ring
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have ha : |u| ∈ Set.Icc 0 (Real.pi / 2) := ⟨abs_nonneg u, hu⟩
  have h1 : (Real.pi / 2) ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  have lo := mono h0 ha (abs_nonneg u)
  have up := mono ha h1 hu
  simp only [Real.cos_zero, Real.sin_zero, zero_mul, add_zero, Real.cos_pi_div_two,
    Real.sin_pi_div_two, mul_one, zero_add] at lo up
  rw [even]
  constructor <;> linarith [Real.pi_pos]

/-! ### The model Jacobi computation (CKL-RIG §4.1, CKL-JS (3.4)) -/

/-- `Zα = −sec² u` on `𝒮`: `Z` is the chart direction `(a,w) = (−1,0)` and `α = tan u`. -/
lemma Zalpha_model {u : ℝ} (hu : |u| < Real.pi / 2) :
    HasDerivAt (fun s : ℝ => Real.tan (u + s * (-1))) (-(1 / Real.cos u ^ 2)) 0 := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  have ht : HasDerivAt Real.tan (1 / Real.cos u ^ 2) (u + 0 * (-1)) := by
    simpa using Real.hasDerivAt_tan (x := u) hc
  have hl : HasDerivAt (fun s : ℝ => u + s * (-1)) (-1) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (-1 : ℝ)).const_add u
    simpa using this
  have := ht.comp (0 : ℝ) hl
  refine HasDerivAt.congr_deriv this ?_
  ring

/-- CKL-JS (3.4): with `|𝔖|² = 2n+2` and `Zα = −sec²u`,
`q_Σ = |𝔖|² + 4Zα + 2(n+1)α² = (2n−2) sec² u`. -/
theorem model_potential (n : ℕ) {u : ℝ} (hu : |u| < Real.pi / 2) :
    (2 * n + 2 : ℝ) + 4 * (-(1 / Real.cos u ^ 2)) + 2 * (n + 1) * Real.tan u ^ 2 =
      (2 * n - 2) / Real.cos u ^ 2 := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  rw [Real.tan_eq_sin_div_cos]; field_simp
  linear_combination (2 * (n:ℝ) + 2) * Real.sin_sq_add_cos_sq u

/-- The horizontal Laplacian of a function of `u` alone on `𝒮`, from the density `cos^{2n} u` of
`σ_H` (CKL-JS Corollary 3.2) and `|∇^H_Σ u| = 1`: `cos^{−2n}(cos^{2n} f')' = f'' − 2n tan u f'`. -/
theorem radial_laplacian (n : ℕ) {u : ℝ} (hu : |u| < Real.pi / 2) {f1 f2 : ℝ}
    {g : ℝ → ℝ} (hg : HasDerivAt g f2 u) (hg1 : g u = f1) :
    HasDerivAt (fun v => Real.cos v ^ (2 * n) * g v)
      (Real.cos u ^ (2 * n) * (f2 - 2 * n * Real.tan u * f1)) u := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  have h := ((Real.hasDerivAt_cos u).pow (2 * n)).mul hg
  refine HasDerivAt.congr_deriv h ?_
  simp only [Pi.pow_apply]
  rw [hg1, Real.tan_eq_sin_div_cos]
  rcases n with _ | n
  · simp
  · have e : Real.cos u ^ (2 * (n + 1)) = Real.cos u ^ (2 * (n + 1) - 1) * Real.cos u := by
      rw [← pow_succ]; congr 1
    rw [e]; field_simp; push_cast; ring

/-- `F(u) = 1 + u tan u` has `∂_u F = tan u + u sec² u` ... -/
lemma hasDerivAt_F_u {u : ℝ} (hu : |u| < Real.pi / 2) :
    HasDerivAt (fun v => 1 + v * Real.tan v) (Real.tan u + u / Real.cos u ^ 2) u := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  have := ((hasDerivAt_id u).mul (Real.hasDerivAt_tan hc)).const_add 1
  refine HasDerivAt.congr_deriv this ?_
  simp; ring

/-- ... and `∂²_u F = 2 sec² u F` (CKL-JS (3.4)). -/
lemma hasDerivAt_dF_u {u : ℝ} (hu : |u| < Real.pi / 2) :
    HasDerivAt (fun v => Real.tan v + v / Real.cos v ^ 2)
      (2 / Real.cos u ^ 2 * (1 + u * Real.tan u)) u := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  have hc2 : HasDerivAt (fun v => Real.cos v ^ 2) (2 * Real.cos u * (-Real.sin u)) u := by
    refine HasDerivAt.congr_deriv ((Real.hasDerivAt_cos u).pow 2) ?_; simp
  have := (Real.hasDerivAt_tan hc).add ((hasDerivAt_id u).div hc2 (pow_ne_zero 2 hc))
  refine HasDerivAt.congr_deriv this ?_
  rw [Real.tan_eq_sin_div_cos]; simp; field_simp; ring

/-- CKL-JS (3.4): `LF = −∂²_uF + 2n tan u ∂_uF − (2n−2) sec² u F = −2n` on `𝒮`. -/
theorem LF_model (n : ℕ) {u : ℝ} (hu : |u| < Real.pi / 2) :
    -(2 / Real.cos u ^ 2 * (1 + u * Real.tan u)) + 2 * n * Real.tan u * (Real.tan u + u / Real.cos u ^ 2)
      - (2 * n - 2) / Real.cos u ^ 2 * (1 + u * Real.tan u) = -(2 * n) := by
  have hc := (cos_pos_of_abs_lt hu).ne'
  rw [Real.tan_eq_sin_div_cos]; field_simp
  linear_combination (n:ℝ) * Real.cos u * Real.sin_sq_add_cos_sq u

end PansuC2
