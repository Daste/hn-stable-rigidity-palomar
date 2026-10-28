/-
T2, step R1: **slice decomposition of the Jacobi form of the unit Pansu sphere** and the reduction
of the stability inequality to the radial inequality (R3) and the CR Poincaré inequality (R2).

In the coordinates `(u, ζ) ∈ I × S^{2n−1}`, `I = (−π/2, π/2)`, of the regular part of the unit
Pansu sphere (CKL-JS Corollary 3.2, `dσ_H = cos^{2n}u du dω`), the Jacobi form is
(CKL-JS (3.6))
`Q(φ) = ∫_I ∫_S [cos^{2n}u (∂_uφ)² + cos^{2n−2}u (|∇_bφ|² − (2n−2)φ²)] dω du`
and the volume constraint is `∫_I ∫_S cos^{2n}u φ dω du = 0` (`∫ φ dσ_H = 0`).

* `slice_decomposition`: with the slice mean `φ₀(u) = ⨍_S φ(u,·)` and `φ_⊥ = φ − φ₀`,
  `Q(φ) = |S| Q_rad(φ₀) + Q(φ_⊥)`, `Q_rad(f) = ∫_I cos^{2n}f'² − (2n−2)cos^{2n−2}f²`;
* `volModel_eq`: the constraint only involves `φ₀`: `∫∫cos^{2n}φ = |S| ∫_I cos^{2n}φ₀`;
* `model_stability`: if the CR Poincaré inequality holds (`CRPoincareIneq`, step R2), then
  `Q(φ) ≥ 0` for every `φ ∈ C¹(ℝ × V)` satisfying the volume constraint (`n ≥ 2`).

`φ` is a function of `(u, ζ) ∈ ℝ × V` (jointly `C¹`); only its values for `ζ` on the unit sphere
enter, through `∂_uφ` and the tangential gradient `∇_b` (`CR.horGrad`).
-/
module

public import PansuC2.T2.CRSphere
public import PansuC2.T2.Radial

@[expose] public section

open Set Function Metric MeasureTheory Measure Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section

namespace PansuC2.Slice

open PansuC2.CR

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-! ### Definitions -/

/-- `∂_uφ(u, ζ)`. -/
def dU (φ : ℝ → V → ℝ) (u : ℝ) (ζ : V) : ℝ := deriv (fun t => φ t ζ) u

/-- The integrand of the Jacobi form CKL-JS (3.6) of the unit Pansu sphere in `(u, ζ)`:
`cos^{2n}u (∂_uφ)² + cos^{2n−2}u (|∇_bφ|² − (2n−2)φ²)`. -/
def jacobiDensity (n : ℕ) (φ : ℝ → V → ℝ) (u : ℝ) (ζ : V) : ℝ :=
  cos u ^ (2 * n) * dU φ u ζ ^ 2 +
    cos u ^ (2 * n - 2) * (‖horGrad (φ u) ζ‖ ^ 2 - (2 * (n : ℝ) - 2) * φ u ζ ^ 2)

/-- **The Jacobi form of the unit Pansu sphere** in the coordinates `(u, ζ) ∈ I × S^{2n−1}`
(CKL-JS (3.6), `n = dim_ℂ V`, round measure `dω = μ.toSphere`):
`Q(φ) = ∫_I ∫_S [cos^{2n}u (∂_uφ)² + cos^{2n−2}u (|∇_bφ|² − (2n−2)φ²)] dω du`. -/
def Qmodel (φ : ℝ → V → ℝ) : ℝ :=
  ∫ u in -(π / 2)..(π / 2), ∫ ζ : sphere (0 : V) 1,
    jacobiDensity (Module.finrank ℂ V) φ u ζ ∂μ.toSphere

/-- The volume functional `∫_𝒮 φ dσ_H = ∫_I ∫_S cos^{2n}u φ dω du`. -/
def volModel (φ : ℝ → V → ℝ) : ℝ :=
  ∫ u in -(π / 2)..(π / 2), ∫ ζ : sphere (0 : V) 1,
    cos u ^ (2 * Module.finrank ℂ V) * φ u ζ ∂μ.toSphere

/-- The slice mean `φ₀(u) = ⨍_S φ(u, ·) dω`. -/
def sliceMean (φ : ℝ → V → ℝ) (u : ℝ) : ℝ :=
  (μ.toSphere.real univ)⁻¹ * ∫ ζ : sphere (0 : V) 1, φ u ζ ∂μ.toSphere

/-- The radial Jacobi form `Q_rad(f) = ∫_I cos^{2n}f'² − (2n−2) cos^{2n−2} f²`. -/
def Qrad (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ u in -(π / 2)..(π / 2),
    (cos u ^ (2 * n) * deriv f u ^ 2 - (2 * (n : ℝ) - 2) * cos u ^ (2 * n - 2) * f u ^ 2)

/-! ### Regularity -/

section Regularity

variable {φ : ℝ → V → ℝ}

omit [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
lemma hasDerivAt_dU (hφ : ContDiff ℝ 1 (uncurry φ)) (u : ℝ) (ζ : V) :
    HasDerivAt (fun t => φ t ζ) (fderiv ℝ (uncurry φ) (u, ζ) (1, 0)) u := by
  have h1 : HasFDerivAt (uncurry φ) (fderiv ℝ (uncurry φ) (u, ζ)) ((fun t : ℝ => (t, ζ)) u) :=
    (hφ.differentiable one_ne_zero _).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (t, ζ)) (1, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u ζ)
  exact h1.comp_hasDerivAt (f := fun t : ℝ => (t, ζ)) u h2

omit [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
lemma dU_eq (hφ : ContDiff ℝ 1 (uncurry φ)) (u : ℝ) (ζ : V) :
    dU φ u ζ = fderiv ℝ (uncurry φ) (u, ζ) (1, 0) :=
  (hasDerivAt_dU hφ u ζ).deriv

omit [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_dU (hφ : ContDiff ℝ 1 (uncurry φ)) :
    Continuous fun p : ℝ × V => dU φ p.1 p.2 := by
  simp_rw [dU_eq hφ]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
lemma hasFDerivAt_slice (hφ : ContDiff ℝ 1 (uncurry φ)) (u : ℝ) (ζ : V) :
    HasFDerivAt (φ u) ((fderiv ℝ (uncurry φ) (u, ζ)).comp (ContinuousLinearMap.inr ℝ ℝ V)) ζ := by
  have h1 : HasFDerivAt (uncurry φ) (fderiv ℝ (uncurry φ) (u, ζ)) ((fun w : V => (u, w)) ζ) :=
    (hφ.differentiable one_ne_zero _).hasFDerivAt
  have h2 : HasFDerivAt (fun w : V => (u, w)) (ContinuousLinearMap.inr ℝ ℝ V) ζ :=
    (hasFDerivAt_const u ζ).prodMk (hasFDerivAt_id ζ)
  exact h1.comp (f := fun w : V => (u, w)) ζ h2

lemma continuous_gradient_slice (hφ : ContDiff ℝ 1 (uncurry φ)) :
    Continuous fun p : ℝ × V => gradient (φ p.1) p.2 := by
  have : (fun p : ℝ × V => gradient (φ p.1) p.2) = fun p =>
      (InnerProductSpace.toDual ℝ V).symm
        ((fderiv ℝ (uncurry φ) p).comp (ContinuousLinearMap.inr ℝ ℝ V)) := by
    funext p
    rw [gradient, (hasFDerivAt_slice hφ p.1 p.2).fderiv]
  rw [this]
  exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp
    ((hφ.continuous_fderiv one_ne_zero).clm_comp continuous_const)

lemma continuous_horGrad_slice (hφ : ContDiff ℝ 1 (uncurry φ)) :
    Continuous fun p : ℝ × V => horGrad (φ p.1) p.2 := by
  have hg := continuous_gradient_slice hφ
  have hI : Continuous fun p : ℝ × V => (Complex.I • p.2 : V) :=
    continuous_snd.const_smul Complex.I
  simp only [horGrad]
  exact (hg.sub ((hg.inner (𝕜 := ℝ) continuous_snd).smul continuous_snd)).sub
    ((hg.inner (𝕜 := ℝ) hI).smul hI)

lemma continuous_jacobiDensity (n : ℕ) (hφ : ContDiff ℝ 1 (uncurry φ)) :
    Continuous fun p : ℝ × V => jacobiDensity n φ p.1 p.2 := by
  unfold jacobiDensity
  have hc : Continuous fun p : ℝ × V => cos p.1 := continuous_cos.comp continuous_fst
  exact ((hc.pow _).mul ((continuous_dU hφ).pow 2)).add ((hc.pow _).mul
    (((continuous_horGrad_slice hφ).norm.pow 2).sub (continuous_const.mul
      (hφ.continuous.pow 2))))

end Regularity

/-! ### Integrals over the sphere -/

section SphereIntegral

lemma integrable_sphere {g : sphere (0 : V) 1 → ℝ} (hg : Continuous g) :
    Integrable g μ.toSphere :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma continuous_sphere_integral {F : ℝ → V → ℝ} (hF : Continuous fun p : ℝ × V => F p.1 p.2) :
    Continuous fun u => ∫ ζ : sphere (0 : V) 1, F u ζ ∂μ.toSphere := by
  have hF' : Continuous (uncurry fun (u : ℝ) (ζ : sphere (0 : V) 1) => F u ζ) :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := μ.toSphere) hF' isCompact_univ
  simpa only [Measure.restrict_univ] using h

/-- Differentiation under the sphere integral. -/
lemma hasDerivAt_sphere_integral {φ : ℝ → V → ℝ} (hφ : ContDiff ℝ 1 (uncurry φ)) (u₀ : ℝ) :
    HasDerivAt (fun u => ∫ ζ : sphere (0 : V) 1, φ u ζ ∂μ.toSphere)
      (∫ ζ : sphere (0 : V) 1, dU φ u₀ ζ ∂μ.toSphere) u₀ := by
  have hK : IsCompact (closedBall u₀ 1 ×ˢ (sphere (0 : V) 1)) :=
    (isCompact_closedBall u₀ 1).prod (isCompact_sphere 0 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_dU hφ).continuousOn
  have hcont : ∀ u, Continuous fun ζ : sphere (0 : V) 1 => φ u ζ := fun u =>
    hφ.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have hdcont : ∀ u, Continuous fun ζ : sphere (0 : V) 1 => dU φ u ζ := fun u =>
    (continuous_dU hφ).comp (continuous_const.prodMk continuous_subtype_val)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.toSphere)
    (F := fun u (ζ : sphere (0 : V) 1) => φ u ζ) (F' := fun u (ζ : sphere (0 : V) 1) => dU φ u ζ)
    (bound := fun _ => C) (closedBall_mem_nhds u₀ one_pos)
    (Eventually.of_forall fun u => (hcont u).aestronglyMeasurable)
    (integrable_sphere μ (hcont u₀)) (hdcont u₀).aestronglyMeasurable
    (Eventually.of_forall fun ζ u hu => hC (u, ζ) ⟨hu, ζ.2⟩) (integrable_const C)
    (Eventually.of_forall fun ζ u _ => ?_)).2
  rw [dU_eq hφ]
  exact hasDerivAt_dU hφ u ζ

end SphereIntegral

/-! ### The slice decomposition -/

section Decomposition

variable [Nontrivial V]

omit [FiniteDimensional ℂ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
lemma sphere_real_pos [FiniteDimensional ℂ V] [BorelSpace V] [μ.IsAddHaarMeasure] :
    0 < μ.toSphere.real univ := by
  have hne : (univ : Set (sphere (0 : V) 1)).Nonempty := by
    obtain ⟨x, hx⟩ := exists_norm_eq V (zero_le_one (α := ℝ))
    exact ⟨⟨x, by simpa using hx⟩, trivial⟩
  rw [measureReal_def]
  exact ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ hne) (measure_ne_top _ _)

variable {φ : ℝ → V → ℝ}

lemma hasDerivAt_sliceMean (hφ : ContDiff ℝ 1 (uncurry φ)) (u : ℝ) :
    HasDerivAt (sliceMean μ φ) ((μ.toSphere.real univ)⁻¹ *
      ∫ ζ : sphere (0 : V) 1, dU φ u ζ ∂μ.toSphere) u :=
  (hasDerivAt_sphere_integral μ hφ u).const_mul _

lemma deriv_sliceMean (hφ : ContDiff ℝ 1 (uncurry φ)) (u : ℝ) :
    deriv (sliceMean μ φ) u = (μ.toSphere.real univ)⁻¹ *
      ∫ ζ : sphere (0 : V) 1, dU φ u ζ ∂μ.toSphere :=
  (hasDerivAt_sliceMean μ hφ u).deriv

lemma contDiff_sliceMean (hφ : ContDiff ℝ 1 (uncurry φ)) : ContDiff ℝ 1 (sliceMean μ φ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_sliceMean μ hφ u).differentiableAt, ?_⟩
  have : deriv (sliceMean μ φ) = fun u => (μ.toSphere.real univ)⁻¹ *
      ∫ ζ : sphere (0 : V) 1, dU φ u ζ ∂μ.toSphere := funext (deriv_sliceMean μ hφ)
  rw [this]
  exact continuous_const.mul (continuous_sphere_integral μ (continuous_dU hφ))

/-- The slice-mean-free part `φ_⊥ = φ − φ₀`. -/
def perp (φ : ℝ → V → ℝ) (u : ℝ) (ζ : V) : ℝ := φ u ζ - sliceMean μ φ u

lemma contDiff_perp (hφ : ContDiff ℝ 1 (uncurry φ)) : ContDiff ℝ 1 (uncurry (perp μ φ)) :=
  hφ.sub ((contDiff_sliceMean μ hφ).comp contDiff_fst)

lemma dU_perp (hφ : ContDiff ℝ 1 (uncurry φ)) (u : ℝ) (ζ : V) :
    dU (perp μ φ) u ζ = dU φ u ζ - deriv (sliceMean μ φ) u := by
  have h : HasDerivAt (fun t => perp μ φ t ζ) _ u :=
    (hasDerivAt_dU hφ u ζ).sub (hasDerivAt_sliceMean μ hφ u)
  rw [dU, h.deriv, dU_eq hφ, deriv_sliceMean μ hφ]

omit [Nontrivial V] [MeasurableSpace V] [BorelSpace V] in
lemma horGrad_sub_const (f : V → ℝ) (a : ℝ) (ζ : V) :
    horGrad (fun w => f w - a) ζ = horGrad f ζ := by
  simp only [horGrad, gradient, fderiv_sub_const]

lemma horGrad_perp (u : ℝ) (ζ : V) : horGrad (perp μ φ u) ζ = horGrad (φ u) ζ :=
  horGrad_sub_const (φ u) _ ζ

lemma integral_perp (hφ : ContDiff ℝ 1 (uncurry φ)) (u : ℝ) :
    ∫ ζ : sphere (0 : V) 1, perp μ φ u ζ ∂μ.toSphere = 0 := by
  have hc : μ.toSphere.real univ ≠ 0 := (sphere_real_pos μ).ne'
  have i1 : Integrable (fun ζ : sphere (0 : V) 1 => φ u ζ) μ.toSphere :=
    integrable_sphere μ (hφ.continuous.comp (continuous_const.prodMk continuous_subtype_val))
  have h := integral_sub i1 (integrable_const (μ := μ.toSphere) (sliceMean μ φ u))
  simp only [perp]
  rw [h, integral_const, smul_eq_mul, sliceMean]
  field_simp
  ring

lemma integral_dU_perp (hφ : ContDiff ℝ 1 (uncurry φ)) (u : ℝ) :
    ∫ ζ : sphere (0 : V) 1, dU (perp μ φ) u ζ ∂μ.toSphere = 0 := by
  have hc : μ.toSphere.real univ ≠ 0 := (sphere_real_pos μ).ne'
  have i1 : Integrable (fun ζ : sphere (0 : V) 1 => dU φ u ζ) μ.toSphere :=
    integrable_sphere μ ((continuous_dU hφ).comp (continuous_const.prodMk continuous_subtype_val))
  have h := integral_sub i1 (integrable_const (μ := μ.toSphere) (deriv (sliceMean μ φ) u))
  simp_rw [dU_perp μ hφ]
  rw [h, integral_const, smul_eq_mul, deriv_sliceMean μ hφ]
  field_simp
  ring

/-- The pointwise splitting of the Jacobi density. -/
lemma jacobiDensity_split (hφ : ContDiff ℝ 1 (uncurry φ)) (n : ℕ) (u : ℝ) (ζ : V) :
    jacobiDensity n φ u ζ = jacobiDensity n (perp μ φ) u ζ +
      (cos u ^ (2 * n) * deriv (sliceMean μ φ) u ^ 2 -
        (2 * (n : ℝ) - 2) * cos u ^ (2 * n - 2) * sliceMean μ φ u ^ 2) +
      2 * cos u ^ (2 * n) * deriv (sliceMean μ φ) u * dU (perp μ φ) u ζ -
      2 * (2 * (n : ℝ) - 2) * cos u ^ (2 * n - 2) * sliceMean μ φ u * perp μ φ u ζ := by
  have h1 : dU φ u ζ = dU (perp μ φ) u ζ + deriv (sliceMean μ φ) u := by
    rw [dU_perp μ hφ]; ring
  have h2 : φ u ζ = perp μ φ u ζ + sliceMean μ φ u := by simp [perp]
  simp only [jacobiDensity, horGrad_perp]
  rw [h1, h2]
  ring

lemma inner_split (hφ : ContDiff ℝ 1 (uncurry φ)) (n : ℕ) (u : ℝ) :
    ∫ ζ : sphere (0 : V) 1, jacobiDensity n φ u ζ ∂μ.toSphere =
      μ.toSphere.real univ * (cos u ^ (2 * n) * deriv (sliceMean μ φ) u ^ 2 -
        (2 * (n : ℝ) - 2) * cos u ^ (2 * n - 2) * sliceMean μ φ u ^ 2) +
      ∫ ζ : sphere (0 : V) 1, jacobiDensity n (perp μ φ) u ζ ∂μ.toSphere := by
  have hp := contDiff_perp μ hφ
  have hs : Continuous fun ζ : sphere (0 : V) 1 => ((ζ : V)) := continuous_subtype_val
  have i1 : Integrable (fun ζ : sphere (0 : V) 1 => jacobiDensity n (perp μ φ) u ζ) μ.toSphere :=
    integrable_sphere μ ((continuous_jacobiDensity n hp).comp (continuous_const.prodMk hs))
  have i3 : Integrable (fun ζ : sphere (0 : V) 1 => dU (perp μ φ) u ζ) μ.toSphere :=
    integrable_sphere μ ((continuous_dU hp).comp (continuous_const.prodMk hs))
  have i4 : Integrable (fun ζ : sphere (0 : V) 1 => perp μ φ u ζ) μ.toSphere :=
    integrable_sphere μ (hp.continuous.comp (continuous_const.prodMk hs))
  simp_rw [jacobiDensity_split μ hφ n u]
  set K := cos u ^ (2 * n) * deriv (sliceMean μ φ) u ^ 2 -
    (2 * (n : ℝ) - 2) * cos u ^ (2 * n - 2) * sliceMean μ φ u ^ 2
  set k₁ := 2 * cos u ^ (2 * n) * deriv (sliceMean μ φ) u
  set k₂ := 2 * (2 * (n : ℝ) - 2) * cos u ^ (2 * n - 2) * sliceMean μ φ u
  have j1 : Integrable (fun ζ : sphere (0 : V) 1 => jacobiDensity n (perp μ φ) u ζ + K)
      μ.toSphere := i1.add (integrable_const _)
  have j2 : Integrable (fun ζ : sphere (0 : V) 1 => k₁ * dU (perp μ φ) u ζ) μ.toSphere :=
    i3.const_mul _
  have j3 : Integrable (fun ζ : sphere (0 : V) 1 => k₂ * perp μ φ u ζ) μ.toSphere :=
    i4.const_mul _
  have j12 : Integrable (fun ζ : sphere (0 : V) 1 => jacobiDensity n (perp μ φ) u ζ + K +
      k₁ * dU (perp μ φ) u ζ) μ.toSphere := j1.add j2
  have e1 := integral_sub j12 j3
  have e2 := integral_add j1 j2
  have e3 := integral_add i1 (integrable_const (μ := μ.toSphere) K)
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_dU_perp μ hφ,
    integral_perp μ hφ, integral_const, smul_eq_mul]
  ring

/-- **Slice decomposition** (T2 step R1): `Q(φ) = |S| Q_rad(φ₀) + Q(φ_⊥)` for `φ ∈ C¹(ℝ × V)`,
`φ₀ = ⨍_S φ(u,·)` the slice mean and `φ_⊥ = φ − φ₀` (cross terms vanish since `φ_⊥` and `∂_uφ_⊥`
have mean zero on every slice and `∇_bφ₀ = 0`). -/
theorem slice_decomposition (hφ : ContDiff ℝ 1 (uncurry φ)) :
    Qmodel μ φ = μ.toSphere.real univ * Qrad (Module.finrank ℂ V) (sliceMean μ φ) +
      Qmodel μ (perp μ φ) := by
  have hm := contDiff_sliceMean μ hφ
  have hrad : Continuous fun u => cos u ^ (2 * Module.finrank ℂ V) *
      deriv (sliceMean μ φ) u ^ 2 -
      (2 * (Module.finrank ℂ V : ℝ) - 2) * cos u ^ (2 * Module.finrank ℂ V - 2) *
        sliceMean μ φ u ^ 2 :=
    ((continuous_cos.pow _).mul ((hm.continuous_deriv le_rfl).pow 2)).sub
      ((continuous_const.mul (continuous_cos.pow _)).mul (hm.continuous.pow 2))
  have hperp : Continuous fun u => ∫ ζ : sphere (0 : V) 1,
      jacobiDensity (Module.finrank ℂ V) (perp μ φ) u ζ ∂μ.toSphere :=
    continuous_sphere_integral μ (continuous_jacobiDensity _ (contDiff_perp μ hφ))
  unfold Qmodel Qrad
  simp_rw [inner_split μ hφ (Module.finrank ℂ V)]
  have hrad' : Continuous fun u => μ.toSphere.real univ * (cos u ^ (2 * Module.finrank ℂ V) *
      deriv (sliceMean μ φ) u ^ 2 - (2 * (Module.finrank ℂ V : ℝ) - 2) *
        cos u ^ (2 * Module.finrank ℂ V - 2) * sliceMean μ φ u ^ 2) := continuous_const.mul hrad
  rw [intervalIntegral.integral_add (hrad'.intervalIntegrable _ _)
    (hperp.intervalIntegrable _ _), intervalIntegral.integral_const_mul]

/-- The volume constraint only involves the slice mean: `∫∫ cos^{2n}φ = |S| ∫_I cos^{2n} φ₀`. -/
theorem volModel_eq (φ : ℝ → V → ℝ) :
    volModel μ φ = μ.toSphere.real univ *
      ∫ u in -(π / 2)..(π / 2), cos u ^ (2 * Module.finrank ℂ V) * sliceMean μ φ u := by
  have hc : μ.toSphere.real univ ≠ 0 := (sphere_real_pos μ).ne'
  rw [← intervalIntegral.integral_const_mul]
  unfold volModel sliceMean
  congr 1
  funext u
  rw [integral_const_mul]
  field_simp

end Decomposition

/-! ### Reduction of the stability inequality -/

/-- **Stability inequality of the unit Pansu sphere in `(u, ζ)` coordinates, from the CR Poincaré
inequality** (CKL-JS Corollary 1.4 for `φ ∈ C¹(ℝ × V)`, `n ≥ 2`): if the CR Poincaré
inequality holds on `S^{2n−1}` (step R2), then `Q(φ) ≥ 0` whenever `∫ φ dσ_H = 0`. The slice mean is
handled by the radial inequality `Radial.radial_stability` (R3), the slice-mean-free part by the
CR Poincaré inequality on every slice (`Q(φ_⊥) ≥ ∫∫ cos^{2n}(∂_uφ_⊥)² ≥ 0`). -/
theorem model_stability (hCR : CRPoincareIneq V μ) (hn : 2 ≤ Module.finrank ℂ V)
    {φ : ℝ → V → ℝ} (hφ : ContDiff ℝ 1 (uncurry φ)) (hvol : volModel μ φ = 0) :
    0 ≤ Qmodel μ φ := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ V)
  have hc := sphere_real_pos μ
  rw [slice_decomposition μ hφ]
  refine add_nonneg (mul_nonneg hc.le ?_) ?_
  · -- the radial part
    have hm := contDiff_sliceMean μ hφ
    have hv : ∫ u in -(π / 2)..(π / 2), cos u ^ (2 * Module.finrank ℂ V) * sliceMean μ φ u = 0 := by
      rw [volModel_eq μ φ] at hvol
      exact (mul_eq_zero.1 hvol).resolve_left hc.ne'
    have h := Radial.radial_stability hn hm hv
    unfold Qrad
    have i1 : IntervalIntegrable (fun u => cos u ^ (2 * Module.finrank ℂ V) *
        deriv (sliceMean μ φ) u ^ 2) volume (-(π / 2)) (π / 2) :=
      ((continuous_cos.pow _).mul ((hm.continuous_deriv le_rfl).pow 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u => cos u ^ (2 * Module.finrank ℂ V - 2) *
        sliceMean μ φ u ^ 2) volume (-(π / 2)) (π / 2) :=
      ((continuous_cos.pow _).mul (hm.continuous.pow 2)).intervalIntegrable _ _
    simp_rw [mul_assoc (2 * (Module.finrank ℂ V : ℝ) - 2)]
    have e := intervalIntegral.integral_sub i1 (i2.const_mul (2 * (Module.finrank ℂ V : ℝ) - 2))
    rw [e, intervalIntegral.integral_const_mul]
    linarith
  · -- the slice-mean-free part, slice by slice
    unfold Qmodel
    refine intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun u hu => ?_
    have hcos : 0 ≤ cos u := cos_nonneg_of_mem_Icc hu
    have hp := contDiff_perp μ hφ
    have hs : Continuous fun ζ : sphere (0 : V) 1 => ((ζ : V)) := continuous_subtype_val
    have hslice : ContDiff ℝ 1 (perp μ φ u) :=
      hp.comp (contDiff_const.prodMk contDiff_id)
    have hCRu := hCR (perp μ φ u) hslice (integral_perp μ hφ u)
    have i1 : Integrable (fun ζ : sphere (0 : V) 1 => dU (perp μ φ) u ζ ^ 2) μ.toSphere :=
      integrable_sphere μ (((continuous_dU hp).comp (continuous_const.prodMk hs)).pow 2)
    have i2 : Integrable (fun ζ : sphere (0 : V) 1 => ‖horGrad (perp μ φ u) ζ‖ ^ 2) μ.toSphere :=
      integrable_sphere μ (((continuous_horGrad_slice hp).comp
        (continuous_const.prodMk hs)).norm.pow 2)
    have i3 : Integrable (fun ζ : sphere (0 : V) 1 => perp μ φ u ζ ^ 2) μ.toSphere :=
      integrable_sphere μ ((hp.continuous.comp (continuous_const.prodMk hs)).pow 2)
    simp only [jacobiDensity]
    have j3 : Integrable (fun ζ : sphere (0 : V) 1 => (2 * (Module.finrank ℂ V : ℝ) - 2) *
        perp μ φ u ζ ^ 2) μ.toSphere := i3.const_mul _
    have j2 : Integrable (fun ζ : sphere (0 : V) 1 => ‖horGrad (perp μ φ u) ζ‖ ^ 2 -
        (2 * (Module.finrank ℂ V : ℝ) - 2) * perp μ φ u ζ ^ 2) μ.toSphere := i2.sub j3
    have e1 := integral_add (i1.const_mul (cos u ^ (2 * Module.finrank ℂ V)))
      (j2.const_mul (cos u ^ (2 * Module.finrank ℂ V - 2)))
    rw [e1, integral_const_mul, integral_const_mul, integral_sub i2 j3, integral_const_mul]
    have h0 : 0 ≤ ∫ ζ : sphere (0 : V) 1, dU (perp μ φ) u ζ ^ 2 ∂μ.toSphere :=
      integral_nonneg fun ζ => sq_nonneg _
    exact add_nonneg (mul_nonneg (pow_nonneg hcos _) h0)
      (mul_nonneg (pow_nonneg hcos _) (by linarith))

/-! ### Sanity checks -/

/-- **Sanity check: the volume constraint is needed** in `model_stability`: `Q(1) < 0` (the
constant normal speed, i.e. the dilation direction to leading order, `∫ 1 dσ_H ≠ 0`). -/
theorem Qmodel_one_neg (hn : 2 ≤ Module.finrank ℂ V) : Qmodel μ (fun _ _ => (1 : ℝ)) < 0 := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ V)
  have hc := sphere_real_pos μ
  have hd : ∀ u (ζ : V), dU (fun _ _ => (1 : ℝ)) u ζ = 0 := fun u ζ => by simp [dU]
  have hg : ∀ (ζ : V), horGrad (fun _ : V => (1 : ℝ)) ζ = 0 := fun ζ => by
    simp [horGrad, gradient]
  have hn' : (0 : ℝ) < 2 * (Module.finrank ℂ V : ℝ) - 2 := by
    have : (2 : ℝ) ≤ Module.finrank ℂ V := by exact_mod_cast hn
    linarith
  unfold Qmodel jacobiDensity
  simp only [hd, hg, norm_zero, one_pow, mul_one, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero]
  simp only [integral_const, smul_eq_mul]
  have h := Radial.integral_cos_pow_pos (2 * Module.finrank ℂ V - 2)
  have : ∫ u in -(π / 2)..(π / 2), μ.toSphere.real univ *
      (cos u ^ (2 * Module.finrank ℂ V - 2) * (0 - (2 * (Module.finrank ℂ V : ℝ) - 2))) =
      -(μ.toSphere.real univ * (2 * (Module.finrank ℂ V : ℝ) - 2)) *
        ∫ u in -(π / 2)..(π / 2), cos u ^ (2 * Module.finrank ℂ V - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext u; ring
  rw [this]
  have : 0 < μ.toSphere.real univ * (2 * (Module.finrank ℂ V : ℝ) - 2) := mul_pos hc hn'
  nlinarith

/-- **Non-vacuity of `model_stability`**: `φ(u, ζ) = sin u` is `C¹` and satisfies the volume
constraint. -/
theorem model_stability_hyps_sin :
    ContDiff ℝ 1 (uncurry fun (u : ℝ) (_ : V) => Real.sin u) ∧
      volModel μ (fun u (_ : V) => Real.sin u) = 0 := by
  refine ⟨contDiff_sin.comp contDiff_fst, ?_⟩
  unfold volModel
  simp only [integral_const, smul_eq_mul]
  refine Radial.integral_odd_eq_zero fun u => ?_
  rw [cos_neg, sin_neg]; ring

end PansuC2.Slice
