/-
T2, step R2 (infrastructure): **integration by parts on the unit sphere for rotation fields**.

For a finite-dimensional real inner product space `E` with an additive Haar measure `μ` and the
induced sphere measure `ω = μ.toSphere` (Mathlib's polar-coordinate measure on `S = sphere 0 1`):

* `integral_polar_mul`: the polar product formula
  `∫_E g(x/‖x‖) χ(‖x‖) dμ = (∫_S g dω) · ∫_{(0,∞)} χ d(r^{dim−1} dr)`;
* `integral_sphere_rot_eq_zero`: for a skew-adjoint linear map `M` (a rotation field `x ↦ Mx`, tangent
  to the spheres and divergence free) and `f ∈ C¹(E; ℂ)`, `∫_S df(ω)(Mω) dω = 0`;
* `integral_sphere_rot_mul`: hence `∫_S (L_M f) g dω = −∫_S f (L_M g) dω`.

Proof of the middle statement: `F(x) = f(x/‖x‖) χ(‖x‖)` with a bump `χ` supported near `r = 1` is
`C¹` with compact support and `dF(x)(Mx) = (L_M f)(x/‖x‖) χ(‖x‖)`; `∫_E dF(x)(Mx) dμ = 0` by
integration by parts along an orthonormal basis (`⟨e_a, M e_a⟩ = 0`); the polar formula, applied
also to `g = 1`, divides out the radial factor.
-/
module

public import Mathlib

@[expose] public section

open Set Function Metric MeasureTheory Measure Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace PansuC2.Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Polar product formula**: `∫_E g(x/‖x‖) χ(‖x‖) dμ = (∫_S g dω) · ∫_{(0,∞)} χ d(r^{dim−1} dr)`. -/
theorem integral_polar_mul [Nontrivial E] (g : E → ℂ) (χ : ℝ → ℂ) :
    ∫ x, g (‖x‖⁻¹ • x) * χ ‖x‖ ∂μ =
      (∫ ω : sphere (0 : E) 1, g ω ∂μ.toSphere) *
        ∫ r : Ioi (0 : ℝ), χ r ∂(volumeIoiPow (Module.finrank ℝ E - 1)) := by
  calc ∫ x, g (‖x‖⁻¹ • x) * χ ‖x‖ ∂μ
      = ∫ x : ({(0 : E)}ᶜ : Set E), g (‖(x : E)‖⁻¹ • (x : E)) * χ ‖(x : E)‖ ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun x : E => g (‖x‖⁻¹ • x) * χ ‖x‖), restrict_compl_singleton]
    _ = ∫ p, g p.1 * χ p.2 ∂(μ.toSphere.prod (volumeIoiPow (Module.finrank ℝ E - 1))) := by
        simpa using μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _)
          (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => g p.1 * χ p.2)
    _ = _ := integral_prod_mul (fun ω : sphere (0 : E) 1 => g ω) (fun r : Ioi (0 : ℝ) => χ r)

/-! ### The radial bump -/

/-- A smooth bump on `ℝ` with support `(1/2, 3/2)` and value `1` at `1`. -/
def bump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

lemma bump_eq_zero_of_lt {r : ℝ} (hr : r < 1 / 2) : bump r = 0 := by
  have h : r ∉ support (bump : ℝ → ℝ) := by
    rw [bump.support_eq, Real.ball_eq_Ioo]
    simp only [bump, mem_Ioo, not_and, not_lt]
    intro h; linarith
  simpa using h

lemma bump_one : bump (1 : ℝ) = 1 := bump.one_of_mem_closedBall (mem_closedBall_self (by
  simp [bump]))

/-- The cut-off extension `F(x) = f(x/‖x‖) χ(‖x‖)`. -/
def radExt (f : E → ℂ) (x : E) : ℂ := f (‖x‖⁻¹ • x) * (bump ‖x‖ : ℂ)

lemma radExt_eq_zero {f : E → ℂ} {x : E} (hx : ‖x‖ < 1 / 2) : radExt f x = 0 := by
  simp [radExt, bump_eq_zero_of_lt hx]

lemma radExt_eventuallyEq_zero (f : E → ℂ) : radExt f =ᶠ[𝓝 (0 : E)] fun _ => 0 := by
  filter_upwards [ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  exact radExt_eq_zero (by simpa using hx)

lemma contDiff_radExt {f : E → ℂ} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (radExt f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (radExt_eventuallyEq_zero f)
  · have hn : ContDiffAt ℝ 1 (fun y : E => ‖y‖) x := contDiffAt_norm ℝ hx
    have hN : ContDiffAt ℝ 1 (fun y : E => ‖y‖⁻¹ • y) x :=
      (hn.inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id
    have h1 : ContDiffAt ℝ 1 (fun y : E => f (‖y‖⁻¹ • y)) x := hf.contDiffAt.comp x hN
    have h2 : ContDiffAt ℝ 1 (fun y : E => (bump ‖y‖ : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x (bump.contDiff.contDiffAt.comp x hn)
    exact h1.mul h2

lemma hasCompactSupport_radExt (f : E → ℂ) : HasCompactSupport (radExt f) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) fun x hx => ?_
  have h2 : 2 < ‖x‖ := by simpa using hx
  have : bump ‖x‖ = 0 := by
    have h : ‖x‖ ∉ support (bump : ℝ → ℝ) := by
      rw [bump.support_eq, Real.ball_eq_Ioo]
      simp only [bump, mem_Ioo, not_and, not_lt]
      intro _; linarith
    simpa using h
  simp [radExt, this]

/-- A skew-adjoint linear map: `⟪M x, y⟫ = −⟪x, M y⟫`. -/
def IsSkew (M : E →L[ℝ] E) : Prop := ∀ x y, ⟪M x, y⟫ = -⟪x, M y⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma IsSkew.inner_self {M : E →L[ℝ] E} (hM : IsSkew M) (x : E) : ⟪x, M x⟫ = 0 := by
  have h := hM x x
  rw [real_inner_comm] at h
  linarith

/-- The derivative of the cut-off extension along a rotation field. -/
lemma fderiv_radExt_rot {f : E → ℂ} (hf : ContDiff ℝ 1 f) {M : E →L[ℝ] E} (hM : IsSkew M)
    (x : E) :
    fderiv ℝ (radExt f) x (M x) =
      fderiv ℝ f (‖x‖⁻¹ • x) (M (‖x‖⁻¹ • x)) * (bump ‖x‖ : ℂ) := by
  by_cases hx : x = 0
  · subst hx
    rw [(radExt_eventuallyEq_zero f).fderiv_eq]
    simp [bump_eq_zero_of_lt (by norm_num : (0 : ℝ) < 1 / 2)]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hn : HasFDerivAt (fun y : E => ‖y‖) (fderiv ℝ (fun y : E => ‖y‖) x) x :=
    ((contDiffAt_norm ℝ hx).differentiableAt one_ne_zero).hasFDerivAt
  have hnM : fderiv ℝ (fun y : E => ‖y‖) x (M x) = 0 := by
    have h1 := (hn.pow 2).unique (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h2 := congrArg (fun L : E →L[ℝ] ℝ => L (M x)) h1
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
      hM.inner_self] at h2
    have : (2 : ℝ) * ‖x‖ ≠ 0 := mul_ne_zero two_ne_zero hx'
    have h3 : ((2 : ℕ) * ‖x‖ ^ (2 - 1)) * fderiv ℝ (fun y : E => ‖y‖) x (M x) = 0 := by
      simpa using h2
    norm_num at h3
    rcases h3 with h3 | h3
    · exact absurd h3 hx
    · exact h3
  have hinv := (hasDerivAt_inv hx').comp_hasFDerivAt x hn
  have hN : HasFDerivAt (fun y : E => ‖y‖⁻¹ • y) (‖x‖⁻¹ • ContinuousLinearMap.id ℝ E +
      (-(‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun y : E => ‖y‖) x).smulRight x) x :=
    hinv.smul (hasFDerivAt_id x)
  have hfd : HasFDerivAt f (fderiv ℝ f ((fun y : E => ‖y‖⁻¹ • y) x))
      ((fun y : E => ‖y‖⁻¹ • y) x) :=
    (hf.differentiable one_ne_zero _).hasFDerivAt
  have hf' : HasFDerivAt (fun y : E => f (‖y‖⁻¹ • y)) ((fderiv ℝ f (‖x‖⁻¹ • x)).comp
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ E +
        (-(‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun y : E => ‖y‖) x).smulRight x)) x :=
    hfd.comp (f := fun y : E => ‖y‖⁻¹ • y) x hN
  have hbd : HasFDerivAt (bump : ℝ → ℝ) (fderiv ℝ bump ‖x‖) ‖x‖ :=
    ((bump.contDiff (n := 1)).differentiable one_ne_zero ‖x‖).hasFDerivAt
  have hb1 := hbd.comp (f := fun y : E => ‖y‖) x hn
  have hb := (Complex.ofRealCLM.hasFDerivAt).comp (f := fun y : E => bump ‖y‖) x hb1
  have hF : HasFDerivAt (radExt f) _ x := hf'.mul hb
  rw [hF.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [hnM]
  simp [ContinuousLinearMap.smulRight_apply, hnM, map_smul]
  ring

/-- **Ambient divergence theorem for a rotation field**: `∫_E dF(x)(Mx) dμ = 0` for `F ∈ C¹_c`. -/
theorem integral_fderiv_rot_eq_zero {F : E → ℂ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    {M : E →L[ℝ] E} (hM : IsSkew M) : ∫ x, fderiv ℝ F x (M x) ∂μ = 0 := by
  set e := stdOrthonormalBasis ℝ E
  have hsum : ∀ x, fderiv ℝ F x (M x) =
      ∑ a, ((⟪e a, M x⟫ : ℝ) : ℂ) * fderiv ℝ F x (e a) := by
    intro x
    conv_lhs => rw [← e.sum_repr' (M x)]
    simp [_root_.map_sum, map_smul, Complex.real_smul]
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hFc : Continuous F := hF.continuous
  have hdc : ∀ v : E, Continuous fun x => fderiv ℝ F x v := fun v =>
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hterm : ∀ a, Integrable (fun x => ((⟪e a, M x⟫ : ℝ) : ℂ) * fderiv ℝ F x (e a)) μ := by
    intro a
    refine Continuous.integrable_of_hasCompactSupport ?_ ((hc.fderiv_apply (𝕜 := ℝ) (e a)).mul_left)
    exact (Complex.continuous_ofReal.comp (continuous_const.inner M.continuous)).mul (hdc _)
  simp_rw [hsum]
  rw [integral_finset_sum _ fun a _ => hterm a]
  refine Finset.sum_eq_zero fun a _ => ?_
  set ℓ : E →L[ℝ] ℂ := Complex.ofRealCLM.comp ((innerSL ℝ (e a)).comp M)
  have hℓ : ∀ x, ℓ x = ((⟪e a, M x⟫ : ℝ) : ℂ) := fun x => rfl
  have hℓa : ℓ (e a) = 0 := by rw [hℓ, hM.inner_self]; simp
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun x => ℓ x)
    (g := F) (v := e a) ?_ ?_ ?_ (fun x _ => ℓ.differentiableAt) (fun x _ => hFd x)
  · simp only [ContinuousLinearMap.fderiv, hℓa, zero_mul, integral_zero, neg_zero] at h
    exact h
  · simp only [ContinuousLinearMap.fderiv, hℓa, zero_mul]
    exact integrable_zero _ _ _
  · simpa only [hℓ] using hterm a
  · exact Continuous.integrable_of_hasCompactSupport (ℓ.continuous.mul hFc) hc.mul_left

/-- **Integration by parts on the sphere for a rotation field**: for `M` skew-adjoint and
`f ∈ C¹(E; ℂ)`, `∫_S df(ω)(Mω) dω = 0`, `ω = μ.toSphere`. -/
theorem integral_sphere_rot_eq_zero [Nontrivial E] {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    {M : E →L[ℝ] E} (hM : IsSkew M) :
    ∫ ω : sphere (0 : E) 1, fderiv ℝ f ω (M ω) ∂μ.toSphere = 0 := by
  have h0 := integral_fderiv_rot_eq_zero μ (contDiff_radExt hf) (hasCompactSupport_radExt f) hM
  simp_rw [fderiv_radExt_rot hf hM] at h0
  rw [integral_polar_mul μ (fun ω => fderiv ℝ f ω (M ω)) (fun r => (bump r : ℂ))] at h0
  have h1 := integral_polar_mul μ (fun _ => (1 : ℂ)) (fun r => (bump r : ℂ))
  have hpos : 0 < ∫ x, bump ‖x‖ ∂μ := by
    obtain ⟨x₀, hx₀⟩ := exists_norm_eq E (zero_le_one (α := ℝ))
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₀)
      ((bump.contDiff (n := 0)).continuous.comp continuous_norm) ?_ (fun x => bump.nonneg)
      (by simp [hx₀, bump_one])
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) fun x hx => ?_
    have h2 : 2 < ‖x‖ := by simpa using hx
    have h : ‖x‖ ∉ support (bump : ℝ → ℝ) := by
      rw [bump.support_eq, Real.ball_eq_Ioo]
      simp only [bump, mem_Ioo, not_and, not_lt]
      intro _; linarith
    simpa using h
  have hc : (∫ r : Ioi (0 : ℝ), (bump (r : ℝ) : ℂ) ∂(volumeIoiPow (Module.finrank ℝ E - 1))) ≠ 0 := by
    intro hc
    rw [hc, mul_zero] at h1
    simp only [one_mul] at h1
    rw [integral_complex_ofReal] at h1
    exact hpos.ne' (by exact_mod_cast h1)
  exact (mul_eq_zero.1 h0).resolve_right hc

/-- The rotation derivative `L_M f (x) = df(x)(Mx)`. -/
def rot (M : E →L[ℝ] E) (f : E → ℂ) (x : E) : ℂ := fderiv ℝ f x (M x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rot_mul {M : E →L[ℝ] E} {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : rot M (f * g) x = rot M f x * g x + f x * rot M g x := by
  simp only [rot]
  rw [fderiv_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Integration by parts on the sphere**: `∫_S (L_M f) g dω = −∫_S f (L_M g) dω`. -/
theorem integral_sphere_rot_mul [Nontrivial E] {f g : E → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) {M : E →L[ℝ] E} (hM : IsSkew M) :
    ∫ ω : sphere (0 : E) 1, rot M f ω * g ω ∂μ.toSphere =
      -∫ ω : sphere (0 : E) 1, f ω * rot M g ω ∂μ.toSphere := by
  have h := integral_sphere_rot_eq_zero μ (hf.mul hg) hM
  have hcont : ∀ {h : E → ℂ}, ContDiff ℝ 1 h → Continuous fun ω : sphere (0 : E) 1 => rot M h ω :=
    fun {h} hh => ((hh.continuous_fderiv one_ne_zero).clm_apply M.continuous).comp
      continuous_subtype_val
  have i1 : Integrable (fun ω : sphere (0 : E) 1 => rot M f ω * g ω) μ.toSphere :=
    ((hcont hf).mul (hg.continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun ω : sphere (0 : E) 1 => f ω * rot M g ω) μ.toSphere :=
    ((hf.continuous.comp continuous_subtype_val).mul (hcont hg)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h' : ∫ ω : sphere (0 : E) 1, (rot M f ω * g ω + f ω * rot M g ω) ∂μ.toSphere = 0 := by
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact (rot_mul (hf.differentiable one_ne_zero _) (hg.differentiable one_ne_zero _)).symm
  rw [integral_add i1 i2] at h'
  exact eq_neg_of_add_eq_zero_left h'

end PansuC2.Sphere
