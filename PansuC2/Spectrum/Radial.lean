/-
T6 step S1 of `PLAN.md`, part 2: **the radial basis** (CKL-JS §6 and Appendix B).

On `I = (−π/2, π/2)` with `ρ_n = cos^{2n}u du` (`radMeasure`), for `ϱ ≥ 1/2` let
`f_k(u) = c_k cos^{ϱ−n}u P_k(sin u)` (`radFun`), with `P_k`, `c_k` the Gegenbauer polynomials and
their `L²(ν)` normalizations (`PansuC2.Spectrum.Gegenbauer`).

* Change of variables `x = sin u` (`map_sin_radSigma`): the image of `cos^{2ϱ}u du = cos^{2(ϱ−n)} ρ_n`
  on `I` under `sin` is `ν = (1 − x²)^(ϱ−1/2) dx`. Hence `T h = cos^{ϱ−n}u · h(sin u)` (`radT`)
  maps `L²(ν)` isometrically to `L²(ρ_n)` (`memLp_radT_iff`, `inner_eq_of_ae`), and onto
  (`orthogonal_span_radVec`: `F = T G` with `G(x) = F(arcsin x) cos(arcsin x)^{n−ϱ}`).
* (a) `radBasis`: `k ↦ f_k` is a Hilbert basis of `L²(ρ_n)` (`coeFn_radBasis`).
* (b) `radFun_ode`: if `ϱ(ϱ−1) = (n−1)(n−2) + Λ` (`n ≥ 1`), then on `I`
  `−(cos^{2n} f_k')' + (Λ − 2n + 2) cos^{2n−2} f_k = µ_k cos^{2n} f_k`, `µ_k = (ϱ+k)² − n²`
  (with `f = cos^{−n} y`, `y = cos^ϱ u · v(sin u)`, this is the Gegenbauer equation for `v = P_k`);
  `f_k` is smooth on `I` (`contDiffOn_radFun`).
* (c) `radFun_spec`, `cos_pow_mul_radFun`: the explicit form, and `cos^n f_k = c_k cos^ϱ u P_k(sin u)`.

Sanity checks: `radFun_zero`; for `n = 2`, `Λ = 0` (`ϱ = 1`) the ground state has
`µ_0 = −3 = −(2n−1)`.
-/
module

public import PansuC2.Spectrum.Gegenbauer

@[expose] public section

open MeasureTheory Set Real Polynomial
open scoped InnerProductSpace ContDiff

noncomputable section

namespace PansuC2.Spectrum

/-- The measure `ρ_n = cos^{2n} u du` on `I = (−π/2, π/2)`. -/
def radMeasure (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo (-(π / 2)) (π / 2))).withDensity fun u => ENNReal.ofReal (cos u ^ (2 * n))

/-- The transform `(T h)(u) = cos u ^ (ϱ − n) · h(sin u)`. -/
def radT (n : ℕ) (ϱ : ℝ) (h : ℝ → ℝ) (u : ℝ) : ℝ := cos u ^ (ϱ - n) * h (sin u)

/-- The measure `cos^{2ϱ} u du` on `I`, written as `cos^{2(ϱ−n)} ρ_n`. -/
def radSigma (n : ℕ) (ϱ : ℝ) : Measure ℝ :=
  (radMeasure n).withDensity fun u => ENNReal.ofReal ((cos u ^ (ϱ - n)) ^ 2)

theorem isFiniteMeasure_radMeasure (n : ℕ) : IsFiniteMeasure (radMeasure n) :=
  isFiniteMeasure_withDensity_ofReal
    (((continuous_cos.pow (2 * n)).integrableOn_Icc (a := -(π / 2)) (b := π / 2)).mono_set
      Ioo_subset_Icc_self).hasFiniteIntegral

theorem cos_pos_of_mem_I {u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) : 0 < cos u :=
  cos_pos_of_mem_Ioo hu

theorem sin_mem_Ioo_of_mem_I {u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    sin u ∈ Ioo (-1 : ℝ) 1 := by
  have hpi := pi_pos
  constructor
  · have := strictMonoOn_sin ⟨le_refl _, by linarith⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    simpa using this
  · have := strictMonoOn_sin ⟨hu.1.le, hu.2.le⟩ ⟨by linarith, le_refl _⟩ hu.2
    simpa using this

theorem ae_radMeasure_mem (n : ℕ) : ∀ᵐ u ∂radMeasure n, u ∈ Ioo (-(π / 2)) (π / 2) :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

/-- Pointwise: `cos^{2n} · (cos^{ϱ−n})² = |cos| · w(sin)` on `I`. -/
theorem radDensity_eq (n : ℕ) (ϱ : ℝ) {u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    cos u ^ (2 * n) * (cos u ^ (ϱ - n)) ^ 2 = |cos u| * gegWeight ϱ (sin u) := by
  have hc := cos_pos_of_mem_I hu
  rw [abs_of_pos hc, gegWeight, ← cos_sq' u]
  have e1 : cos u ^ (2 * n) = cos u ^ ((2 * n : ℕ) : ℝ) := (rpow_natCast _ _).symm
  have e2 : (cos u ^ (ϱ - n)) ^ 2 = cos u ^ ((ϱ - n) * 2) := by
    rw [← rpow_natCast, ← rpow_mul hc.le]; norm_num
  have e3 : (cos u ^ 2) ^ (ϱ - 1 / 2) = cos u ^ (2 * (ϱ - 1 / 2)) := by
    rw [← rpow_natCast, ← rpow_mul hc.le]; norm_num
  rw [e1, e2, e3, ← rpow_add hc, mul_comm (cos u), ← rpow_add_one hc.ne']
  congr 1
  push_cast
  ring

/-- Change of variables `x = sin u`: the image of `cos^{2ϱ} u du` on `I` under `sin` is `ν`. -/
theorem map_sin_radSigma (n : ℕ) (ϱ : ℝ) : Measure.map sin (radSigma n ϱ) = gegMeasure ϱ := by
  have hm1 : Measurable fun u => ENNReal.ofReal (cos u ^ (2 * n)) := by fun_prop
  have hm2 : Measurable fun u => ENNReal.ofReal ((cos u ^ (ϱ - n)) ^ 2) := by fun_prop
  rw [radSigma, radMeasure, ← withDensity_mul _ hm1 hm2]
  have hd : (volume.restrict (Ioo (-(π / 2)) (π / 2))).withDensity
      ((fun u => ENNReal.ofReal (cos u ^ (2 * n))) * fun u => ENNReal.ofReal ((cos u ^ (ϱ - n)) ^ 2)) =
      (volume.restrict (Ioo (-(π / 2)) (π / 2))).withDensity
        (fun u => ENNReal.ofReal |cos u| * ENNReal.ofReal (gegWeight ϱ (sin u))) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (pow_pos (cos_pos_of_mem_I hu) _).le, ← ENNReal.ofReal_mul (abs_nonneg _),
      radDensity_eq n ϱ hu]
  rw [hd]
  ext A hA
  rw [Measure.map_apply measurable_sin hA, withDensity_apply _ (measurable_sin hA),
    Measure.restrict_restrict (measurable_sin hA), gegMeasure, withDensity_apply _ hA,
    Measure.restrict_restrict hA]
  have himg : sin '' (sin ⁻¹' A ∩ Ioo (-(π / 2)) (π / 2)) = A ∩ Ioo (-1) 1 := by
    ext x
    constructor
    · rintro ⟨u, ⟨hA, hu⟩, rfl⟩
      exact ⟨hA, sin_mem_Ioo_of_mem_I hu⟩
    · rintro ⟨hxA, hx⟩
      refine ⟨arcsin x, ⟨?_, neg_pi_div_two_lt_arcsin.2 hx.1, arcsin_lt_pi_div_two.2 hx.2⟩, ?_⟩
      · rwa [mem_preimage, sin_arcsin hx.1.le hx.2.le]
      · exact sin_arcsin hx.1.le hx.2.le
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul ((measurable_sin hA).inter measurableSet_Ioo)
    (fun x _ => (hasDerivAt_sin x).hasDerivWithinAt)
    (injOn_sin.mono (inter_subset_right.trans Ioo_subset_Icc_self))]

theorem measurable_radSigma_density (n : ℕ) (ϱ : ℝ) :
    Measurable fun u => ((cos u ^ (ϱ - n)) ^ 2).toNNReal := by fun_prop

/-- `∫ g dν = ∫ cos^{2(ϱ−n)} u · g(sin u) dρ_n`. -/
theorem integral_gegMeasure_eq (n : ℕ) {ϱ : ℝ} (g : ℝ → ℝ)
    (hg : AEStronglyMeasurable g (gegMeasure ϱ)) :
    ∫ x, g x ∂gegMeasure ϱ = ∫ u, (cos u ^ (ϱ - n)) ^ 2 * g (sin u) ∂radMeasure n := by
  rw [← map_sin_radSigma n ϱ] at hg ⊢
  rw [integral_map measurable_sin.aemeasurable hg, radSigma,
    show (fun u => ENNReal.ofReal ((cos u ^ (ϱ - n)) ^ 2)) =
      fun u => ((((cos u ^ (ϱ - n)) ^ 2).toNNReal : NNReal) : ENNReal) from rfl,
    integral_withDensity_eq_integral_smul (measurable_radSigma_density n ϱ)]
  congr 1
  funext u
  rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]

/-- `g ∈ L¹(ν) ⟺ cos^{2(ϱ−n)} u · g(sin u) ∈ L¹(ρ_n)`. -/
theorem integrable_gegMeasure_iff (n : ℕ) {ϱ : ℝ} (g : ℝ → ℝ)
    (hg : AEStronglyMeasurable g (gegMeasure ϱ)) :
    Integrable g (gegMeasure ϱ) ↔
      Integrable (fun u => (cos u ^ (ϱ - n)) ^ 2 * g (sin u)) (radMeasure n) := by
  rw [← map_sin_radSigma n ϱ] at hg ⊢
  rw [integrable_map_measure hg measurable_sin.aemeasurable, radSigma,
    show (fun u => ENNReal.ofReal ((cos u ^ (ϱ - n)) ^ 2)) =
      fun u => ((((cos u ^ (ϱ - n)) ^ 2).toNNReal : NNReal) : ENNReal) from rfl,
    integrable_withDensity_iff_integrable_smul (measurable_radSigma_density n ϱ)]
  refine integrable_congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Function.comp]
  rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]

theorem measurable_radT (n : ℕ) (ϱ : ℝ) {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (radT n ϱ h) :=
  (measurable_cos.pow_const _).mul (hh.comp measurable_sin)

/-- `T h ∈ L²(ρ_n) ⟺ h ∈ L²(ν)`. -/
theorem memLp_radT_iff (n : ℕ) {ϱ : ℝ} {h : ℝ → ℝ} (hh : Measurable h) :
    MemLp (radT n ϱ h) 2 (radMeasure n) ↔ MemLp h 2 (gegMeasure ϱ) := by
  rw [memLp_two_iff_integrable_sq hh.aestronglyMeasurable,
    memLp_two_iff_integrable_sq (measurable_radT n ϱ hh).aestronglyMeasurable,
    integrable_gegMeasure_iff n _ (hh.pow_const 2).aestronglyMeasurable]
  simp only [radT, mul_pow]

/-- `T` is isometric: `⟪F₁, F₂⟫_{L²(ρ_n)} = ⟪G₁, G₂⟫_{L²(ν)}` if `F_i = T h_i` and `G_i = h_i`. -/
theorem inner_eq_of_ae (n : ℕ) {ϱ : ℝ} {h₁ h₂ : ℝ → ℝ} (hh₁ : Measurable h₁)
    (hh₂ : Measurable h₂) {F₁ F₂ : Lp ℝ 2 (radMeasure n)} {G₁ G₂ : Lp ℝ 2 (gegMeasure ϱ)}
    (hF₁ : F₁ =ᵐ[radMeasure n] radT n ϱ h₁) (hF₂ : F₂ =ᵐ[radMeasure n] radT n ϱ h₂)
    (hG₁ : G₁ =ᵐ[gegMeasure ϱ] h₁) (hG₂ : G₂ =ᵐ[gegMeasure ϱ] h₂) :
    ⟪F₁, F₂⟫_ℝ = ⟪G₁, G₂⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  calc _ = ∫ u, (cos u ^ (ϱ - n)) ^ 2 * (h₂ (sin u) * h₁ (sin u)) ∂radMeasure n := by
        refine integral_congr_ae ?_
        filter_upwards [hF₁, hF₂] with u h1 h2
        simp only [h1, h2, radT, RCLike.inner_apply, conj_trivial]
        ring
    _ = ∫ x, h₂ x * h₁ x ∂gegMeasure ϱ :=
        (integral_gegMeasure_eq n _ (hh₂.mul hh₁).aestronglyMeasurable).symm
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [hG₁, hG₂] with x h1 h2
        simp [h1, h2]

/-! ### The radial Hilbert basis -/

/-- The radial eigenfunctions `f_k(u) = c_k cos^{ϱ−n}u P_k(sin u)`. -/
def radFun (n : ℕ) (ϱ : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  gegConst ϱ k * cos u ^ (ϱ - n) * (gegPoly ϱ k).eval (sin u)

theorem radFun_eq_radT (n : ℕ) (ϱ : ℝ) (k : ℕ) :
    radFun n ϱ k = radT n ϱ (fun x => gegConst ϱ k * (gegPoly ϱ k).eval x) := by
  funext u
  simp only [radFun, radT]
  ring

theorem measurable_gegFun (ϱ : ℝ) (k : ℕ) :
    Measurable fun x => gegConst ϱ k * (gegPoly ϱ k).eval x :=
  (continuous_const.mul (gegPoly ϱ k).continuous).measurable

theorem memLp_radFun (n : ℕ) {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (k : ℕ) :
    MemLp (radFun n ϱ k) 2 (radMeasure n) := by
  rw [radFun_eq_radT, memLp_radT_iff n (measurable_gegFun ϱ k)]
  exact memLp_gegMeasure_of_continuous hϱ (continuous_const.mul (gegPoly ϱ k).continuous)

/-- `f_k` as an element of `L²(ρ_n)`. -/
def radVec (n : ℕ) {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (k : ℕ) : Lp ℝ 2 (radMeasure n) :=
  (memLp_radFun n hϱ k).toLp (radFun n ϱ k)

theorem coeFn_radVec (n : ℕ) {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (k : ℕ) :
    radVec n hϱ k =ᵐ[radMeasure n] radT n ϱ (fun x => gegConst ϱ k * (gegPoly ϱ k).eval x) := by
  rw [← radFun_eq_radT]
  exact MemLp.coeFn_toLp _

theorem coeFn_gegVec {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (k : ℕ) :
    gegVec hϱ k =ᵐ[gegMeasure ϱ] fun x => gegConst ϱ k * (gegPoly ϱ k).eval x := by
  filter_upwards [coeFn_polyL hϱ (C (gegConst ϱ k) * gegPoly ϱ k)] with x hx
  rw [gegVec, hx]
  simp

theorem inner_radVec (n : ℕ) {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (j k : ℕ) :
    ⟪radVec n hϱ j, radVec n hϱ k⟫_ℝ = ⟪gegVec hϱ j, gegVec hϱ k⟫_ℝ :=
  inner_eq_of_ae n (measurable_gegFun ϱ j) (measurable_gegFun ϱ k) (coeFn_radVec n hϱ j)
    (coeFn_radVec n hϱ k) (coeFn_gegVec hϱ j) (coeFn_gegVec hϱ k)

theorem orthonormal_radVec (n : ℕ) {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) : Orthonormal ℝ (radVec n hϱ) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [inner_radVec]
  exact orthonormal_iff_ite.mp (orthonormal_gegVec hϱ) j k

/-- **Completeness** of `(f_k)` in `L²(ρ_n)`: if `F ⟂ f_k` for all `k`, then
`G(x) = F(arcsin x) cos(arcsin x)^{n−ϱ}` satisfies `T G = F`, `G ∈ L²(ν)` and `G ⟂ c_k P_k` for all
`k`, hence `G = 0` and `F = 0`. -/
theorem orthogonal_span_radVec (n : ℕ) {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) :
    (Submodule.span ℝ (range (radVec n hϱ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro F hF
  have hk : ∀ k, ⟪radVec n hϱ k, F⟫_ℝ = 0 := fun k =>
    (Submodule.mem_orthogonal _ _).1 hF _ (Submodule.subset_span ⟨k, rfl⟩)
  have hF₀ : Measurable (F : ℝ → ℝ) := (Lp.stronglyMeasurable F).measurable
  set G : ℝ → ℝ := fun x => (F : ℝ → ℝ) (arcsin x) * cos (arcsin x) ^ ((n : ℝ) - ϱ) with hGdef
  have hGm : Measurable G :=
    (hF₀.comp measurable_arcsin).mul ((measurable_cos.comp measurable_arcsin).pow_const _)
  have hTG : (F : ℝ → ℝ) =ᵐ[radMeasure n] radT n ϱ G := by
    filter_upwards [ae_radMeasure_mem n] with u hu
    have hc := cos_pos_of_mem_I hu
    simp only [radT, G, arcsin_sin hu.1.le hu.2.le]
    rw [mul_left_comm, ← rpow_add hc]
    simp
  have hmT : MemLp (radT n ϱ G) 2 (radMeasure n) := (Lp.memLp F).ae_eq hTG
  have hmG : MemLp G 2 (gegMeasure ϱ) := (memLp_radT_iff n hGm).1 hmT
  have hG0 : hmG.toLp G = 0 := by
    have hrep : (gegBasis hϱ).repr (hmG.toLp G) = 0 := by
      ext i
      rw [HilbertBasis.repr_apply_apply, gegBasis_apply,
        ← inner_eq_of_ae n (measurable_gegFun ϱ i) hGm (coeFn_radVec n hϱ i) hTG
          (coeFn_gegVec hϱ i) hmG.coeFn_toLp, hk i]
      rfl
    exact (gegBasis hϱ).repr.injective (hrep.trans (map_zero _).symm)
  have h := inner_eq_of_ae n hGm hGm hTG hTG hmG.coeFn_toLp hmG.coeFn_toLp
  rw [hG0, inner_zero_left] at h
  exact inner_self_eq_zero.mp h

/-- **The radial Hilbert basis** of `L²(ρ_n)`, `ρ_n = cos^{2n}u du` on `I`:
`k ↦ f_k = c_k cos^{ϱ−n}u P_k(sin u)`. -/
def radBasis (n : ℕ) {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) : HilbertBasis ℕ ℝ (Lp ℝ 2 (radMeasure n)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_radVec n hϱ) (orthogonal_span_radVec n hϱ)

theorem radBasis_apply (n : ℕ) {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (k : ℕ) :
    radBasis n hϱ k = radVec n hϱ k := by
  simp [radBasis]

/-- The `k`-th element of `radBasis` is (the class of) `f_k`. -/
theorem coeFn_radBasis (n : ℕ) {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (k : ℕ) :
    radBasis n hϱ k =ᵐ[radMeasure n] radFun n ϱ k := by
  rw [radBasis_apply]
  exact MemLp.coeFn_toLp _

/-! ### The radial ODE -/

/-- Derivative of `f(v) = K cos^{ϱ−n} v · P(sin v)` on `I`. -/
theorem hasDerivAt_radAux (n : ℕ) (ϱ K : ℝ) (P : ℝ[X]) {v : ℝ}
    (hv : v ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun v => K * cos v ^ (ϱ - n) * P.eval (sin v))
      (K * ((-sin v) * (ϱ - n) * cos v ^ (ϱ - n - 1) * P.eval (sin v) +
        cos v ^ (ϱ - n) * ((derivative P).eval (sin v) * cos v))) v := by
  have hc := cos_pos_of_mem_I hv
  have h1 := (hasDerivAt_cos v).rpow_const (p := ϱ - n) (Or.inl hc.ne')
  have h2 := (P.hasDerivAt (sin v)).comp v (hasDerivAt_sin v)
  have h3 := (h1.mul h2).const_mul K
  convert h3 using 1
  all_goals (try funext w)
  all_goals (simp only [Function.comp_apply, Pi.mul_apply]; try ring)

/-- **The radial ODE** (CKL-JS §6): if `D P = −k(k+2ϱ) P` and `ϱ(ϱ−1) = (n−1)(n−2) + Λ`, then
`f(u) = K cos^{ϱ−n}u P(sin u)` solves
`−(cos^{2n} f')' + (Λ − 2n + 2) cos^{2n−2} f = ((ϱ+k)² − n²) cos^{2n} f` on `I` (`n ≥ 1`). -/
theorem radAux_ode {n : ℕ} (hn : 1 ≤ n) {ϱ Λ : ℝ}
    (hΛ : ϱ * (ϱ - 1) = ((n : ℝ) - 1) * ((n : ℝ) - 2) + Λ) (K : ℝ) {k : ℕ} {P : ℝ[X]}
    (hP : gegOp ϱ P = -gegEig ϱ k • P) {u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    -deriv (fun v => cos v ^ (2 * n) *
        deriv (fun v => K * cos v ^ (ϱ - n) * P.eval (sin v)) v) u +
      (Λ - 2 * n + 2) * cos u ^ (2 * n - 2) * (K * cos u ^ (ϱ - n) * P.eval (sin u)) =
    ((ϱ + k) ^ 2 - n ^ 2) * cos u ^ (2 * n) * (K * cos u ^ (ϱ - n) * P.eval (sin u)) := by
  have hc := cos_pos_of_mem_I hu
  set g1 : ℝ → ℝ := fun v => K * ((-sin v) * (ϱ - n) * cos v ^ (ϱ - n - 1) * P.eval (sin v) +
        cos v ^ (ϱ - n) * ((derivative P).eval (sin v) * cos v)) with hg1
  have hev : (fun v => cos v ^ (2 * n) *
      deriv (fun v => K * cos v ^ (ϱ - n) * P.eval (sin v)) v) =ᶠ[nhds u]
      fun v => cos v ^ (2 * n) * g1 v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    rw [(hasDerivAt_radAux n ϱ K P hv).deriv]
  have t1 := ((((hasDerivAt_sin u).neg.mul_const (ϱ - n)).mul
    ((hasDerivAt_cos u).rpow_const (p := ϱ - n - 1) (Or.inl hc.ne'))).mul
    ((P.hasDerivAt (sin u)).comp u (hasDerivAt_sin u)))
  have t2 := ((hasDerivAt_cos u).rpow_const (p := ϱ - n) (Or.inl hc.ne')).mul
    ((((derivative P).hasDerivAt (sin u)).comp u (hasDerivAt_sin u)).mul (hasDerivAt_cos u))
  have hd2 : HasDerivAt (fun v => cos v ^ (2 * n) * g1 v) _ u :=
    ((hasDerivAt_cos u).pow (2 * n)).mul ((t1.add t2).const_mul K)
  rw [hev.deriv_eq, hd2.deriv]
  -- the Gegenbauer equation at `sin u`
  have hR : (1 - sin u ^ 2) * (derivative (derivative P)).eval (sin u) -
      (2 * ϱ + 1) * sin u * (derivative P).eval (sin u) =
      -((k : ℝ) * (k + 2 * ϱ)) * P.eval (sin u) := by
    have := congrArg (eval (sin u)) hP
    simp only [gegOp_apply, gegEig, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C,
      eval_smul, smul_eq_mul] at this
    linear_combination this
  have hpy := sin_sq_add_cos_sq u
  -- powers of `cos u`
  obtain ⟨E, hE⟩ : ∃ E, cos u ^ (ϱ - n - 1 - 1) = E := ⟨_, rfl⟩
  have r1 : cos u ^ (ϱ - n - 1) = E * cos u := by
    rw [← hE, ← rpow_add_one hc.ne']; congr 1; ring
  have r0 : cos u ^ (ϱ - n) = E * cos u ^ 2 := by
    rw [← hE, sq, ← mul_assoc, ← rpow_add_one hc.ne', ← rpow_add_one hc.ne']; congr 1; ring
  simp only [g1, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Function.comp_apply, hE, r1, r0]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 2 = 2 * m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  push_cast at hΛ ⊢
  set S := sin u
  set C := cos u
  set p0 := P.eval S
  set p1 := (derivative P).eval S
  set p2 := (derivative (derivative P)).eval S
  set a : ℝ := ϱ - (m + 1)
  linear_combination (K * E * C ^ (2 * m) * C ^ 2) *
    (-C ^ 2 * hR + (-C ^ 2 * p2 - a * (a + 2 * (m + 1) - 1) * p0) * hpy - p0 * hΛ)

/-- **The radial ODE for the basis functions** (CKL-JS §6): for `n ≥ 1`, `ϱ > −1/2` and
`ϱ(ϱ−1) = (n−1)(n−2) + Λ`, on `I`,
`−(cos^{2n} f_k')' + (Λ − 2n + 2) cos^{2n−2} f_k = µ_k cos^{2n} f_k`, `µ_k = (ϱ+k)² − n²`. -/
theorem radFun_ode {n : ℕ} (hn : 1 ≤ n) {ϱ Λ : ℝ} (hϱ : -1 / 2 < ϱ)
    (hΛ : ϱ * (ϱ - 1) = ((n : ℝ) - 1) * ((n : ℝ) - 2) + Λ) (k : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    -deriv (fun v => cos v ^ (2 * n) * deriv (radFun n ϱ k) v) u +
      (Λ - 2 * n + 2) * cos u ^ (2 * n - 2) * radFun n ϱ k u =
    ((ϱ + k) ^ 2 - n ^ 2) * cos u ^ (2 * n) * radFun n ϱ k u :=
  radAux_ode hn hΛ (gegConst ϱ k) (gegPoly_spec hϱ k).2.2 hu

/-- `f_k` is smooth on `I`. -/
theorem contDiffOn_radFun (n : ℕ) (ϱ : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (radFun n ϱ k) (Ioo (-(π / 2)) (π / 2)) := by
  intro x hx
  have hP : ContDiff ℝ ∞ fun y : ℝ => (gegPoly ϱ k).eval y := by
    simpa using Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) (gegPoly ϱ k) ∞
  have hcos : ContDiffAt ℝ ∞ (fun y => cos y ^ (ϱ - n)) x :=
    (contDiffAt_rpow_const_of_ne (cos_pos_of_mem_I hx).ne').comp x contDiff_cos.contDiffAt
  exact ((contDiffAt_const.mul hcos).mul (hP.comp contDiff_sin).contDiffAt).contDiffWithinAt

/-- Explicit form of the basis (`radBasis`, `coeFn_radBasis`): `f_k = c_k cos^{ϱ−n}u P_k(sin u)` with
`c_k > 0` and `P_k` monic of degree `k` solving the Gegenbauer equation. -/
theorem radFun_spec (n : ℕ) {ϱ : ℝ} (hϱ : 1 / 2 ≤ ϱ) (k : ℕ) :
    (∀ u, radFun n ϱ k u = gegConst ϱ k * cos u ^ (ϱ - n) * (gegPoly ϱ k).eval (sin u)) ∧
      0 < gegConst ϱ k ∧ (gegPoly ϱ k).Monic ∧ (gegPoly ϱ k).natDegree = k ∧
      gegOp ϱ (gegPoly ϱ k) = -gegEig ϱ k • gegPoly ϱ k :=
  ⟨fun _ => rfl, gegConst_pos hϱ k, gegPoly_spec (by linarith) k⟩

/-- Behaviour at the poles: `cos^n u · f_k(u) = c_k cos^ϱ u P_k(sin u)` on `I`
(`y_k = cos^ϱ u P_k(sin u)` in CKL-JS §6). -/
theorem cos_pow_mul_radFun (n : ℕ) (ϱ : ℝ) (k : ℕ) {u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    cos u ^ n * radFun n ϱ k u = gegConst ϱ k * cos u ^ ϱ * (gegPoly ϱ k).eval (sin u) := by
  have hc := cos_pos_of_mem_I hu
  rw [radFun, ← rpow_natCast]
  have : cos u ^ (n : ℝ) * cos u ^ (ϱ - n) = cos u ^ ϱ := by
    rw [← rpow_add hc]; congr 1; ring
  rw [← this]
  ring

/-! ### Sanity checks -/

/-- `f_0 = c_0 cos^{ϱ−n}` (`P_0 = 1`). -/
theorem radFun_zero (n : ℕ) {ϱ : ℝ} (hϱ : -1 / 2 < ϱ) (u : ℝ) :
    radFun n ϱ 0 u = gegConst ϱ 0 * cos u ^ (ϱ - n) := by
  simp [radFun, gegPoly_zero hϱ]

/-- Non-vacuity of `radFun_ode` and a numerical cross-check: for `n = 2`, `Λ = 0` (so `ϱ = 1`), the
ground state `f_0` has `µ_0 = 1 − 4 = −3 = −(2n − 1)`, the bottom of the radial spectrum. -/
example {u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    -deriv (fun v => cos v ^ 4 * deriv (radFun 2 1 0) v) u + (-2) * cos u ^ 2 * radFun 2 1 0 u =
      -3 * cos u ^ 4 * radFun 2 1 0 u := by
  have h := radFun_ode (n := 2) (by norm_num) (ϱ := 1) (Λ := 0) (by norm_num) (by norm_num) 0 hu
  norm_num at h
  linear_combination h

end PansuC2.Spectrum
