/-
T2, step R2: **the CR Poincaré inequality on `S^{2n−1}`** (sharp constant `2n−2`) and the
stability inequality of the unit Pansu sphere in `(u, ζ)` coordinates.

* `crPoincare`: `CRPoincareIneq V μ`, i.e. for `ψ ∈ C¹(V; ℝ)` with `∫_S ψ dω = 0`,
  `(2n−2) ∫_S ψ² dω ≤ ∫_S |∇_bψ|² dω`.
  Proof (duality, no density of `C¹` in a form domain needed): for every `D`, with `P_D` the
  `L²`-orthogonal projection onto `W D`, `w = P_Dψ ⊥ 1`; `exists_inverse` gives a polynomial `f`
  with `Aop f = w` on `S` and `𝓔(f) ≤ ‖w‖²/(2n−2)`; `‖w‖² = re ∫ crE ψ f` (integration by parts),
  and `0 ≤ 𝓔(ψ − t f)` at `t = 2n−2` gives `(2n−2)‖P_Dψ‖² ≤ 𝓔(ψ)`. Polynomials are dense in
  `C(S)` (Stone–Weierstrass), so `‖P_Dψ‖ → ‖ψ‖`.
* `crPoincare_sharp`: equality for every real-linear `ψ` (which has mean zero), so the constant
  is sharp; `crPoincare_fails_without_mean`: the mean-zero hypothesis is needed (`ψ = 1`).
* `pansu_model_stability`: CKL-JS Corollary 1.4 in the coordinates `(u, ζ)` for
  `φ ∈ C¹(ℝ × V)`: `Q(φ) ≥ 0` whenever `∫ φ dσ_H = 0` (`n ≥ 2`).
-/
module

public import PansuC2.T2.CRSpectral
public import PansuC2.T2.Slice

@[expose] public section

open Set Function Metric MeasureTheory Measure Filter Topology Complex
open scoped RealInnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace PansuC2.CR

open PansuC2.Sphere

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-! ### Sesquilinear expansion of the energy -/

omit [MeasurableSpace V] [BorelSpace V] in
lemma rot_sub_mul (M : V →L[ℝ] V) {ψ f : V → ℂ} {x : V} (hψ : DifferentiableAt ℝ ψ x)
    (hf : DifferentiableAt ℝ f x) (t : ℂ) :
    rot M (fun y => ψ y - t * f y) x = rot M ψ x - t * rot M f x := by
  have h : HasFDerivAt (fun y => ψ y - t * f y) (fderiv ℝ ψ x - t • fderiv ℝ f x) x :=
    hψ.hasFDerivAt.sub (hf.hasFDerivAt.const_mul t)
  simp only [rot]
  rw [h.fderiv]
  simp

omit [MeasurableSpace V] [BorelSpace V] in
lemma crE_sub_mul {ψ f : V → ℂ} {x : V} (hψ : DifferentiableAt ℝ ψ x)
    (hf : DifferentiableAt ℝ f x) (t : ℝ) :
    crE (fun y => ψ y - t * f y) (fun y => ψ y - t * f y) x =
      crE ψ ψ x - t * crE ψ f x - t * crE f ψ x + t ^ 2 * crE f f x := by
  have e : ∀ a b c d : ℂ, star (a - (t : ℂ) * b) * (c - t * d) =
      star a * c - t * (star a * d) - t * (star b * c) + t ^ 2 * (star b * d) := fun a b c d => by
    rw [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    ring
  simp only [crE, rot_sub_mul _ hψ hf, e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

omit [MeasurableSpace V] [BorelSpace V] in
lemma continuous_crE {f g : V → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Continuous (crE f g) := by
  unfold crE
  exact (continuous_const.mul (continuous_finset_sum _ fun a _ => continuous_finset_sum _
    fun b _ => (contDiff_rot_one hf).star.mul (contDiff_rot_one hg))).sub
      ((contDiff_rot_one hf).star.mul (contDiff_rot_one hg))

variable [Nontrivial V]

/-- The energy `𝓔(f) = re ∫_S crE f f dω`. -/
def energy (f : V → ℂ) : ℝ := (∫ x : sphere (0 : V) 1, crE f f x ∂μ.toSphere).re

lemma energy_nonneg (f : V → ℂ) (hf : ContDiff ℝ 1 f) : 0 ≤ energy μ f := by
  unfold energy
  have h := integral_re (𝕜 := ℂ) (integrable_sphere_c μ (continuous_crE hf hf))
  rw [show (∫ x : sphere (0 : V) 1, crE f f x ∂μ.toSphere).re =
    RCLike.re (∫ x : sphere (0 : V) 1, crE f f x ∂μ.toSphere) from rfl, ← h]
  exact integral_nonneg fun x => re_crE_self_nonneg f (by simpa using x.2)

/-- `0 ≤ 𝓔(ψ − t f) = 𝓔(ψ) − 2t re∫crE ψ f + t² 𝓔(f)`. -/
lemma energy_quadratic {ψ f : V → ℂ} (hψ : ContDiff ℝ 1 ψ) (hf : ContDiff ℝ 1 f) (t : ℝ) :
    0 ≤ energy μ ψ - 2 * t * (∫ x : sphere (0 : V) 1, crE ψ f x ∂μ.toSphere).re +
      t ^ 2 * energy μ f := by
  have hg : ContDiff ℝ 1 (fun y => ψ y - t * f y) := hψ.sub (contDiff_const.mul hf)
  have h0 := energy_nonneg μ _ hg
  unfold energy at h0 ⊢
  have hψd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have e : ∀ x : sphere (0 : V) 1, crE (fun y => ψ y - t * f y) (fun y => ψ y - t * f y) x =
      crE ψ ψ x - t * crE ψ f x - t * crE f ψ x + t ^ 2 * crE f f x := fun x =>
    crE_sub_mul (hψd x) (hfd x) t
  have i1 := integrable_sphere_c μ (continuous_crE hψ hψ)
  have i2 := integrable_sphere_c μ (continuous_crE hψ hf)
  have i3 := integrable_sphere_c μ (continuous_crE hf hψ)
  have i4 := integrable_sphere_c μ (continuous_crE hf hf)
  have j2 : Integrable (fun x : sphere (0 : V) 1 => (t : ℂ) * crE ψ f x) μ.toSphere := i2.const_mul _
  have j3 : Integrable (fun x : sphere (0 : V) 1 => (t : ℂ) * crE f ψ x) μ.toSphere := i3.const_mul _
  have j4 : Integrable (fun x : sphere (0 : V) 1 => (t : ℂ) ^ 2 * crE f f x) μ.toSphere :=
    i4.const_mul _
  have j12 : Integrable (fun x : sphere (0 : V) 1 => crE ψ ψ x - t * crE ψ f x) μ.toSphere :=
    i1.sub j2
  have j123 : Integrable (fun x : sphere (0 : V) 1 => crE ψ ψ x - t * crE ψ f x -
      t * crE f ψ x) μ.toSphere := j12.sub j3
  simp_rw [e] at h0
  rw [integral_add j123 j4, integral_sub j12 j3, integral_sub i1 j2, integral_const_mul,
    integral_const_mul, integral_const_mul] at h0
  have hherm : (∫ x : sphere (0 : V) 1, crE f ψ x ∂μ.toSphere) =
      conj (∫ x : sphere (0 : V) 1, crE ψ f x ∂μ.toSphere) := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact crE_herm f ψ x
  rw [hherm] at h0
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero] at h0
  have ht2 : ((t : ℂ) ^ 2).re = t ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have ht2i : ((t : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  rw [ht2, ht2i] at h0
  linarith

/-- Integration by parts in `L²` form: `⟪[w], [Aop f]⟫ = ∫ crE w f`. -/
lemma inner_sres_Aop_eq {w f : V → ℂ} (hw : ContDiff ℝ 1 w) (hf : ContDiff ℝ ∞ f) :
    inner ℂ (sres μ w) (sres μ (Aop f)) = ∫ x : sphere (0 : V) 1, crE w f x ∂μ.toSphere := by
  rw [inner_sres μ hw.continuous (contDiff_Aop hf).continuous,
    integral_crE_eq μ hw (hf.of_le (by simp))]

/-- **The bound on each polynomial level**: `(2n−2) ‖P_D ψ‖² ≤ 𝓔(ψ)` for `ψ ∈ C¹` with
`∫_S ψ = 0`. -/
theorem bound_proj (hn : 2 ≤ Module.finrank ℂ V) (D : ℕ) {ψ : V → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hmean : ∫ x : sphere (0 : V) 1, ψ x ∂μ.toSphere = 0) :
    (2 * (Module.finrank ℂ V : ℝ) - 2) * ‖(W μ D).starProjection (sres μ ψ)‖ ^ 2 ≤
      energy μ ψ := by
  set c : ℝ := 2 * (Module.finrank ℂ V : ℝ) - 2
  have hc : 0 < c := by
    have : (2 : ℝ) ≤ Module.finrank ℂ V := by exact_mod_cast hn
    simp only [c]; linarith
  set P := (W μ D).starProjection
  have hPmem : P (sres μ ψ) ∈ W μ D := (W μ D).starProjection_apply_mem _
  set w : W μ D := ⟨P (sres μ ψ), hPmem⟩
  have h1mem : sres μ (fun _ => (1 : ℂ)) ∈ W μ D := sres_mem_W μ (one_mem_Poly D)
  have hw : inner ℂ (sres μ (fun _ => (1 : ℂ))) (w : L2S μ) = 0 := by
    show inner ℂ (sres μ (fun _ => (1 : ℂ))) (P (sres μ ψ)) = 0
    rw [← Submodule.inner_starProjection_left_eq_right,
      (Submodule.starProjection_eq_self_iff).2 h1mem,
      inner_sres μ continuous_const hψ.continuous]
    simpa using hmean
  obtain ⟨u, hu1, hu2⟩ := exists_inverse μ hn D w hw
  obtain ⟨f, hf, hfu⟩ := exists_of_mem_W μ u.2
  have hu : u = resW μ D ⟨f, hf⟩ := Subtype.ext hfu
  have hAf : ((opA μ D u : W μ D) : L2S μ) = sres μ (Aop f) := by
    rw [hu, opA_resW]; rfl
  have hwA : P (sres μ ψ) = sres μ (Aop f) := by
    rw [← hAf, hu1]
  have hfs : ContDiff ℝ ∞ f := contDiff_of_mem_Poly hf
  -- `‖w‖² = re ∫ crE ψ f`
  have hX : ‖P (sres μ ψ)‖ ^ 2 = (∫ x : sphere (0 : V) 1, crE ψ f x ∂μ.toSphere).re := by
    have h0 := (W μ D).starProjection_inner_eq_zero (sres μ ψ) (P (sres μ ψ)) hPmem
    rw [inner_sub_left] at h0
    have e : inner ℂ (P (sres μ ψ)) (P (sres μ ψ)) = inner ℂ (sres μ ψ) (sres μ (Aop f)) := by
      rw [← hwA]; linear_combination -h0
    rw [← inner_sres_Aop_eq μ hψ hfs, ← e, inner_self_eq_norm_sq_to_K]
    norm_cast
  -- `𝓔(f) ≤ ‖w‖² / c`
  have hE : energy μ f ≤ ‖P (sres μ ψ)‖ ^ 2 / c := by
    have e : energy μ f = (inner ℂ u (opA μ D u)).re := by
      rw [energy, Submodule.coe_inner, hAf, hfu, inner_sres_Aop_eq μ (hfs.of_le (by simp)) hfs]
    rw [e]
    exact hu2
  have hq := energy_quadratic μ hψ (hfs.of_le (by simp)) c
  rw [← hX] at hq
  have : c ^ 2 * energy μ f ≤ c * ‖P (sres μ ψ)‖ ^ 2 := by
    calc c ^ 2 * energy μ f ≤ c ^ 2 * (‖P (sres μ ψ)‖ ^ 2 / c) :=
          mul_le_mul_of_nonneg_left hE (sq_nonneg c)
      _ = c * ‖P (sres μ ψ)‖ ^ 2 := by field_simp
  nlinarith

/-! ### Density of polynomials (Stone–Weierstrass) -/

/-- Restrictions of polynomials in `(z, z̄)` to the sphere, as a star subalgebra of `C(S, ℂ)`. -/
def polyAlg : StarSubalgebra ℂ C(sphere (0 : V) 1, ℂ) where
  carrier := {g | ∃ D, ∃ f ∈ Poly V D, ∀ x : sphere (0 : V) 1, g x = f x}
  mul_mem' := by
    rintro g g' ⟨D, f, hf, hg⟩ ⟨D', f', hf', hg'⟩
    exact ⟨D + D', fun x => f x * f' x, mul_mem_Poly hf hf', fun x => by simp [hg, hg']⟩
  one_mem' := ⟨0, fun _ => 1, one_mem_Poly 0, fun x => by simp⟩
  add_mem' := by
    rintro g g' ⟨D, f, hf, hg⟩ ⟨D', f', hf', hg'⟩
    exact ⟨max D D', f + f', (Poly V _).add_mem (Poly_mono (le_max_left _ _) hf)
      (Poly_mono (le_max_right _ _) hf'), fun x => by simp [hg, hg']⟩
  zero_mem' := ⟨0, 0, (Poly V 0).zero_mem, fun x => by simp⟩
  algebraMap_mem' r := ⟨0, r • fun _ => (1 : ℂ), (Poly V 0).smul_mem r (one_mem_Poly 0),
    fun x => by simp⟩
  star_mem' := by
    rintro g ⟨D, f, hf, hg⟩
    exact ⟨D, fun x => star (f x), star_mem_Poly hf, fun x => by simp [hg]⟩

omit [Nontrivial V] in
lemma polyAlg_separatesPoints : (polyAlg (V := V)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨j, hj⟩ := zr_separates (V := V) (fun h => hxy (Subtype.ext h))
  refine ⟨fun z => zr j z, ⟨⟨fun z : sphere (0 : V) 1 => zr j z,
    (zr j).continuous.comp continuous_subtype_val⟩, ⟨1, fun z => zr j z, zr_mem_Poly j,
      fun z => rfl⟩, rfl⟩, hj⟩

omit [Nontrivial V] in
/-- **Polynomial restrictions are `L²`-dense**: `‖ψ − P_Dψ‖ < ε` for some `D`. -/
theorem exists_proj_close {ψ : V → ℂ} (hψ : Continuous ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, ‖sres μ ψ - (W μ D).starProjection (sres μ ψ)‖ < ε := by
  set C := ‖(ContinuousMap.toLp (E := ℂ) 2 μ.toSphere ℂ :
    C(sphere (0 : V) 1, ℂ) →L[ℂ] L2S μ)‖
  set ψS : C(sphere (0 : V) 1, ℂ) := ⟨fun x => ψ x, hψ.comp continuous_subtype_val⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (polyAlg (V := V)) polyAlg_separatesPoints
  have hmem : ψS ∈ closure (polyAlg (V := V) : Set C(sphere (0 : V) 1, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, htop]; trivial
  have hδ : 0 < ε / (C + 1) := div_pos hε (by positivity)
  obtain ⟨g, ⟨D, f, hf, hg⟩, hdist⟩ := Metric.mem_closure_iff.1 hmem _ hδ
  refine ⟨D, ?_⟩
  have hfc := (contDiff_of_mem_Poly hf).continuous
  have hfmem : sres μ f ∈ W μ D := sres_mem_W μ hf
  have h1 : ‖sres μ ψ - (W μ D).starProjection (sres μ ψ)‖ ≤ ‖sres μ ψ - sres μ f‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩ (⟨sres μ f, hfmem⟩ : W μ D)
  have hgf : g = ⟨fun x => f x, hfc.comp continuous_subtype_val⟩ := by ext x; exact hg x
  have h2 : sres μ ψ - sres μ f = ContinuousMap.toLp (E := ℂ) 2 μ.toSphere ℂ (ψS - g) := by
    rw [map_sub, sres_of_continuous μ hψ, sres_of_continuous μ hfc, hgf]
  have h3 : ‖ψS - g‖ < ε / (C + 1) := by rw [← dist_eq_norm]; exact hdist
  calc ‖sres μ ψ - (W μ D).starProjection (sres μ ψ)‖ ≤ ‖sres μ ψ - sres μ f‖ := h1
    _ ≤ C * ‖ψS - g‖ := by rw [h2]; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h3.le (by simp only [C]; positivity)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (ContinuousMap.toLp (E := ℂ) 2 μ.toSphere ℂ :
        C(sphere (0 : V) 1, ℂ) →L[ℂ] L2S μ)]

/-! ### The CR Poincaré inequality -/

lemma energy_real {ψ : V → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    energy μ (fun y => (ψ y : ℂ)) =
      ∫ x : sphere (0 : V) 1, ‖horGrad ψ x‖ ^ 2 ∂μ.toSphere := by
  unfold energy
  have e : ∀ x : sphere (0 : V) 1, crE (fun y => (ψ y : ℂ)) (fun y => (ψ y : ℂ)) x =
      ((‖horGrad ψ x‖ ^ 2 : ℝ) : ℂ) := fun x =>
    crE_real_eq (hψ.differentiable one_ne_zero x) (by simpa using x.2)
  simp_rw [e]
  rw [integral_complex_ofReal, Complex.ofReal_re]

lemma norm_sres_real_sq {ψ : V → ℝ} (hψ : Continuous ψ) :
    ‖sres μ (fun y => (ψ y : ℂ))‖ ^ 2 = ∫ x : sphere (0 : V) 1, ψ x ^ 2 ∂μ.toSphere := by
  have hc : Continuous fun y => (ψ y : ℂ) := Complex.continuous_ofReal.comp hψ
  have h := inner_sres μ hc hc
  rw [inner_self_eq_norm_sq_to_K] at h
  have e : ∀ x : sphere (0 : V) 1, star ((ψ x : ℂ)) * (ψ x : ℂ) = ((ψ x ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  have h' := congrArg Complex.re h
  simpa [← Complex.ofReal_pow] using h'

omit [Nontrivial V] in
/-- **CR Poincaré inequality on `S^{2n−1}`** (T2 step R2): for every `ψ ∈ C¹(V; ℝ)` with
`∫_S ψ dω = 0`, `(2n−2) ∫_S ψ² dω ≤ ∫_S |∇_bψ|² dω`. -/
theorem crPoincare : CRPoincareIneq V μ := by
  intro ψ hψ hmean
  by_cases hn : 2 ≤ Module.finrank ℂ V
  swap
  · have h1 : 2 * (Module.finrank ℂ V : ℝ) - 2 ≤ 0 := by
      have : (Module.finrank ℂ V : ℝ) ≤ 1 := by exact_mod_cast (by omega : Module.finrank ℂ V ≤ 1)
      linarith
    have h2 : 0 ≤ ∫ ζ : sphere (0 : V) 1, ψ ζ ^ 2 ∂μ.toSphere :=
      integral_nonneg fun _ => sq_nonneg _
    have h3 : 0 ≤ ∫ ζ : sphere (0 : V) 1, ‖horGrad ψ ζ‖ ^ 2 ∂μ.toSphere :=
      integral_nonneg fun _ => sq_nonneg _
    nlinarith
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ V)
  set c : ℝ := 2 * (Module.finrank ℂ V : ℝ) - 2
  have hc : 0 < c := by
    have : (2 : ℝ) ≤ Module.finrank ℂ V := by exact_mod_cast hn
    simp only [c]; linarith
  set ψc : V → ℂ := fun y => (ψ y : ℂ)
  have hψc : ContDiff ℝ 1 ψc := Complex.ofRealCLM.contDiff.comp hψ
  have hmean' : ∫ x : sphere (0 : V) 1, ψc x ∂μ.toSphere = 0 := by
    simp only [ψc]; rw [integral_complex_ofReal, hmean]; simp
  rw [← energy_real μ hψ, ← norm_sres_real_sq μ hψ.continuous]
  set E := energy μ ψc
  set x := sres μ ψc
  have hE0 : 0 ≤ E := energy_nonneg μ ψc hψc
  have hb : ∀ D, c * ‖(W μ D).starProjection x‖ ^ 2 ≤ E := fun D =>
    bound_proj μ hn D hψc hmean'
  by_contra hlt
  push_neg at hlt
  set s := Real.sqrt (E / c)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = E / c := Real.sq_sqrt (div_nonneg hE0 hc.le)
  have hsx : s < ‖x‖ := by
    have : s ^ 2 < ‖x‖ ^ 2 := by
      rw [hs2, div_lt_iff₀ hc]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  obtain ⟨D, hD⟩ := exists_proj_close μ hψc.continuous (sub_pos.2 hsx)
  have hP : s < ‖(W μ D).starProjection x‖ := by
    have := norm_sub_norm_le x ((W μ D).starProjection x)
    linarith
  have : E / c < ‖(W μ D).starProjection x‖ ^ 2 := by
    rw [← hs2]; exact pow_lt_pow_left₀ hP hs0 two_ne_zero
  rw [div_lt_iff₀ hc] at this
  linarith [hb D]

/-! ### Sanity checks -/

omit [Nontrivial V] in
/-- **Sanity check: the mean-zero hypothesis is needed** in `crPoincare` (`ψ = 1`, `n ≥ 2`). -/
theorem crPoincare_fails_without_mean (hn : 2 ≤ Module.finrank ℂ V) :
    ¬ ((2 * (Module.finrank ℂ V : ℝ) - 2) *
        ∫ ζ : sphere (0 : V) 1, (fun _ : V => (1 : ℝ)) ζ ^ 2 ∂μ.toSphere ≤
      ∫ ζ : sphere (0 : V) 1, ‖horGrad (fun _ : V => (1 : ℝ)) ζ‖ ^ 2 ∂μ.toSphere) := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ V)
  have hg : ∀ ζ : V, horGrad (fun _ : V => (1 : ℝ)) ζ = 0 := fun ζ => by simp [horGrad, gradient]
  simp only [hg, norm_zero, one_pow, integral_const, smul_eq_mul, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, not_le]
  have h1 := Slice.sphere_real_pos μ
  have : (2 : ℝ) ≤ Module.finrank ℂ V := by exact_mod_cast hn
  nlinarith

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `−Δ_b ℓ = (2n−2) ℓ` for every real-linear `ℓ` (the first nonzero eigenvalue). -/
lemma Aop_clm (ℓ : V →L[ℝ] ℂ) (x : V) :
    Aop ℓ x = (2 * (Module.finrank ℂ V : ℂ) - 2) * ℓ x := by
  have hrot : ∀ M : V →L[ℝ] V, rot M ℓ = ⇑(ℓ.comp M) := fun M => funext fun y => rot_clm M ℓ y
  have hRC : RC ℓ x = -((Module.finrank ℝ V : ℂ) - 1) * ℓ x := by
    simp only [RC, hrot, rot_clm, ContinuousLinearMap.comp_apply]
    have h := congrArg ℓ (half_sum_rotSq (V := V) x)
    simp only [map_smul, _root_.map_sum, Complex.real_smul] at h
    push_cast at h
    rw [h]
  rw [Aop, hRC, hrot, rot_clm]
  simp only [ContinuousLinearMap.comp_apply, Jr_apply, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg, finrank_real_of_complex]
  push_cast; ring

/-- **Sharpness of `crPoincare`**: every real-linear `κ` has mean zero on the sphere and attains
equality, `(2n−2) ∫_S κ² = ∫_S |∇_bκ|²` (`n ≥ 2`). -/
theorem crPoincare_sharp (hn : 2 ≤ Module.finrank ℂ V) (κ : V →L[ℝ] ℝ) :
    ∫ ζ : sphere (0 : V) 1, κ ζ ∂μ.toSphere = 0 ∧
      (2 * (Module.finrank ℂ V : ℝ) - 2) * ∫ ζ : sphere (0 : V) 1, κ ζ ^ 2 ∂μ.toSphere =
        ∫ ζ : sphere (0 : V) 1, ‖horGrad κ ζ‖ ^ 2 ∂μ.toSphere := by
  set ℓ : V →L[ℝ] ℂ := Complex.ofRealCLM.comp κ
  have hℓ : ∀ y, ℓ y = (κ y : ℂ) := fun y => rfl
  have hc0 : (2 * (Module.finrank ℂ V : ℂ) - 2) ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℂ V := by exact_mod_cast hn
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hsm : ContDiff ℝ ∞ (⇑ℓ) := ℓ.contDiff
  constructor
  · -- `(2n−2) ∫ ℓ = ∫ conj(1) Aop ℓ = ∫ crE 1 ℓ = 0`
    have h := integral_crE_eq μ (contDiff_const (c := (1 : ℂ))) (hsm.of_le (by simp))
    have hz : ∀ x : V, crE (fun _ => (1 : ℂ)) ℓ x = 0 := fun x => by simp [crE, rot_const]
    simp only [hz, integral_zero, star_one, one_mul, Aop_clm] at h
    rw [integral_const_mul] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left hc0
    simp only [hℓ] at h'
    rw [integral_complex_ofReal] at h'
    exact_mod_cast h'
  · have h := integral_crE_eq μ (hsm.of_le (by simp)) (hsm.of_le (by simp))
    have hE : energy μ ℓ = ∫ ζ : sphere (0 : V) 1, ‖horGrad κ ζ‖ ^ 2 ∂μ.toSphere :=
      energy_real μ κ.contDiff
    rw [← hE, energy, h]
    simp only [Aop_clm, hℓ, Complex.star_def, Complex.conj_ofReal]
    have e : ∀ ζ : sphere (0 : V) 1, (κ ζ : ℂ) * ((2 * (Module.finrank ℂ V : ℂ) - 2) * κ ζ) =
        (((2 * (Module.finrank ℂ V : ℝ) - 2) * κ ζ ^ 2 : ℝ) : ℂ) := fun ζ => by
      push_cast; ring
    simp_rw [e]
    rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul]

end PansuC2.CR

namespace PansuC2.Slice

open PansuC2.CR

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- **Stability inequality of the unit Pansu sphere in the coordinates `(u, ζ)`** (CKL-JS
CKL-JS Corollary 1.4 for `φ ∈ C¹(ℝ × V)`, `n = dim_ℂ V ≥ 2`): if `∫ φ dσ_H = 0`, i.e.
`∫_I ∫_S cos^{2n}u φ dω du = 0`, then
`Q(φ) = ∫_I ∫_S [cos^{2n}u (∂_uφ)² + cos^{2n−2}u (|∇_bφ|² − (2n−2)φ²)] dω du ≥ 0`. -/
theorem pansu_model_stability (hn : 2 ≤ Module.finrank ℂ V) {φ : ℝ → V → ℝ}
    (hφ : ContDiff ℝ 1 (uncurry φ)) (hvol : volModel μ φ = 0) : 0 ≤ Qmodel μ φ :=
  model_stability μ (crPoincare μ) hn hφ hvol

end PansuC2.Slice
