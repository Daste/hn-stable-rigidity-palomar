/-
**The link between the two halves of the statement surface** (not advertised, not checked by the
comparator): the coordinate formulas `JacobiSpectrum.jacobiForm` and `JacobiSpectrum.transSpeed` are
tied to the geometry of the unit Pansu sphere of `StableRigidity` (`pansuBall`, `perimeterAlong`,
`IsVolumePreservingVariation`, `heisMul`).

Definitions (Mathlib notions plus the surface definitions, local to this module):
* `horGradNorm f p = (Σ_j (X_j f)² + (Y_j f)²)^{1/2}` and `IsNormalSpeed Ω p v s`: `s` is the
  normalized normal speed `φ_v = ⟨v, N⟩/|N_b|` of CKL-JS §1.1, §2 (`N` the outward unit normal for
  `g_Θ`, in which `X_j, Y_j, T` are orthonormal; `N_b` its horizontal part), computed from a `C¹`
  local defining function `f` as `df_p(v)/|∇_H f|(p)`; it is independent of `f`
  (`isNormalSpeed_unique`);
* `pansuParam n (u, ζ) = (cos u e^{−iu} ζ, (u + sin u cos u)/2)`, the coordinates of CKL-JS §3.3
  (Corollary 3.2); `pansuParam_bijOn`: a bijection of `I × S^{2n−1}` onto `𝒮 ∖ {z = 0}`;
* `energyAlong n Ψ τ = (P_H − 2nV)(Ψ_τ 𝔅)`.

Results:
* (CKL-JS Theorem 1.3, last sentence, and §6) `isNormalSpeed_transSpeed`: the normal speed at
  `Ψ(u, ζ)` of the velocity of the left translations `τ ↦ (τv, τc) · p` (generator `K_v + cT`) is
  `transSpeed n c v (u, ζ) = c tan u + Re⟨v, ζ⟩`; sanity check of the normalization
  `isNormalSpeed_dilation`: the dilation field has speed `1 + u tan u` (CKL-JS (5.6));
* (CKL-JS Corollary 1.2 for families whose velocity vanishes near the poles)
  `hasDerivAt_energyAlong`: for jointly smooth `Ψ` with `Ψ₀ = Id` and velocity vanishing on
  `𝒮 ∩ {|z| < ε}`, `(P_H − 2nV)(Ψ_τ 𝔅)` is differentiable near `0`, stationary at `0`, and its
  second derivative at `0` is `jacobiForm n φ` for every `C¹` `φ` equal on `I × S^{2n−1}` to the normal
  speed of the velocity at `Ψ(u, ζ)` (`exists_isNormalSpeed`, `exists_hasDerivAt_energyAlong`: such
  `φ` exist); `hasDerivAt_perimeterAlong_of_vp`: the same for `P_H` along volume-preserving
  variations;
* `jacobiForm_eq_Qmodel`: the surface `jacobiForm` and the development's `Slice.Qmodel` (both
  transcriptions of CKL-JS (3.6)) agree, with the same normalization of `dω`
  (`ballONB_addHaar_eq_volume`).
-/
module

public import PansuC2.Surface
public import PansuC2.Spectrum.Surface
public import PansuC2.Spectrum.Jacobi
public import PansuC2.Spectrum.KernelSurface
public import PansuC2.Spectrum.MainSanity
public import PansuC2.SurfaceBridge
public import PansuC2.T2.PansuStable

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal ContDiff

noncomputable section

namespace PansuC2.Spectrum

open Heis MB

/-- The real inner product of `ℂⁿ` (the `PiLp` structure, the one of Lebesgue measure) is
`Re⟪·,·⟫_ℂ`. -/
lemma real_inner_euclidean {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℝ x y = (inner ℂ x y).re := by
  simp [PiLp.inner_apply, Complex.re_sum, mul_comm]

/-- The Haar measure of the orthonormal basis `ballONB` (orthonormal for `Re⟪·,·⟫_ℂ`) is Lebesgue
measure: the normalization of `dω` in `Slice.Qmodel` and in `JacobiSpectrum.jacobiForm` agree. -/
lemma ballONB_addHaar_eq_volume (n : ℕ) :
    (letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.complexToReal;
      (ballONB n).toBasis.addHaar) = (volume : Measure (EuclideanSpace ℂ (Fin n))) := by
  set v : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) → EuclideanSpace ℂ (Fin n) :=
    (letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.complexToReal;
      fun i => ballONB n i) with hv
  have h1 : ∀ i j, (inner ℂ (v i) (v j)).re = if i = j then 1 else 0 := by
    let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.complexToReal
    exact orthonormal_iff_ite.1 (ballONB n).orthonormal
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [real_inner_euclidean]
    exact h1 i j
  have hsp : ⊤ ≤ Submodule.span ℝ (range v) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  rw [Module.Basis.addHaar_eq_iff, Module.Basis.coe_parallelepiped]
  convert (OrthonormalBasis.mk hon hsp).volume_parallelepiped using 3
  ext i : 1
  simp [hv]


variable {n : ℕ}

/-! ### Definitions (not on the statement surface) -/

/-- `|∇_H f|(p) = (Σ_j (X_j f)(p)² + (Y_j f)(p)²)^{1/2}`, with `X_j = horLift p e_j`,
`Y_j = horLift p (i e_j)` (the frame `X_j, Y_j, T` is orthonormal for `g_Θ`, CKL-JS §2). -/
noncomputable def horGradNorm (f : StableRigidity.Heis n → ℝ) (p : StableRigidity.Heis n) : ℝ :=
  √(∑ j, (fderiv ℝ f p (StableRigidity.horLift p (EuclideanSpace.single j 1)) ^ 2 +
    fderiv ℝ f p (StableRigidity.horLift p (EuclideanSpace.single j Complex.I)) ^ 2))

/-- `s` is the normalized normal speed `φ_v = ⟨v, N⟩/|N_b|` (CKL-JS §1.1, §2: `N` the outward unit
normal for `g_Θ`, `N_b` its horizontal part) of a vector `v` at a non-characteristic point `p ∈ ∂Ω`:
`s = df_p(v)/|∇_H f|(p)` for a `C¹` local defining function `f` (`Ω = {f < 0}` near `p`), since
`N = ∇f/|∇f|`. For open `Ω` it does not depend on `f` (`isNormalSpeed_unique`). -/
def IsNormalSpeed (Ω : Set (StableRigidity.Heis n)) (p v : StableRigidity.Heis n) (s : ℝ) : Prop :=
  p ∈ frontier Ω ∧ ∃ U : Set (StableRigidity.Heis n), IsOpen U ∧ p ∈ U ∧
    ∃ f : StableRigidity.Heis n → ℝ, ContDiffOn ℝ 1 f U ∧ Ω ∩ U = {q ∈ U | f q < 0} ∧
      horGradNorm f p ≠ 0 ∧ s = fderiv ℝ f p v / horGradNorm f p

/-- The coordinates `Ψ(u, ζ) = (cos u e^{−iu} ζ, (u + sin u cos u)/2)` of the regular part of the
unit Pansu sphere (CKL-JS §3.3, Corollary 3.2), `(u, ζ) ∈ I × S^{2n−1}`. -/
noncomputable def pansuParam (n : ℕ) (p : ℝ × JacobiSpectrum.V n) : StableRigidity.Heis n :=
  (((cos p.1 : ℂ) * Complex.exp (-(p.1 * Complex.I))) • p.2, (p.1 + sin p.1 * cos p.1) / 2)

/-- `τ ↦ (P_H − 2nV)(Ψ_τ 𝔅)` for the unit Pansu ball `𝔅` (CKL-JS (1.2)). -/
noncomputable def energyAlong (n : ℕ) (Ψ : ℝ → StableRigidity.Heis n → StableRigidity.Heis n)
    (τ : ℝ) : ℝ :=
  StableRigidity.perimeterAlong (StableRigidity.pansuBall n) Ψ τ -
    2 * n * (volume (Ψ τ '' StableRigidity.pansuBall n)).toReal


/-! ### The horizontal gradient norm and the normal speed -/

/-- `|∇_H f|(p)` only depends on `df_p`. -/
def hgnL (L : StableRigidity.Heis n →L[ℝ] ℝ) (p : StableRigidity.Heis n) : ℝ :=
  √(∑ j, (L (StableRigidity.horLift p (EuclideanSpace.single j 1)) ^ 2 +
    L (StableRigidity.horLift p (EuclideanSpace.single j Complex.I)) ^ 2))

lemma horGradNorm_eq_hgnL (f : StableRigidity.Heis n → ℝ) (p : StableRigidity.Heis n) :
    horGradNorm f p = hgnL (fderiv ℝ f p) p := rfl

lemma hgnL_smul {c : ℝ} (hc : 0 < c) (L : StableRigidity.Heis n →L[ℝ] ℝ)
    (p : StableRigidity.Heis n) : hgnL (c • L) p = c * hgnL L p := by
  simp only [hgnL, smul_apply, smul_eq_mul, mul_pow, ← mul_add,
    ← Finset.mul_sum]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]

/-- `‖x‖² = Σ_j Re(x_j)² + Im(x_j)²`, through the real orthonormal basis `e_j, i e_j`. -/
lemma norm_sq_eq_sum_rip (x : EuclideanSpace ℂ (Fin n)) :
    ‖x‖ ^ 2 = ∑ j, (rip x (EuclideanSpace.single j 1) ^ 2 +
      rip x (EuclideanSpace.single j Complex.I) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rip, EuclideanSpace.inner_single_right, one_mul]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]
  ring

/-- `herm z w = ⟪w, z⟫_ℂ`. -/
lemma herm_eq_inner (z w : EuclideanSpace ℂ (Fin n)) :
    StableRigidity.herm z w = inner ℂ w z := by
  simp only [StableRigidity.herm, PiLp.inner_apply, RCLike.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

/-- `Re⟪I z, w⟫ = −Im herm z w`. -/
lemma rip_I_smul (z w : EuclideanSpace ℂ (Fin n)) :
    rip (Complex.I • z) w = -(StableRigidity.herm z w).im := by
  rw [herm_eq_inner, rip, inner_smul_left]
  simp only [Complex.conj_I, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_sub, neg_neg]
  rw [← inner_conj_symm w z, Complex.conj_im, neg_neg]

/-- `Re⟪(rawN f p)_H, w⟫ = df_p(horLift p w)`. -/
lemma rip_rawN_fst (f : StableRigidity.Heis n → ℝ) (p : StableRigidity.Heis n)
    (w : EuclideanSpace ℂ (Fin n)) :
    rip (rawN f p).1 w = fderiv ℝ f p (StableRigidity.horLift p w) := by
  have e : StableRigidity.horLift p w =
      ((w, (0 : ℝ)) : StableRigidity.Heis n) + (StableRigidity.herm p.1 w).im • ((0 : _), (1 : ℝ)) := by
    simp [StableRigidity.horLift]
  rw [e, map_add, map_smul, smul_eq_mul]
  simp only [rawN, rip_sub_left, rip_gradZ, rip_rsmul_left, rip_I_smul]
  ring

lemma horGradNorm_eq_norm_rawN (f : StableRigidity.Heis n → ℝ) (p : StableRigidity.Heis n) :
    horGradNorm f p = ‖(rawN f p).1‖ := by
  unfold horGradNorm
  simp only [← rip_rawN_fst]
  rw [← norm_sq_eq_sum_rip, Real.sqrt_sq (norm_nonneg _)]

lemma fderiv_ne_zero_of_horGradNorm {f : StableRigidity.Heis n → ℝ} {p : StableRigidity.Heis n}
    (h : horGradNorm f p ≠ 0) : fderiv ℝ f p ≠ 0 := by
  intro h0
  apply h
  simp [horGradNorm, h0]

lemma speedFn_unitN {ρ : StableRigidity.Heis n → ℝ} {p : StableRigidity.Heis n}
    (hρ : rawN ρ p ≠ 0) (W : StableRigidity.Heis n → StableRigidity.Heis n) :
    speedFn (unitN ρ) W p = fderiv ℝ ρ p (W p) / ‖(rawN ρ p).1‖ := by
  have hpos := frameNorm_pos hρ
  rw [speedFn, g1pair_unitN]
  simp only [unitN, Prod.smul_fst, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  rcases eq_or_ne ‖(rawN ρ p).1‖ 0 with h | h
  · simp [h]
  · field_simp

/-- A global defining function computes the normal speed at regular boundary points. -/
lemma isNormalSpeed_of_isDefFun {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
    {O : Set (StableRigidity.Heis n)} (hD : IsDefFun Ω ρ O) {p : StableRigidity.Heis n}
    (hp : p ∈ frontier Ω) (hreg : (rawN ρ p).1 ≠ 0) (v : StableRigidity.Heis n) :
    IsNormalSpeed Ω p v (fderiv ℝ ρ p v / ‖(rawN ρ p).1‖) := by
  refine ⟨hp, O, hD.isOpen, hD.frontier_subset hp, ρ,
    (hD.contDiff.of_le (by norm_num)).contDiffOn, hD.inter_eq, ?_, ?_⟩
  · rw [horGradNorm_eq_norm_rawN]; exact norm_ne_zero_iff.mpr hreg
  · rw [horGradNorm_eq_norm_rawN]

/-- **The normal speed is well defined**: for open `Ω`, two local defining functions give the same
value (their differentials at `p` are positively proportional). -/
theorem isNormalSpeed_unique {Ω : Set (StableRigidity.Heis n)} (hΩ : IsOpen Ω)
    {p v : StableRigidity.Heis n} {s s' : ℝ} (h : IsNormalSpeed Ω p v s)
    (h' : IsNormalSpeed Ω p v s') : s = s' := by
  obtain ⟨hp, U, hU, hpU, f, hf, heq, hg, rfl⟩ := h
  obtain ⟨-, U', hU', hpU', f', hf', heq', hg', rfl⟩ := h'
  have hfd : DifferentiableAt ℝ f p :=
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hpU)
  have hfd' : DifferentiableAt ℝ f' p :=
    (hf'.differentiableOn one_ne_zero).differentiableAt (hU'.mem_nhds hpU')
  obtain ⟨c, hc, hcf⟩ := fderiv_pos_proportional hΩ hU hU' hf.continuousOn hf'.continuousOn hfd
    hfd' heq heq' hp hpU hpU' (fderiv_ne_zero_of_horGradNorm hg)
    (fderiv_ne_zero_of_horGradNorm hg')
  have e : horGradNorm f' p = c * horGradNorm f p := by
    rw [horGradNorm_eq_hgnL, hcf, hgnL_smul hc]; rfl
  rw [e, hcf, smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc.ne']

/-! ### The coordinates `Ψ(u, ζ)` -/

lemma exp_neg_mul_I_eq_eJ (u : ℝ) : Complex.exp (-(u * Complex.I)) = eJ (-u) := by
  rw [show -((u : ℂ) * Complex.I) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  apply Complex.ext <;> simp [eJ, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- `Ψ(u, ζ)` is the development's meridian chart `ι(u, ζ)` (CKL-JS §3.3). -/
lemma toProd_ι (u : ℝ) (ζ : JacobiSpectrum.V n) : toProd (ι u ζ) = pansuParam n (u, ζ) := by
  simp only [toProd, ι, pansuParam, exp_neg_mul_I_eq_eJ, tP_eq]

lemma abs_lt_of_mem_I {u : ℝ} (hu : u ∈ JacobiSpectrum.I) : |u| < π / 2 := abs_lt.mpr hu

lemma pansuParam_mem_frontier {u : ℝ} (hu : u ∈ JacobiSpectrum.I) {ζ : JacobiSpectrum.V n}
    (hζ : ‖ζ‖ = 1) : pansuParam n (u, ζ) ∈ frontier (StableRigidity.pansuBall n) := by
  rw [← toProd_ι, ← surfP_eq_frontier]
  exact ι_mem_surf (abs_lt_of_mem_I hu).le hζ

lemma norm_pansuParam_fst {u : ℝ} (hu : u ∈ JacobiSpectrum.I) {ζ : JacobiSpectrum.V n}
    (hζ : ‖ζ‖ = 1) : ‖(pansuParam n (u, ζ)).1‖ = cos u := by
  rw [← toProd_ι]; exact norm_ι_z (abs_lt_of_mem_I hu).le hζ

/-- At `Ψ(u, ζ)` the normal speed of a field `W` is `speedFn (unitN ρ) W`, for every global defining
function `ρ` of the unit Pansu ball. -/
lemma isNormalSpeed_speedFn {ρ : StableRigidity.Heis n → ℝ} {O : Set (StableRigidity.Heis n)}
    (hD : IsDefFun (StableRigidity.pansuBall n) ρ O) {u : ℝ} (hu : u ∈ JacobiSpectrum.I)
    {ζ : JacobiSpectrum.V n} (hζ : ‖ζ‖ = 1) (W : StableRigidity.Heis n → StableRigidity.Heis n) :
    IsNormalSpeed (StableRigidity.pansuBall n) (pansuParam n (u, ζ)) (W (pansuParam n (u, ζ)))
      (speedFn (unitN ρ) W (pansuParam n (u, ζ))) := by
  have hu' := abs_lt_of_mem_I hu
  have hp := pansuParam_mem_frontier hu hζ
  have hN : unitN ρ (pansuParam n (u, ζ)) = Nm u ζ := by
    rw [unitN_eq_Nmod hD _ hp, ← toProd_ι, Nmod_ι hu' hζ]
  have hraw : rawN ρ (pansuParam n (u, ζ)) ≠ 0 :=
    rawN_ne_zero (hD.fderiv_ne _ (hD.frontier_subset hp))
  have hreg : (rawN ρ (pansuParam n (u, ζ))).1 ≠ 0 := by
    intro h0
    apply Nm_H_ne_zero hu' hζ
    rw [← hN, unitN, Prod.smul_fst, h0, smul_zero]
  rw [speedFn_unitN hraw]
  exact isNormalSpeed_of_isDefFun hD hp hreg _

/-- **The normal speed in the coordinates**: at `Ψ(u, ζ)` the normal speed of `v` is
`g₁(N, v)/|N_b|` with the model normal `N = (cos u e^{−2iu} ζ, sin u)` (frame coordinates, CKL-RIG
Proposition 2.1), `|N_b| = cos u`. -/
lemma isNormalSpeed_pansuParam {u : ℝ} (hu : u ∈ JacobiSpectrum.I) {ζ : JacobiSpectrum.V n}
    (hζ : ‖ζ‖ = 1) (v : StableRigidity.Heis n) :
    IsNormalSpeed (StableRigidity.pansuBall n) (pansuParam n (u, ζ)) v
      (g1pair (Heis.ofProd (pansuParam n (u, ζ))) (Nm u ζ) v / cos u) := by
  obtain ⟨ρ, O, hD⟩ := exists_isDefFun (Inv.isOpen_pansuBall (n := n)) (hasC2Boundary_pansuBall n)
  have hu' := abs_lt_of_mem_I hu
  have hN : unitN ρ (pansuParam n (u, ζ)) = Nm u ζ := by
    rw [unitN_eq_Nmod hD _ (pansuParam_mem_frontier hu hζ), ← toProd_ι, Nmod_ι hu' hζ]
  have h := isNormalSpeed_speedFn hD hu hζ (fun _ => v)
  rwa [speedFn, hN, norm_Nm_H hu' hζ] at h

/-- Every point `Ψ(u, ζ)`, `(u, ζ) ∈ I × S^{2n−1}`, lies on the unit Pansu sphere `𝒮`, off the
characteristic poles `z = 0`; `Ψ` is injective there and hits every non-characteristic point. -/
theorem pansuParam_bijOn (n : ℕ) :
    BijOn (pansuParam n) {p | p.1 ∈ JacobiSpectrum.I ∧ ‖p.2‖ = 1}
      {p ∈ StableRigidity.pansuSphere n | p.1 ≠ 0} := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun p hp => ?_⟩
  · obtain ⟨hu, hζ⟩ := hx
    refine ⟨pansuParam_mem_frontier (ζ := x.2) hu hζ, fun h0 => ?_⟩
    have := norm_pansuParam_fst (ζ := x.2) hu hζ
    rw [h0, norm_zero] at this
    exact (cos_pos_of_mem_Ioo hu).ne' this.symm
  · rw [← toProd_ι, ← toProd_ι] at hxy
    obtain ⟨h1, h2⟩ := ι_injective (abs_lt_of_mem_I hx.1) (abs_lt_of_mem_I hy.1)
      (by cases hxy' : ι x.1 x.2; cases hyy : ι y.1 y.2; rw [hxy', hyy] at hxy
          simp only [toProd, Prod.mk.injEq] at hxy; rw [hxy.1, hxy.2])
    exact Prod.ext h1 h2
  · obtain ⟨hp, hz⟩ := hp
    rw [StableRigidity.pansuSphere, ← surfP_eq_frontier] at hp
    obtain ⟨u, ζ, hu, hζ, e⟩ := surf_eq_ι (V := JacobiSpectrum.V n) (p := Heis.ofProd p) hp hz
    refine ⟨(u, ζ), ⟨abs_lt.mp hu, hζ⟩, ?_⟩
    rw [← toProd_ι, e]; rfl

/-- **The translation speeds** (CKL-JS §6, proof of Theorem 1.3): at `Ψ(u, ζ)`, `u ∈ I`, the
velocity at `τ = 0` of the left translations `τ ↦ (τv, τc) · Ψ(u, ζ)` (the one-parameter subgroup
`exp τ(v, c) = (τv, τc)`, generator `K_v + cT = (v, c − Im⟨z, v⟩)`) has normal speed
`transSpeed n c v (u, ζ) = c tan u + Re⟨v, ζ⟩`. -/
theorem isNormalSpeed_transSpeed (c : ℝ) (v : JacobiSpectrum.V n) {u : ℝ}
    (hu : u ∈ JacobiSpectrum.I) (ζ : JacobiSpectrum.Sph n) :
    IsNormalSpeed (StableRigidity.pansuBall n) (pansuParam n (u, ζ))
      (deriv (fun τ : ℝ => StableRigidity.heisMul ((τ : ℂ) • v, τ * c)
        (pansuParam n (u, ζ))) 0)
      (JacobiSpectrum.transSpeed n c v (u, ζ)) := by
  have hζ : ‖(ζ : JacobiSpectrum.V n)‖ = 1 := by simp
  set q := pansuParam n (u, ζ)
  -- the velocity `K_v + cT = (v, c + Im herm v z)`
  have hvel : deriv (fun τ : ℝ => StableRigidity.heisMul ((τ : ℂ) • v, τ * c) q) 0 =
      (v, c + (StableRigidity.herm v q.1).im) := by
    have e : (fun τ : ℝ => StableRigidity.heisMul ((τ : ℂ) • v, τ * c) q) =
        fun τ : ℝ => q + τ • ((v, c + (StableRigidity.herm v q.1).im) : StableRigidity.Heis n) := by
      funext τ
      simp only [StableRigidity.heisMul, herm_eq_inner, inner_smul_right, Complex.im_ofReal_mul]
      ext
      · simp [add_comm, Complex.coe_smul]
      · simp; ring
    rw [e]
    exact ((hasDerivAt_id (0 : ℝ)).smul_const _ |>.const_add q).deriv.trans (by simp)
  rw [hvel]
  have h := isNormalSpeed_pansuParam hu hζ (v, c + (StableRigidity.herm v q.1).im)
  convert h using 1
  -- the computation of CKL-JS §6
  have hc := (cos_pos_of_mem_Ioo hu).ne'
  simp only [JacobiSpectrum.transSpeed, q, ← toProd_ι, g1pair, Θ, Nm, nuH, ι, toProd,
    Heis.ofProd, herm_eq_inner]
  set A := inner ℂ v (ζ : JacobiSpectrum.V n) with hA
  have hA' : inner ℂ (ζ : JacobiSpectrum.V n) v = (starRingEnd ℂ) A := (inner_conj_symm _ _).symm
  simp only [rip, inner_smul_left, inner_smul_right, hA', smul_smul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, eJ_re, eJ_im, map_mul, Complex.conj_ofReal]
  rw [cos_neg, sin_neg, cos_neg, sin_neg, cos_two_mul, sin_two_mul, tan_eq_sin_div_cos]
  field_simp
  linear_combination (-2 * A.re * cos u) * sin_sq_add_cos_sq u

/-- **Sanity check of the normalization**: the dilation field `D = (z, 2t)` (generator of
`δ_{e^τ}`) has normal speed `1 + u tan u` at `Ψ(u, ζ)`, CKL-JS (5.6). -/
theorem isNormalSpeed_dilation {u : ℝ} (hu : u ∈ JacobiSpectrum.I) (ζ : JacobiSpectrum.Sph n) :
    IsNormalSpeed (StableRigidity.pansuBall n) (pansuParam n (u, ζ))
      (deriv (fun τ : ℝ => StableRigidity.heisDil (Real.exp τ) (pansuParam n (u, ζ))) 0)
      (1 + u * tan u) := by
  have hζ : ‖(ζ : JacobiSpectrum.V n)‖ = 1 := by simp
  set q := pansuParam n (u, ζ)
  have hvel : deriv (fun τ : ℝ => StableRigidity.heisDil (Real.exp τ) q) 0 = (q.1, 2 * q.2) := by
    have e : (fun τ : ℝ => StableRigidity.heisDil (Real.exp τ) q) =
        fun τ : ℝ => (Real.exp τ • q.1, Real.exp τ ^ 2 * q.2) := by
      funext τ
      simp [StableRigidity.heisDil, ← Complex.ofReal_exp, Complex.coe_smul]
    rw [e]
    have h1 : HasDerivAt (fun τ : ℝ => Real.exp τ • q.1) (Real.exp 0 • q.1) 0 :=
      (Real.hasDerivAt_exp 0).smul_const q.1
    have h2 : HasDerivAt (fun τ : ℝ => Real.exp τ ^ 2 * q.2)
        ((2 * Real.exp 0 ^ (2 - 1) * Real.exp 0) * q.2) 0 := by
      have := ((Real.hasDerivAt_exp 0).pow 2).mul_const q.2
      simpa using this
    rw [(h1.prodMk h2).deriv]
    simp
  rw [hvel]
  have h := isNormalSpeed_pansuParam hu hζ (q.1, 2 * q.2)
  convert h using 1
  have hc := (cos_pos_of_mem_Ioo hu).ne'
  simp only [q, ← toProd_ι, g1pair, Θ, Nm, nuH, ι, toProd, Heis.ofProd, tP_eq]
  simp only [rip, inner_smul_left, inner_smul_right, smul_smul, inner_self_eq_norm_sq_to_K, hζ,
    Complex.ofReal_one, one_pow]
  simp only [Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, eJ_re, eJ_im, map_mul, Complex.conj_ofReal]
  simp only [RCLike.ofReal_one, Complex.ofReal_one, one_pow, Complex.one_re, Complex.one_im]
  rw [cos_neg, sin_neg, cos_neg, sin_neg, cos_two_mul, sin_two_mul, tan_eq_sin_div_cos]
  field_simp
  linear_combination (-cos u - 2 * cos u ^ 3) * sin_sq_add_cos_sq u

/-! ### The Jacobi form only sees `I × S^{2n−1}`; it is the chart-model form `Slice.Qmodel` -/

/-- Two `C¹` functions that agree on `I × S^{2n−1}` have the same Jacobi form. -/
lemma jacobiForm_congr {φ ψ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ)
    (h : ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n, φ (u, ζ) = ψ (u, ζ)) :
    JacobiSpectrum.jacobiForm n φ = JacobiSpectrum.jacobiForm n ψ := by
  have hd : Differentiable ℝ (φ - ψ) := hφ.sub hψ
  have h0 : ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n, (φ - ψ) (u, ζ) = 0 :=
    fun u hu ζ => by simp [h u hu ζ]
  have hdu := du_eq_zero_of_eqOn hd h0
  have hξ := fderiv_ξ_eq_zero_of_eqOn hd h0
  have hfd : ∀ p, fderiv ℝ (φ - ψ) p = fderiv ℝ φ p - fderiv ℝ ψ p :=
    fun p => fderiv_sub (hφ p) (hψ p)
  have hae : ∀ᵐ p ∂(JacobiSpectrum.μ n), p.1 ∈ JacobiSpectrum.I :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  unfold JacobiSpectrum.jacobiForm
  refine integral_congr_ae ?_
  filter_upwards [hae] with p hp
  have e1 : JacobiSpectrum.du φ (p.1, p.2) = JacobiSpectrum.du ψ (p.1, p.2) := by
    have := hdu p.1 hp p.2
    rw [JacobiSpectrum.du, hfd, sub_apply, sub_eq_zero] at this
    exact this
  have e2 : JacobiSpectrum.gradbNorm φ (p.1, p.2) = JacobiSpectrum.gradbNorm ψ (p.1, p.2) := by
    unfold JacobiSpectrum.gradbNorm
    congr 1
    refine ContinuousLinearMap.ext fun w => ?_
    have := hξ p.1 hp p.2 w w.2
    rw [hfd, sub_apply, sub_eq_zero] at this
    exact this
  rw [e1, e2, h p.1 hp p.2]

section CR

attribute [local instance] InnerProductSpace.complexToReal

/-- `|∇_bφ|(u, ζ) = |CR.horGrad φ(u, ·)|(ζ)` on the unit sphere, for `C¹` functions. -/
lemma gradbNorm_eq_of_contDiff {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : ContDiff ℝ 1 φ) (u : ℝ)
    {ζ : JacobiSpectrum.V n} (hζ : ‖ζ‖ = 1) :
    JacobiSpectrum.gradbNorm φ (u, ζ) = ‖CR.horGrad (fun x => φ (u, x)) ζ‖ := by
  set h := CR.horGrad (fun x => φ (u, x)) ζ
  have hmem : h ∈ JacobiSpectrum.ξ ζ := mem_ξ_iff.2 (CR.horGrad_mem_xi _ hζ)
  have hs : HasFDerivAt (fun y => φ (u, y))
      ((fderiv ℝ φ (u, ζ)).comp (ContinuousLinearMap.inr ℝ ℝ (JacobiSpectrum.V n))) ζ :=
    ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp ζ
      ((hasFDerivAt_const u ζ).prodMk (hasFDerivAt_id ζ))
  have hval : ∀ Y : JacobiSpectrum.ξ ζ,
      ((fderiv ℝ φ (u, ζ)).comp ((ContinuousLinearMap.inr ℝ ℝ (JacobiSpectrum.V n)).comp
        (JacobiSpectrum.ξ ζ).subtypeL)) Y = inner ℝ h (Y : JacobiSpectrum.V n) := by
    intro Y
    rw [CR.inner_horGrad (mem_ξ_iff.1 Y.2), hs.fderiv]
    rfl
  unfold JacobiSpectrum.gradbNorm
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun Y => ?_
    rw [hval, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (le_of_eq rfl)
  · have := ContinuousLinearMap.le_opNorm ((fderiv ℝ φ (u, ζ)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (JacobiSpectrum.V n)).comp
          (JacobiSpectrum.ξ ζ).subtypeL)) ⟨h, hmem⟩
    have hn : ‖(⟨h, hmem⟩ : JacobiSpectrum.ξ ζ)‖ = ‖h‖ := rfl
    rw [hval, Real.norm_eq_abs, real_inner_self_eq_norm_sq, hn,
      abs_of_nonneg (sq_nonneg _)] at this
    nlinarith [norm_nonneg h, norm_nonneg ((fderiv ℝ φ (u, ζ)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (JacobiSpectrum.V n)).comp
          (JacobiSpectrum.ξ ζ).subtypeL))]

end CR

/-- Fubini for continuous integrands on `I × S^{2n−1}`. -/
lemma integral_μ_eq {G : ℝ × JacobiSpectrum.Sph n → ℝ} (hG : Continuous G) :
    ∫ p, G p ∂JacobiSpectrum.μ n = ∫ u in Ioo (-(π / 2)) (π / 2),
      ∫ ζ, G (u, ζ) ∂JacobiSpectrum.sphereMeasure n := by
  have hK : IsCompact (Icc (-(π / 2)) (π / 2) ×ˢ (univ : Set (JacobiSpectrum.Sph n))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have : IsFiniteMeasure (JacobiSpectrum.μ n) := by
    unfold JacobiSpectrum.μ JacobiSpectrum.I
    infer_instance
  have hae : ∀ᵐ p ∂(JacobiSpectrum.μ n), p.1 ∈ JacobiSpectrum.I :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hint : Integrable G (JacobiSpectrum.μ n) := by
    refine Integrable.of_bound hG.aestronglyMeasurable C ?_
    filter_upwards [hae] with p hp
    exact hC p ⟨Ioo_subset_Icc_self hp, mem_univ _⟩
  rw [JacobiSpectrum.μ, integral_prod _ hint]
  rfl

/-- **The two transcriptions of CKL-JS (3.6) agree**: for `φ ∈ C¹(ℝ × ℂⁿ)`,
`JacobiSpectrum.jacobiForm` is the development's `Slice.Qmodel` (with Lebesgue measure on `ℂⁿ`,
which is the additive Haar measure of the orthonormal basis `ballONB`). -/
lemma jacobiForm_eq_Qmodel {φ : ℝ → JacobiSpectrum.V n → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    JacobiSpectrum.jacobiForm n (Function.uncurry φ) =
      Slice.Qmodel (letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) :=
        InnerProductSpace.complexToReal; (ballONB n).toBasis.addHaar) φ := by
  rw [ballONB_addHaar_eq_volume, Slice.Qmodel, finrank_euclideanSpace_fin,
    intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
  set G : ℝ × JacobiSpectrum.Sph n → ℝ := fun p => Slice.jacobiDensity n φ p.1 p.2
  have hG : Continuous G := (Slice.continuous_jacobiDensity n hφ).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have e : JacobiSpectrum.jacobiForm n (Function.uncurry φ) = ∫ p, G p ∂JacobiSpectrum.μ n := by
    unfold JacobiSpectrum.jacobiForm
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [G, Slice.jacobiDensity]
    rw [gradbNorm_eq_of_contDiff hφ p.1 (by simp), Slice.dU_eq hφ]
    rfl
  rw [e, integral_μ_eq hG]
  rfl

/-! ### The normal speed of a field vanishing near the poles, in the coordinates -/

/-- `pullφ φ_W` is the normal speed of `W` at `Ψ(u, ζ)`. -/
lemma isNormalSpeed_pullφ {ρ : StableRigidity.Heis n → ℝ} {O : Set (StableRigidity.Heis n)}
    (hD : IsDefFun (StableRigidity.pansuBall n) ρ O) {u : ℝ} (hu : u ∈ JacobiSpectrum.I)
    {ζ : JacobiSpectrum.V n} (hζ : ‖ζ‖ = 1) (W : StableRigidity.Heis n → StableRigidity.Heis n) :
    IsNormalSpeed (StableRigidity.pansuBall n) (pansuParam n (u, ζ)) (W (pansuParam n (u, ζ)))
      (pullφ (speedFn (unitN ρ) W) u ζ) := by
  have hr : 0 < u + π / 2 := by linarith [hu.1]
  have hw : (u + π / 2) • ζ ∈ (bigDom : Set (JacobiSpectrum.V n)) := by
    rw [bigDom, mem_ofPred_eq, norm_smul, hζ, mul_one, Real.norm_of_nonneg hr.le]
    exact ⟨hr, by linarith [hu.2]⟩
  have hpol : polarB ((u + π / 2) • ζ) = (u, ζ) := by
    rw [polarB_smul hr hζ]; simp
  have e := pullφ_polarB (f := speedFn (unitN ρ) W) hw
  rw [hpol] at e
  rw [e, meridB, hpol, merid, toProd_ι]
  exact isNormalSpeed_speedFn hD hu hζ W

/-- **Existence of the coordinate normal speed**: a `C¹` field vanishing near the poles of `𝒮` has a
`C¹` normal speed `φ` on `ℝ × ℂⁿ` in the coordinates `(u, ζ) ∈ I × S^{2n−1}`. -/
theorem exists_isNormalSpeed (hn : 2 ≤ n) {W : StableRigidity.Heis n → StableRigidity.Heis n}
    (hW : ContDiff ℝ 1 W)
    (hW0 : ∃ ε > 0, ∀ p ∈ StableRigidity.pansuSphere n, ‖p.1‖ < ε → W p = 0) :
    ∃ φ : ℝ × JacobiSpectrum.V n → ℝ, ContDiff ℝ 1 φ ∧
      ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n,
        IsNormalSpeed (StableRigidity.pansuBall n)
          (pansuParam n (u, ζ)) (W (pansuParam n (u, ζ)))
          (φ (u, ζ)) := by
  obtain ⟨ε, hε, hvan⟩ := hW0
  obtain ⟨ρ, O, hD⟩ := exists_isDefFun (Inv.isOpen_pansuBall (n := n)) (hasC2Boundary_pansuBall n)
  set δ := min ε (1 / 2) / 2
  have hδ : 0 < δ := by positivity
  have hδ' : δ ≤ 1 / 4 := by have := min_le_right ε (1 / 2); simp only [δ]; linarith
  have h2δ : 2 * δ ≤ ε := by have := min_le_left ε (1 / 2); simp only [δ]; linarith
  obtain ⟨-, -, hφ⟩ := hessF_eq_Qmodel hn hD hW hδ hδ'
    (fun p hp hp' => hvan p hp (by linarith))
  exact ⟨_, hφ, fun u hu ζ => isNormalSpeed_pullφ hD hu (by simp) W⟩

/-! ### CKL-JS Corollary 1.2 for variations whose velocity vanishes near the poles -/

lemma derivs_sub_const_mul {P V : ℝ → ℝ} {a c d : ℝ} (k : ℝ)
    (hP0 : ∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ P τ) (hV0 : ∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ V τ)
    (hP1 : HasDerivAt P a 0) (hP2 : HasDerivAt (deriv P) c 0) (hV2 : HasDerivAt (deriv V) d 0) :
    (∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ (fun τ => P τ - k * V τ) τ) ∧
      deriv (fun τ => P τ - k * V τ) 0 = a - k * deriv V 0 ∧
      HasDerivAt (deriv (fun τ => P τ - k * V τ)) (c - k * d) 0 := by
  have hderiv : deriv (fun τ => P τ - k * V τ) =ᶠ[𝓝 0] fun τ => deriv P τ - k * deriv V τ := by
    filter_upwards [hP0, hV0] with τ h1 h2
    rw [deriv_fun_sub h1 (h2.const_mul _), deriv_const_mul _ h2]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hP0, hV0] with τ h1 h2
    exact h1.sub (h2.const_mul _)
  · rw [hderiv.eq_of_nhds, hP1.deriv]
  · exact (hP2.sub (hV2.const_mul k)).congr_of_eventuallyEq hderiv

/-- **The second variation of `P_H − 2nV` at the unit Pansu sphere is the Jacobi form**
(CKL-JS Corollary 1.2, (1.2), for jointly smooth families `Ψ` with `Ψ₀ = Id` whose velocity
`W = ∂_τΨ|₀` vanishes on `𝒮 ∩ {|z| < ε}`, a neighbourhood in `𝒮` of the characteristic poles
`(0, ±π/4)`): `τ ↦ (P_H − 2nV)(Ψ_τ 𝔅)` is differentiable near `0`, its derivative vanishes at `0`
(`𝒮` is stationary) and has derivative `Q[φ]` at `0`, where `φ` is any `C¹` function on `ℝ × ℂⁿ`
equal on `I × S^{2n−1}` to the normal speed of `W` in the coordinates `Ψ(u, ζ)` (such `φ` exist:
`exists_isNormalSpeed`). -/
theorem hasDerivAt_energyAlong (hn : 2 ≤ n)
    {Ψ : ℝ → StableRigidity.Heis n → StableRigidity.Heis n}
    (hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ)) (hΨ0 : Ψ 0 = id)
    (hpole : ∃ ε > 0, ∀ p ∈ StableRigidity.pansuSphere n, ‖p.1‖ < ε →
      deriv (fun τ => Ψ τ p) 0 = 0)
    {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφΨ : ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n,
      IsNormalSpeed (StableRigidity.pansuBall n) (pansuParam n (u, ζ))
        (deriv (fun τ => Ψ τ (pansuParam n (u, ζ))) 0) (φ (u, ζ))) :
    (∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ (energyAlong n Ψ) τ) ∧
      deriv (energyAlong n Ψ) 0 = 0 ∧
      HasDerivAt (deriv (energyAlong n Ψ)) (JacobiSpectrum.jacobiForm n φ) 0 := by
  obtain ⟨ε, hε, hvan⟩ := hpole
  have hn' : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  have hΩ := Inv.isOpen_pansuBall (n := n)
  have hb := Inv.isBounded_pansuBall (n := n)
  obtain ⟨ρ, O, hD⟩ := exists_isDefFun hΩ (hasC2Boundary_pansuBall n)
  set δ := min ε (1 / 2) / 2
  have hδ : 0 < δ := by positivity
  have hδ' : δ ≤ 1 / 4 := by have := min_le_right ε (1 / 2); simp only [δ]; linarith
  have h2δ : 2 * δ ≤ ε := by have := min_le_left ε (1 / 2); simp only [δ]; linarith
  set σ := ballPart (n := n) hδ hδ'
  set b := σ.cbasis rfl
  set W := Var.vel Ψ with hWdef
  have hW : ContDiff ℝ ∞ W := Var.contDiff_vel hΨ
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by simp)
  have hW2 : ContDiff ℝ 2 W := hW.of_le (by simp)
  have hA1 : ContDiff ℝ 1 (Var.acc Ψ) := (Var.contDiff_acc hΨ).of_le (by simp)
  have hN : IsUnitNormal (frontier (StableRigidity.pansuBall n)) (ballAtlas n) (unitN ρ) :=
    isUnitNormal_unitN hD _
  have hFV := σ.firstVariation hn' rfl hN
  have hH := ballAtlas_HZeroEq_unitN hD
  obtain ⟨hP0, hP1, hP2⟩ := Var.hasDerivAt_perimeterAlong hn hΩ hb hD σ b hΨ hΨ0
  obtain ⟨hV0, hV1, hV2⟩ := Var.hasDerivAt_volumeAlong hΩ hb hD σ b hΨ hΨ0
  obtain ⟨hdiff, hd1, hd2⟩ := derivs_sub_const_mul (2 * (n : ℝ)) hP0 hV0 hP1 hP2 hV2
  change (∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ (energyAlong n Ψ) τ) at hdiff
  change deriv (energyAlong n Ψ) 0 = _ at hd1
  change HasDerivAt (deriv (energyAlong n Ψ)) _ 0 at hd2
  -- the Hessian is the Jacobi form of the coordinate speed
  obtain ⟨hQ, -, hφ'⟩ := hessF_eq_Qmodel hn hD hW1 hδ hδ'
    (fun p hp hp' => hvan p hp (by linarith))
  have hcongr : JacobiSpectrum.jacobiForm n φ =
      JacobiSpectrum.jacobiForm n (Function.uncurry (pullφ (speedFn (unitN ρ) W))) := by
    refine jacobiForm_congr (hφ.differentiable one_ne_zero) (hφ'.differentiable one_ne_zero)
      fun u hu ζ => ?_
    exact isNormalSpeed_unique hΩ (hφΨ u hu ζ) (isNormalSpeed_pullφ hD hu (by simp) W)
  refine ⟨hdiff, ?_, ?_⟩
  · rw [hd1, hV1.deriv, hFV.deltaP_eq hH hW1, sub_self]
  · convert hd2 using 1
    rw [hcongr, jacobiForm_eq_Qmodel hφ', ← hQ, σ.hessF_self hn' hN _ hW2,
      hFV.deltaP_eq hH hA1]
    ring

/-- Non-vacuity of `hasDerivAt_energyAlong`: for every such family a coordinate speed `φ` exists. -/
theorem exists_hasDerivAt_energyAlong (hn : 2 ≤ n)
    {Ψ : ℝ → StableRigidity.Heis n → StableRigidity.Heis n}
    (hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ)) (hΨ0 : Ψ 0 = id)
    (hpole : ∃ ε > 0, ∀ p ∈ StableRigidity.pansuSphere n, ‖p.1‖ < ε →
      deriv (fun τ => Ψ τ p) 0 = 0) :
    ∃ φ : ℝ × JacobiSpectrum.V n → ℝ, ContDiff ℝ 1 φ ∧
      (∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n,
        IsNormalSpeed (StableRigidity.pansuBall n) (pansuParam n (u, ζ))
          (deriv (fun τ => Ψ τ (pansuParam n (u, ζ))) 0) (φ (u, ζ))) ∧
      HasDerivAt (deriv (energyAlong n Ψ)) (JacobiSpectrum.jacobiForm n φ) 0 := by
  obtain ⟨φ, hφ, hφΨ⟩ := exists_isNormalSpeed hn (W := Var.vel Ψ)
    ((Var.contDiff_vel hΨ).of_le (by simp)) hpole
  exact ⟨φ, hφ, hφΨ, (hasDerivAt_energyAlong hn hΨ hΨ0 hpole hφ hφΨ).2.2⟩

/-- **CKL-JS Corollary 1.2 along volume-preserving variations**: for a volume-preserving variation
of the unit Pansu ball whose velocity vanishes near the poles, `P''(0) = Q[φ]` (and `P'(0) = 0`),
`φ` the coordinate normal speed of the velocity. -/
theorem hasDerivAt_perimeterAlong_of_vp (hn : 2 ≤ n)
    {Ψ : ℝ → StableRigidity.Heis n → StableRigidity.Heis n}
    (hΨ : StableRigidity.IsVolumePreservingVariation (StableRigidity.pansuBall n) Ψ)
    (hpole : ∃ ε > 0, ∀ p ∈ StableRigidity.pansuSphere n, ‖p.1‖ < ε →
      deriv (fun τ => Ψ τ p) 0 = 0)
    {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφΨ : ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n,
      IsNormalSpeed (StableRigidity.pansuBall n) (pansuParam n (u, ζ))
        (deriv (fun τ => Ψ τ (pansuParam n (u, ζ))) 0) (φ (u, ζ))) :
    (∀ᶠ τ in 𝓝 0,
        DifferentiableAt ℝ (StableRigidity.perimeterAlong (StableRigidity.pansuBall n) Ψ) τ) ∧
      deriv (StableRigidity.perimeterAlong (StableRigidity.pansuBall n) Ψ) 0 = 0 ∧
      HasDerivAt (deriv (StableRigidity.perimeterAlong (StableRigidity.pansuBall n) Ψ))
        (JacobiSpectrum.jacobiForm n φ) 0 := by
  obtain ⟨hs, h0, hv⟩ := hΨ
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_energyAlong hn hs h0 hpole hφ hφΨ
  -- `energyAlong = P − const` near `0`
  have hEP : energyAlong n Ψ =ᶠ[𝓝 0] fun τ =>
      StableRigidity.perimeterAlong (StableRigidity.pansuBall n) Ψ τ -
        2 * n * (volume (StableRigidity.pansuBall n)).toReal := by
    filter_upwards [hv] with τ hτ
    simp only [energyAlong]
    rw [hτ]
  have hd : ∀ᶠ τ in 𝓝 0, deriv (energyAlong n Ψ) τ =
      deriv (StableRigidity.perimeterAlong (StableRigidity.pansuBall n) Ψ) τ := by
    filter_upwards [hEP.eventually_nhds] with τ hτ
    have hτ' : energyAlong n Ψ =ᶠ[𝓝 τ] fun τ =>
        StableRigidity.perimeterAlong (StableRigidity.pansuBall n) Ψ τ -
          2 * n * (volume (StableRigidity.pansuBall n)).toReal := hτ
    rw [hτ'.deriv_eq, deriv_sub_const]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1, hEP.eventually_nhds] with τ hτ hτ'
    have hτ'' : energyAlong n Ψ =ᶠ[𝓝 τ] fun τ =>
        StableRigidity.perimeterAlong (StableRigidity.pansuBall n) Ψ τ -
          2 * n * (volume (StableRigidity.pansuBall n)).toReal := hτ'
    have := (hτ.congr_of_eventuallyEq hτ''.symm).add_const
      (2 * n * (volume (StableRigidity.pansuBall n)).toReal)
    simpa using this
  · rw [← hd.self_of_nhds, h2]
  · exact h3.congr_of_eventuallyEq (hd.mono fun τ hτ => hτ.symm)
/-- The hypotheses of `hasDerivAt_perimeterAlong_of_vp` are satisfiable (by the trivial variation;
for every such variation a coordinate speed exists, `exists_isNormalSpeed`). -/
example : StableRigidity.IsVolumePreservingVariation (StableRigidity.pansuBall n)
      (fun _ => id) ∧
    ∃ ε > 0, ∀ p ∈ StableRigidity.pansuSphere n, ‖p.1‖ < ε →
      deriv (fun _ : ℝ => (id p : StableRigidity.Heis n)) 0 = 0 :=
  ⟨⟨contDiff_snd, rfl, Eventually.of_forall fun _ => by simp⟩,
    1, one_pos, fun p _ _ => deriv_const _ _⟩

end PansuC2.Spectrum
