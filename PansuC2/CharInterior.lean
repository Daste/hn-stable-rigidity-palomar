/-
density of the noncharacteristic part (context, the characterization of Pansu spheres by zero centre energy): on every `C²` hypersurface the noncharacteristic
part is dense, i.e. the characteristic set has empty interior.

Formal version. A `C²` hypersurface is, near each point, the image of a `C²` immersion
`ψ : E → ℍⁿ ≅ V × ℝ` with `dim_ℝ E = 2n`. A point `ψ(y)` is characteristic iff
`T_{ψ(y)}Σ = 𝒟`, i.e. iff `Θ(dψ_y v) = 0` for all `v` (the image of `dψ_y` has dimension `2n`
= `dim 𝒟`). "The characteristic set contains a neighbourhood of `ψ(x)`" therefore means:
`Θ(dψ_y v) = 0` for all `v` and all `y` near `x`. We show that this is impossible.

The proof is the usual one (`Θ|_U = 0 ⇒ dΘ|_U = 0`, but `dΘ(X,JX) = 2|X|² ≠ 0`), done in the
chart: differentiating `Θ(dψ v) ≡ 0` in the direction `w` and antisymmetrizing (second derivatives
of `ψ` are symmetric) gives `⟨J dψ_z w, dψ_z v⟩ = 0`, while `dψ_z` (the `z`-part of `dψ`) is onto `V`.
-/
module

public import PansuC2.Regularity

@[expose] public section

open Complex Filter Topology

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The contact form on coordinate vectors, at a point given in coordinates. -/
def Θc (p : V × ℝ) (v : V × ℝ) : ℝ := v.2 + rip (I • p.1) v.1

lemma Θc_eq (p : Heis V) (v : V × ℝ) : Θc (Heis.toProd p) v = Heis.Θ p v := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along the line `s ↦ x + s w`, the derivative of `s ↦ dψ_{x+sw} v` is `D²ψ(x)(w, v)`. -/
lemma hasDerivAt_fderiv_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : E → F} {x : E}
    (hψ : ContDiffAt ℝ 2 ψ x) (v w : E) :
    HasDerivAt (fun s : ℝ => fderiv ℝ ψ (x + s • w) v) (fderiv ℝ (fderiv ℝ ψ) x w v) 0 := by
  have hc : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hl0 : (fun s : ℝ => x + s • w) 0 = x := by simp
  have h1 := hc.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [← hl0] at h1
  have := h1.comp_hasDerivAt (0 : ℝ) hl
  simp only [hl0] at this
  refine HasDerivAt.congr_deriv this ?_
  simp

/-- The line derivative of `y ↦ Θ(dψ_y v)` along `w`:
`D²ψ_t(w,v) + ⟨Jψ_z, D²ψ_z(w,v)⟩ + ⟨J dψ_z(w), dψ_z(v)⟩`. -/
lemma hasDerivAt_theta_line {ψ : E → V × ℝ} {x : E} (hψ : ContDiffAt ℝ 2 ψ x) (v w : E) :
    HasDerivAt (fun s : ℝ => Θc (ψ (x + s • w)) (fderiv ℝ ψ (x + s • w) v))
      ((fderiv ℝ (fderiv ℝ ψ) x w v).2 + (rip (I • (ψ x).1) (fderiv ℝ (fderiv ℝ ψ) x w v).1 +
        rip (I • (fderiv ℝ ψ x w).1) (fderiv ℝ ψ x v).1)) 0 := by
  have hd : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hA := hasDerivAt_fderiv_line hψ v w
  have hP : HasDerivAt (fun s : ℝ => ψ (x + s • w)) (fderiv ℝ ψ x w) 0 := by
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • w) := by simpa using hd.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hl
  have hA1 := (ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA
  have hA2 := (ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA
  have hP1 := ((ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hP).const_smul I
  have hr := hasDerivAt_rip hP1 hA1
  have hg := hA2.add hr
  refine HasDerivAt.congr_deriv hg ?_
  simp [add_comm, add_left_comm, add_assoc]

/-- Differentiating `Θ(dψ_y v) ≡ 0` along `w`: `⟨J dψ_z(w), dψ_z(v)⟩ + (terms symmetric in v,w) = 0`. -/
lemma theta_derivative {ψ : E → V × ℝ} {x : E} (hψ : ContDiffAt ℝ 2 ψ x)
    (hhor : ∀ᶠ y in 𝓝 x, ∀ v, Θc (ψ y) (fderiv ℝ ψ y v) = 0) (v w : E) :
    (fderiv ℝ (fderiv ℝ ψ) x w v).2 + (rip (I • (ψ x).1) (fderiv ℝ (fderiv ℝ ψ) x w v).1 +
      rip (I • (fderiv ℝ ψ x w).1) (fderiv ℝ ψ x v).1) = 0 := by
  have hg := hasDerivAt_theta_line hψ v w
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), Θc (ψ (x + s • w)) (fderiv ℝ ψ (x + s • w) v) = 0 := by
    have ht : Tendsto (fun s : ℝ => x + s • w) (𝓝 0) (𝓝 x) := by
      have := hl.continuousAt.tendsto; simpa using this
    filter_upwards [ht.eventually hhor] with s hs
    exact hs v
  have h0 : HasDerivAt (fun s : ℝ => Θc (ψ (x + s • w)) (fderiv ℝ ψ (x + s • w) v)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  exact hg.unique h0

/-- density of the noncharacteristic part: no open piece of a `C²` hypersurface (given by a `C²` immersion `ψ` of an
open set of a `2n`-dimensional space) consists of characteristic points. -/
theorem char_interior [FiniteDimensional ℂ V] (hV : 0 < Module.finrank ℂ V)
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {ψ : E → V × ℝ} {x : E} (hψ : ContDiffAt ℝ 2 ψ x)
    (hinj : Function.Injective (fderiv ℝ ψ x))
    (hhor : ∀ᶠ y in 𝓝 x, ∀ v, Θc (ψ y) (fderiv ℝ ψ y v) = 0) : False := by
  set D := fderiv ℝ ψ x
  have hsym := hψ.isSymmSndFDerivAt (by simp [minSmoothness])
  -- `⟨J dψ_z w, dψ_z v⟩ = 0` for all `v, w`
  have key : ∀ v w, rip (I • (D w).1) (D v).1 = 0 := by
    intro v w
    have h1 := theta_derivative hψ hhor v w
    have h2 := theta_derivative hψ hhor w v
    rw [hsym w v] at h1
    have h3 : rip (I • (D v).1) (D w).1 = -rip (I • (D w).1) (D v).1 := by
      rw [rip_I_left, rip_comm]
    rw [h3] at h2
    linarith
  -- `dψ_z` is injective, hence onto `V` (dimension count)
  let L : E →ₗ[ℝ] V := (LinearMap.fst ℝ V ℝ).comp (D : E →ₗ[ℝ] V × ℝ)
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv1 : (D v).1 = 0 := hv
    have hΘ : Θc (ψ x) (D v) = 0 := hhor.self_of_nhds v
    simp only [Θc, hv1, rip_zero_right, add_zero] at hΘ
    apply hinj
    rw [map_zero]
    exact Prod.ext hv1 hΘ
  have hdim : Module.finrank ℝ E = Module.finrank ℝ V := by
    rw [hE, finrank_real_of_complex]
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hLinj
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := hLsurj a
  obtain ⟨v, hv⟩ := hLsurj (I • a)
  have hw' : (D w).1 = a := hw
  have hv' : (D v).1 = I • a := hv
  have := key v w
  rw [hw', hv', rip_self, norm_smul, norm_I, one_mul] at this
  exact ha (norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this))

/-- Non-vacuity of the hypothesis shape: the (non-characteristic) vertical hyperplane `{x₁ = 0}`
in `ℍ¹` is parametrized by the `C²` immersion `(y, t) ↦ (iy, t)`, which satisfies all hypotheses of
`char_interior` except horizontality (`Θ(∂_t) = 1`). -/
example : Θc ((I * (0 : ℝ) : ℂ), (0 : ℝ)) ((0 : ℂ), (1 : ℝ)) = 1 := by simp [Θc]

end PansuC2
