/-
The shape endomorphism of a chart at a noncharacteristic point (CKL-JS Proposition 2.9, the `C³` route).

At `y` with `N_H ≠ 0`, write `ν = ν_H`, `ν̃ = hor(φ, ν)` (the horizontal normal as a coordinate vector),
`Z = Jν`, `α = N_T/|N_H|`, `D = Dφ(y)`. The endomorphism `T` of `E` (`shapeEnd`) is
`T v = lift(Dν[v]) + ζ(v) e₀`, `ζ(v) = −⟨J (Dv)_z, ν⟩`, `D e₀ = (−αν, 1 + α⟨Jz, ν⟩)` (the tangent vector with
frame coordinates `(−αν, 1)`). It is the tangential part of `D ν̃`:

* `fderiv_nuHor_eq`: `D(ν̃∘φ)[v] = D(T v) + αζ(v) ν̃`;
* `trace_shapeEnd`: `tr T = H₀`;
* `tangency_antisymm` (the tangency condition `g₁(N, Dφ v) = 0`, differentiated and antisymmetrized; this
  is where `[X_j, Y_j] = −2T` enters):
  `⟨Dν[w], (Dv)_z⟩ − ⟨Dν[v], (Dw)_z⟩ + Dα[w]θ(v) − Dα[v]θ(w) + 2α⟨J(Dw)_z, (Dv)_z⟩ = 0`;
* `trace_shapeEnd_sq`: `tr T² = |𝔖|² + 2Zα + (6 − 2n)α²`.
-/
module

public import PansuC2.ChartPartition
public import PansuC2.LocalPairing
public import PansuC2.ModelSanity
public import PansuC2.WeakCalculus

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff
open Matrix (vecCons)

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### Projection onto `𝒟 ∩ TΣ` -/

section Proj

/-- The orthogonal projection of `V` onto `horSpace M = M_H^⊥`. -/
def projH (M : V × ℝ) : V →ₗ[ℝ] horSpace M where
  toFun x := ⟨x - (rip x M.1 / ‖M.1‖ ^ 2) • M.1, by
    rw [mem_horSpace, rip_sub_right, rip_rsmul_right, rip_self, rip_comm]
    by_cases h : ‖M.1‖ = 0
    · rw [norm_eq_zero.mp h]; simp
    · field_simp; ring⟩
  map_add' x x' := by
    ext; simp only [Submodule.coe_add, rip_add_left, add_div, add_smul]; abel
  map_smul' r x := by
    ext; simp only [Submodule.coe_smul, RingHom.id_apply, rip_rsmul_left, smul_sub, smul_smul,
      mul_div_assoc]

lemma projH_apply (M : V × ℝ) (x : V) :
    (projH M x : V) = x - (rip x M.1 / ‖M.1‖ ^ 2) • M.1 := rfl

lemma projH_of_mem {M : V × ℝ} {x : V} (hx : rip M.1 x = 0) : (projH M x : V) = x := by
  rw [projH_apply, rip_comm, hx, zero_div, zero_smul, sub_zero]

lemma rip_projH_of_mem {M : V × ℝ} (x : V) {X : V} (hX : rip M.1 X = 0) :
    rip (projH M x : V) X = rip x X := by
  rw [projH_apply, rip_sub_left, rip_rsmul_left, hX, mul_zero, sub_zero]

end Proj

/-! ### The data at a point -/

section Point

variable [FiniteDimensional ℝ E] (ch : C2Chart E S) (N : V × ℝ → V × ℝ)

/-- `ζ(v) = −⟨J (Dφ v)_z, ν⟩` (so that `horD(Dφ v, ν) = (0, ζ v)`). -/
def zetaL (y : E) : E →ₗ[ℝ] ℝ where
  toFun v := -rip (I • (fderiv ℝ ch.φ y v).1) (nuC ch N y)
  map_add' v w := by simp only [map_add, Prod.fst_add, smul_add, rip_add_left]; ring
  map_smul' r v := by
    simp only [map_smul, Prod.smul_fst, smul_comm (I : ℂ) r, rip_rsmul_left, RingHom.id_apply,
      smul_eq_mul]; ring

/-- `α = N_T/|N_H|` at `φ(y)`. -/
def alphaN (y : E) : ℝ := (N (ch.φ y)).2 / ‖(N (ch.φ y)).1‖

/-- The coordinate vector with frame coordinates `(−αν, 1)`. -/
def u0C (y : E) : V × ℝ :=
  (-(alphaN ch N y) • nuC ch N y, 1 + alphaN ch N y * rip (I • (ch.φ y).1) (nuC ch N y))

/-- A chart vector `e₀` with `Dφ e₀ = u₀`. -/
def e0C (y : E) : E := Function.invFun (fderiv ℝ ch.φ y) (u0C ch N y)

/-- **The shape endomorphism** `T v = lift(Dν[v]) + ζ(v) e₀`. -/
def shapeEnd (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) {y : E}
    (hy : y ∈ ch.U) : E →ₗ[ℝ] E :=
  liftLin hE hN hy ∘ₗ projH (N (ch.φ y)) ∘ₗ (fderiv ℝ (nuC ch N) y : E →ₗ[ℝ] V) +
    (zetaL ch N y).smulRight (e0C ch N y)

variable {ch N}

lemma alphaC_eq_alphaN (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    alphaC ch N y = alphaN ch N y :=
  tan_tiltOf_eq (hN.unit _ (ch.mapsTo hy))

lemma nuC_smul_eq {y : E} (hreg : (N (ch.φ y)).1 ≠ 0) :
    (N (ch.φ y)).1 = ‖(N (ch.φ y)).1‖ • nuC ch N y := by
  rw [nuC, nuOf_eq_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]

lemma rip_I_nuC_nuC (y : E) (r : ℝ) : rip (I • (r • nuC ch N y)) (nuC ch N y) = 0 := by
  rw [smul_comm, rip_rsmul_left, rip_I_self, mul_zero]

lemma fderiv_e0C (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    fderiv ℝ ch.φ y (e0C ch N y) = u0C ch N y := by
  apply Function.invFun_eq
  have hmem : u0C ch N y ∈ LinearMap.ker (g1Lin (ch.φ y) (N (ch.φ y))) := by
    have hn : ‖(N (ch.φ y)).1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    have hΘ : Θc (ch.φ y) (u0C ch N y) = 1 := by
      simp only [Θc, u0C, rip_rsmul_right]; ring
    have h1 : rip (N (ch.φ y)).1 (u0C ch N y).1 = -(N (ch.φ y)).2 := by
      simp only [u0C]
      have hν : ‖nuC ch N y‖ = 1 := norm_nuOf hreg
      rw [rip_rsmul_right, nuC_smul_eq hreg, rip_rsmul_left, rip_self, hν, alphaN]
      field_simp
    rw [LinearMap.mem_ker, g1Lin_apply, g1pair_eq, hΘ, h1]; ring
  rw [← range_fderiv_eq_ker hE hN hy] at hmem
  exact hmem

lemma zetaL_lift (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) {X : V} (hX : X ∈ horSpace (N (ch.φ y))) :
    zetaL ch N y (lift ch y X) = rip (I • nuC ch N y) X := by
  simp only [zetaL, LinearMap.coe_mk, AddHom.coe_mk, fderiv_lift hE hN hy hX, hor]
  rw [rip_I_left, rip_comm]; ring

lemma zetaL_e0C (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) : zetaL ch N y (e0C ch N y) = 0 := by
  simp only [zetaL, LinearMap.coe_mk, AddHom.coe_mk, fderiv_e0C hE hN hy hreg, u0C]
  rw [show -alphaN ch N y • nuC ch N y = (-alphaN ch N y) • nuC ch N y from rfl, rip_I_nuC_nuC,
    neg_zero]

lemma shapeEnd_apply (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (v : E) :
    shapeEnd ch N hE hN hy v = lift ch y (projH (N (ch.φ y)) (fderiv ℝ (nuC ch N) y v)) +
      zetaL ch N y v • e0C ch N y := rfl

/-- `D(ν̃∘φ)[v] = D(T v) + αζ(v) ν̃`. -/
lemma fderiv_nuHor_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) (v : E) :
    fderiv ℝ (nuHor ch N) y v = fderiv ℝ ch.φ y (shapeEnd ch N hE hN hy v) +
      (alphaN ch N y * zetaL ch N y v) • nuHor ch N y := by
  have hφd : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hνd : DifferentiableAt ℝ (nuC ch N) y :=
    (contDiffAt_nuC hN hy hreg).differentiableAt (by norm_num)
  have hunit : rip (N (ch.φ y)).1 (fderiv ℝ (nuC ch N) y v) = 0 := by
    rw [nuC_smul_eq hreg, rip_rsmul_left,
      rip_fderiv_eq_zero hνd (nuC_norm_eventually hN hy hreg) v, mul_zero]
  have hmem : (projH (N (ch.φ y)) (fderiv ℝ (nuC ch N) y v) : V) ∈ horSpace (N (ch.φ y)) :=
    (projH (N (ch.φ y)) _).2
  have hnu : nuHor ch N = fun z => hor (ch.φ z) (nuC ch N z) := rfl
  rw [hnu, fderiv_hor_comp hφd hνd v, shapeEnd_apply, map_add, map_smul,
    fderiv_lift hE hN hy hmem, fderiv_e0C hE hN hy hreg, projH_of_mem hunit]
  ext
  · simp only [hor, horD, u0C, nuC, Prod.fst_add, Prod.smul_fst]
    rw [smul_smul, mul_comm (zetaL ch N y v), neg_mul, neg_smul]; abel
  · simp only [hor, horD, u0C, zetaL, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul, nuC]
    ring

/-- `tr T = H₀`. -/
lemma trace_shapeEnd (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    LinearMap.trace ℝ E (shapeEnd ch N hE hN hy) = H0C ch N y := by
  rw [shapeEnd, map_add, LinearMap.trace_smulRight, zetaL_e0C hE hN hy hreg, add_zero,
    LinearMap.trace_comp_comm',
    LinearMap.trace_eq_sum_inner _ (hframe (N (ch.φ y)))]
  unfold H0C frameSum
  refine Finset.sum_congr rfl fun k _ => ?_
  set X := hframe (N (ch.φ y)) k
  rw [Submodule.coe_inner, ← rip_eq_real_inner, rip_comm]
  simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe, liftLin_apply]
  exact rip_projH_of_mem _ (mem_horSpace.mp X.2)

end Point

/-! ### The tangency condition, differentiated -/

section Tangency

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma hasFDerivAt_rip {f g : E → V} {f' g' : E →L[ℝ] V} {y : E} (hf : HasFDerivAt f f' y)
    (hg : HasFDerivAt g g' y) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun x => rip (f x) (g x)) L y ∧
      ∀ w, L w = rip (f' w) (g y) + rip (f y) (g' w) := by
  have h := hf.inner ℝ hg
  refine ⟨_, h.congr_of_eventuallyEq (Eventually.of_forall fun x => rip_eq_real_inner _ _),
    fun w => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    rip_eq_real_inner]
  ring

lemma differentiableAt_alphaN (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : DifferentiableAt ℝ (alphaN ch N) y := by
  have hNφ : ContDiffAt ℝ 1 (N ∘ ch.φ) y := hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hn : DifferentiableAt ℝ (fun z => ‖(N (ch.φ z)).1‖) y :=
    ((contDiffAt_norm ℝ hreg).comp y hNφ.fst).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fun z => (N (ch.φ z)).2) y := hNφ.snd.differentiableAt one_ne_zero
  have : alphaN ch N = fun z => (N (ch.φ z)).2 * (‖(N (ch.φ z)).1‖)⁻¹ := by
    funext z; rw [alphaN, div_eq_mul_inv]
  rw [this]
  exact h2.mul (hn.inv (norm_ne_zero_iff.mpr hreg))

/-- The tangency condition along the chart, divided by `|N_H|`:
`⟨ν, (Dφ v)_z⟩ + α Θ(Dφ v) = 0`. -/
lemma tangency_div (hN : ChartNormal ch N) {x : E} (hx : x ∈ ch.U) (hreg : (N (ch.φ x)).1 ≠ 0)
    (v : E) :
    rip (nuC ch N x) (fderiv ℝ ch.φ x v).1 +
      alphaN ch N x * Θc (ch.φ x) (fderiv ℝ ch.φ x v) = 0 := by
  have h := hN.normal x hx v
  rw [g1pair_eq, nuC_smul_eq hreg, rip_rsmul_left] at h
  have hn : ‖(N (ch.φ x)).1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [alphaN]
  field_simp
  linear_combination h

/-- **The tangency condition, differentiated and antisymmetrized** (`D²φ` is symmetric):
`⟨Dν[w], (Dv)_z⟩ − ⟨Dν[v], (Dw)_z⟩ + Dα[w]θ(v) − Dα[v]θ(w) + 2α⟨J(Dw)_z, (Dv)_z⟩ = 0`. -/
theorem tangency_antisymm (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) (v w : E) :
    rip (fderiv ℝ (nuC ch N) y w) (fderiv ℝ ch.φ y v).1 -
      rip (fderiv ℝ (nuC ch N) y v) (fderiv ℝ ch.φ y w).1 +
      fderiv ℝ (alphaN ch N) y w * Θc (ch.φ y) (fderiv ℝ ch.φ y v) -
      fderiv ℝ (alphaN ch N) y v * Θc (ch.φ y) (fderiv ℝ ch.φ y w) +
      2 * alphaN ch N y * rip (I • (fderiv ℝ ch.φ y w).1) (fderiv ℝ ch.φ y v).1 = 0 := by
  have hφ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hφd : DifferentiableAt ℝ ch.φ y := hφ.differentiableAt (by norm_num)
  have hDD : HasFDerivAt (fderiv ℝ ch.φ) (fderiv ℝ (fderiv ℝ ch.φ) y) y :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ ch.φ y := hφ.isSymmSndFDerivAt (by simp)
  have hν : HasFDerivAt (nuC ch N) (fderiv ℝ (nuC ch N) y) y :=
    ((contDiffAt_nuC hN hy hreg).differentiableAt (by norm_num)).hasFDerivAt
  have hα : HasFDerivAt (alphaN ch N) (fderiv ℝ (alphaN ch N) y) y :=
    (differentiableAt_alphaN hN hy hreg).hasFDerivAt
  -- the derivative of `F_v`
  have key : ∀ v w : E,
      rip (fderiv ℝ (nuC ch N) y w) (fderiv ℝ ch.φ y v).1 +
        rip (nuC ch N y) (fderiv ℝ (fderiv ℝ ch.φ) y w v).1 +
        (fderiv ℝ (alphaN ch N) y w * Θc (ch.φ y) (fderiv ℝ ch.φ y v) +
          alphaN ch N y * ((fderiv ℝ (fderiv ℝ ch.φ) y w v).2 +
            (rip (I • (fderiv ℝ ch.φ y w).1) (fderiv ℝ ch.φ y v).1 +
              rip (I • (ch.φ y).1) (fderiv ℝ (fderiv ℝ ch.φ) y w v).1))) = 0 := by
    intro v w
    have hg : HasFDerivAt (fun x => fderiv ℝ ch.φ x v) ((fderiv ℝ (fderiv ℝ ch.φ) y).flip v) y := by
      have := hDD.clm_apply (hasFDerivAt_const v y)
      simpa using this
    have hg1 : HasFDerivAt (fun x => (fderiv ℝ ch.φ x v).1)
        ((ContinuousLinearMap.fst ℝ V ℝ).comp ((fderiv ℝ (fderiv ℝ ch.φ) y).flip v)) y := hg.fst
    have hg2 : HasFDerivAt (fun x => (fderiv ℝ ch.φ x v).2)
        ((ContinuousLinearMap.snd ℝ V ℝ).comp ((fderiv ℝ (fderiv ℝ ch.φ) y).flip v)) y := hg.snd
    have hz : HasFDerivAt (fun x => I • (ch.φ x).1)
        ((I : ℂ) • ((ContinuousLinearMap.fst ℝ V ℝ).comp (fderiv ℝ ch.φ y))) y :=
      hφd.hasFDerivAt.fst.const_smul I
    obtain ⟨L1, hL1, hL1w⟩ := hasFDerivAt_rip hν hg1
    obtain ⟨L2, hL2, hL2w⟩ := hasFDerivAt_rip hz hg1
    have hΘ : HasFDerivAt (fun x => Θc (ch.φ x) (fderiv ℝ ch.φ x v))
        (((ContinuousLinearMap.snd ℝ V ℝ).comp ((fderiv ℝ (fderiv ℝ ch.φ) y).flip v)) + L2) y :=
      (hg2.add hL2).congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
    have hF := hL1.add (hα.mul hΘ)
    -- `F_v` vanishes near `y`
    have hev : (fun x => rip (nuC ch N x) (fderiv ℝ ch.φ x v).1 +
        alphaN ch N x * Θc (ch.φ x) (fderiv ℝ ch.φ x v)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_reg hN hy hreg] with x hx
      exact tangency_div hN hx.1 hx.2 v
    have h0 := (hF.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (0 : ℝ) y)
    have := congrArg (fun L : E →L[ℝ] ℝ => L w) h0
    simp only [add_apply, smul_apply, smul_eq_mul,
      zero_apply, hL1w, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd', hL2w,
      ContinuousLinearMap.coe_fst', smul_apply] at this
    linear_combination this
  have h1 := key v w
  have h2 := key w v
  rw [hsymm w v] at h1
  have e : rip (I • (fderiv ℝ ch.φ y v).1) (fderiv ℝ ch.φ y w).1 =
      -rip (I • (fderiv ℝ ch.φ y w).1) (fderiv ℝ ch.φ y v).1 := by
    rw [rip_I_left, rip_comm]
  linear_combination h1 - h2 + alphaN ch N y * e

end Tangency

/-! ### `tr T²` -/

section TraceSq

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma rip_nu_fderiv_nuC (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) (v : E) : rip (fderiv ℝ (nuC ch N) y v) (nuC ch N y) = 0 := by
  rw [rip_comm]
  exact rip_fderiv_eq_zero ((contDiffAt_nuC hN hy hreg).differentiableAt (by norm_num))
    (nuC_norm_eventually hN hy hreg) v

lemma I_nuC_mem {y : E} (hreg : (N (ch.φ y)).1 ≠ 0) : rip (N (ch.φ y)).1 (I • nuC ch N y) = 0 := by
  rw [nuC_smul_eq hreg, rip_rsmul_left, rip_comm, rip_I_self, mul_zero]

/-- `Dα[lift Z] = Zα` (`α = tan u`, `Zα = sec²u Zu`). -/
lemma fderiv_alphaN_lift (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) (v : E) :
    fderiv ℝ (alphaN ch N) y v = fderiv ℝ (tiltC ch N) y v / Real.cos (tiltC ch N y) ^ 2 := by
  have hev : alphaN ch N =ᶠ[𝓝 y] fun z => Real.tan (tiltC ch N z) := by
    filter_upwards [ch.isOpen.mem_nhds hy] with z hz
    exact (alphaC_eq_alphaN hN hz).symm
  have hc : Real.cos (tiltC ch N y) ≠ 0 := by
    rw [cos_tiltC hN hy]; exact norm_ne_zero_iff.mpr hreg
  have ht : HasFDerivAt (tiltC ch N) (fderiv ℝ (tiltC ch N) y) y :=
    ((contDiffAt_tiltC hN hy hreg).differentiableAt one_ne_zero).hasFDerivAt
  have h := (Real.hasDerivAt_tan hc).comp_hasFDerivAt y ht
  rw [hev.fderiv_eq, show (fun z => Real.tan (tiltC ch N z)) = Real.tan ∘ tiltC ch N from rfl,
    h.fderiv]
  simp only [smul_apply, smul_eq_mul]
  field_simp

/-- **`tr T² = |𝔖|² + 2Zα + (6 − 2n)α²`.** -/
theorem trace_shapeEnd_sq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    LinearMap.trace ℝ E (shapeEnd ch N hE hN hy ∘ₗ shapeEnd ch N hE hN hy) =
      shapeSqC ch N y + 2 * ZalphaC ch N y +
        (6 - 2 * (Module.finrank ℂ V : ℝ)) * alphaN ch N y ^ 2 := by
  set M := N (ch.φ y)
  set ν := nuC ch N y
  set α := alphaN ch N y
  set D := fderiv ℝ ch.φ y
  set Dν := fderiv ℝ (nuC ch N) y
  set L := liftLin hE hN hy
  set A : E →ₗ[ℝ] horSpace M := projH M ∘ₗ (Dν : E →ₗ[ℝ] V)
  set ζ := zetaL ch N y
  set e0 := e0C ch N y
  have hT : shapeEnd ch N hE hN hy = L ∘ₗ A + ζ.smulRight e0 := rfl
  have hζe0 : ζ e0 = 0 := zetaL_e0C hE hN hy hreg
  have hζL : ∀ X : horSpace M, ζ (L X) = rip (I • ν) X := fun X => zetaL_lift hE hN hy X.2
  have hIν : rip M.1 (I • ν) = 0 := I_nuC_mem hreg
  -- the four pieces of `T²`
  have hsplit : (L ∘ₗ A + ζ.smulRight e0) ∘ₗ (L ∘ₗ A + ζ.smulRight e0) =
      L ∘ₗ ((A ∘ₗ L) ∘ₗ A) + ζ.smulRight (L (A e0)) + (ζ ∘ₗ (L ∘ₗ A)).smulRight e0 +
        ((ζ e0) • ζ).smulRight e0 := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply, map_add,
      map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]
    module
  have hZ : ζ (L (A e0)) = rip (I • ν) (Dν e0) := by
    rw [hζL, rip_comm, show (A e0 : V) = (projH M (Dν e0) : V) from rfl,
      rip_projH_of_mem _ hIν, rip_comm]
  have hZ' : (ζ ∘ₗ (L ∘ₗ A)) e0 = rip (I • ν) (Dν e0) := hZ
  rw [hT, hsplit, map_add, map_add, map_add, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight, LinearMap.trace_comp_comm', hZ, hZ',
    LinearMap.smul_apply, hζe0, smul_zero]
  simp only [add_zero]
  -- the term `⟨Z, Dν e₀⟩ = Zα + 2α²`
  have hZα : rip (I • ν) (Dν e0) = ZalphaC ch N y + 2 * α ^ 2 := by
    have hX : I • ν ∈ horSpace M := mem_horSpace.mpr hIν
    have h := tangency_antisymm hN hy hreg e0 (lift ch y (I • ν))
    rw [fderiv_e0C hE hN hy hreg, fderiv_lift hE hN hy hX, Θc_hor] at h
    have hΘ : Θc (ch.φ y) (u0C ch N y) = 1 := by simp only [Θc, u0C, rip_rsmul_right]; ring
    rw [hΘ] at h
    simp only [u0C, hor, rip_rsmul_right] at h
    have hν1 : ‖nuC ch N y‖ = 1 := norm_nuOf hreg
    have hνν : rip (nuC ch N y) (nuC ch N y) = 1 := by rw [rip_self, hν1, one_pow]
    have h1 : rip (Dν (lift ch y (I • ν))) (nuC ch N y) = 0 := rip_nu_fderiv_nuC hN hy hreg _
    have h2 : rip (I • I • ν) (nuC ch N y) = -1 := by
      rw [smul_smul, I_mul_I, neg_one_smul, rip_neg_left, hνν]
    rw [h1, h2] at h
    rw [ZalphaC, ZuC, uDer, ← fderiv_alphaN_lift hN hy hreg, rip_comm]
    linear_combination -h
  rw [hZα]
  -- the trace on `𝒟 ∩ TΣ`
  set B : horSpace M →ₗ[ℝ] horSpace M := A ∘ₗ L
  set Eb := hframe M
  have hcomp : ((A ∘ₗ L) ∘ₗ A) ∘ₗ L = B ∘ₗ B := by rw [LinearMap.comp_assoc]
  have hB : ∀ X Y : horSpace M, inner ℝ (B X) Y = rip (Dν (lift ch y X)) Y := by
    intro X Y
    rw [Submodule.coe_inner, ← rip_eq_real_inner]
    exact rip_projH_of_mem _ (mem_horSpace.mp Y.2)
  have htr : LinearMap.trace ℝ (horSpace M) (B ∘ₗ B) =
      ∑ k, ∑ l, rip (Dν (lift ch y (Eb k))) (Eb l) * rip (Dν (lift ch y (Eb l))) (Eb k) := by
    rw [LinearMap.trace_eq_sum_inner _ Eb]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.comp_apply, real_inner_comm]
    conv_lhs => rw [← Eb.sum_repr' (B (Eb k)), map_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, inner_smul_left, conj_trivial, real_inner_comm, hB, hB]
  have hpair : ∀ k l, rip (Dν (lift ch y (Eb k))) (Eb l) * rip (Dν (lift ch y (Eb l))) (Eb k) =
      shapeForm ch N y (Eb k) (Eb l) ^ 2 - α ^ 2 * rip (I • (Eb k : V)) (Eb l) ^ 2 := by
    intro k l
    have h := tangency_antisymm hN hy hreg (lift ch y (Eb l)) (lift ch y (Eb k))
    rw [fderiv_lift hE hN hy (Eb l).2, fderiv_lift hE hN hy (Eb k).2, Θc_hor, Θc_hor] at h
    simp only [hor, mul_zero, sub_zero, add_zero] at h
    rw [shapeForm]
    linear_combination (-(rip (Dν (lift ch y (Eb k))) (Eb l) -
      rip (Dν (lift ch y (Eb l))) (Eb k)) / 4 + α * rip (I • (Eb k : V)) (Eb l) / 2) * h
  have hJ : ∑ k, ∑ l, rip (I • (Eb k : V)) (Eb l) ^ 2 = 2 * (Module.finrank ℂ V : ℝ) - 2 := by
    have hn : ‖M.1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    have hk1 : ∀ k, ‖(Eb k : V)‖ = 1 := fun k => by
      rw [show ‖(Eb k : V)‖ = ‖Eb k‖ from rfl, Eb.orthonormal.1 k]
    have hrow : ∀ k, ∑ l, rip (I • (Eb k : V)) (Eb l) ^ 2 = 1 - rip (Eb k : V) (I • ν) ^ 2 := by
      intro k
      have h := sum_inner_hframe_sq hreg (I • (Eb k : V))
      have hIk : ‖I • (Eb k : V)‖ = 1 := by rw [norm_smul, Complex.norm_I, one_mul, hk1]
      have e1 : rip (I • (Eb k : V)) M.1 = -‖M.1‖ * rip (Eb k : V) (I • ν) := by
        conv_lhs => rw [nuC_smul_eq hreg]
        rw [rip_rsmul_right, rip_I_left]; ring
      rw [hIk, e1] at h
      have e2 : ∑ l, rip (I • (Eb k : V)) (Eb l) ^ 2 = ∑ l, inner ℝ (Eb l : V) (I • (Eb k : V)) ^ 2 :=
        Finset.sum_congr rfl fun l _ => by rw [rip_comm, rip_eq_real_inner]
      rw [e2, h]
      field_simp
    have hcol : ∑ k, rip (Eb k : V) (I • ν) ^ 2 = 1 := by
      have h := sum_inner_hframe_sq hreg (I • ν)
      have hν1 : ‖I • ν‖ = 1 := by
        rw [norm_smul, Complex.norm_I, one_mul]; exact norm_nuOf hreg
      rw [hν1, rip_comm, hIν] at h
      rw [← show ∑ k, inner ℝ (Eb k : V) (I • ν) ^ 2 = 1 by rw [h]; simp]
      exact Finset.sum_congr rfl fun k _ => by rw [rip_eq_real_inner]
    have hcard : ∑ _k : Fin (Module.finrank ℝ (horSpace M)), (1 : ℝ) =
        2 * (Module.finrank ℂ V : ℝ) - 1 := by
      rw [← sum_norm_hframe_sq hreg]
      exact Finset.sum_congr rfl fun k _ => by rw [hk1, one_pow]
    rw [Finset.sum_congr rfl fun k _ => hrow k, Finset.sum_sub_distrib, hcard, hcol]
    ring
  rw [hcomp, htr, Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpair k l]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hJ]
  rw [shapeSqC]
  unfold frameSum
  ring

end TraceSq

end PansuC2
