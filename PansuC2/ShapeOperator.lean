/-
The horizontal shape operator along a chart (`shapeEnd`), the projections `projH`, `zetaL` and the
tangency identities used in CKL-JS Proposition 2.9.
-/
module

public import PansuC2.ChartCalculus
public import PansuC2.MeanCurvatureChart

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
