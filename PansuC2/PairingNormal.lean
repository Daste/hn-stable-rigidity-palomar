/-
The perimeter Hessian density of normal fields (CKL-JS Proposition 2.9, the `C³` route).

For chart-level normal fields `V_i = ψ_i ν̃` (`ν̃ = hor(φ, ν_H)`, `ψ_i` differentiable at a noncharacteristic
point `y`), with `|G| = |c||N_H|` the `σ_H` density, `∇ψ` the horizontal gradient along `Σ`, `Z = Jν_H`,
`α = N_T/|N_H|` and the shape endomorphism `T` (`PairingShape.lean`, `tr T = H₀`):

* `gdot_normal`: `Ġ_{V} = c|N_H| (∇ψ + 2αψ Z − ψ H₀ ν)`;
* `rip_gdens0_gmix_normal`: `⟨G, G_{V₁V₂}⟩ = |G|² ψ₁ψ₂ (H₀² − tr T²)` (two updated columns);
* **`hdensP_normal`**: `b(V₁, V₂) = |G| (⟨∇ψ₁ + 2αψ₁Z, ∇ψ₂ + 2αψ₂Z⟩ + (H₀² − tr T²) ψ₁ψ₂)`, i.e.
  `b = |G| (⟨∇ψ₁, ∇ψ₂⟩ + 2α(ψ₁ Zψ₂ + ψ₂ Zψ₁) + 4α²ψ₁ψ₂ + (H₀² − tr T²)ψ₁ψ₂)`;
* `sum_detCol_normal`: `Σ_k det[V₂, ∂φ with ∂_kφ ← ∂_k V₁] = ψ₁ψ₂ H₀ |N_H| c` (the zeroth-order part of the
  volume Hessian).

All identities are pointwise and use only `φ ∈ C²` and `N∘φ ∈ C¹`; they were checked numerically
(n = 1, 2, 3, both orientations) before being formalized.
-/
module

public import PansuC2.FluxIdentity
public import PansuC2.Frames
public import PansuC2.PairingAlgebra
public import PansuC2.PairingShape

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

variable {S : Set (V × ℝ)} [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- The horizontal gradient along the chart, `∇ψ = Σ_a (E_a ψ) E_a` (frame of `𝒟 ∩ TΣ`). -/
def gradV (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (ψ : E → ℝ) (y : E) : V :=
  ∑ k, fderiv ℝ ψ y (lift ch y (hframe (N (ch.φ y)) k)) • (hframe (N (ch.φ y)) k : V)

lemma gradV_mem (ψ : E → ℝ) (y : E) : gradV ch N ψ y ∈ horSpace (N (ch.φ y)) :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hframe (N (ch.φ y)) k).2

lemma projH_eq_sum (M : V × ℝ) (X : V) :
    (projH M X : V) = ∑ k, rip (hframe M k : V) X • (hframe M k : V) := by
  have h := (hframe M).sum_repr' (projH M X)
  have e : ∀ k, inner ℝ (hframe M k) (projH M X) = rip (hframe M k : V) X := by
    intro k
    rw [Submodule.coe_inner, ← rip_eq_real_inner, rip_comm, rip_projH_of_mem _
      (mem_horSpace.mp (hframe M k).2), rip_comm]
  simp only [e] at h
  rw [← h, Submodule.coe_sum]
  rfl

/-- `⟨∇ψ, X⟩ = Dψ[lift(π X)]`. -/
lemma rip_gradV (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (ψ : E → ℝ) (X : V) :
    rip (gradV ch N ψ y) X = fderiv ℝ ψ y (lift ch y (projH (N (ch.φ y)) X)) := by
  set M := N (ch.φ y)
  have hlin : lift ch y (projH M X) = ∑ k, rip (hframe M k : V) X • lift ch y (hframe M k) := by
    rw [← liftLin_apply hE hN hy, show projH M X = ∑ k, rip (hframe M k : V) X • hframe M k from
      Subtype.ext (by rw [projH_eq_sum, Submodule.coe_sum]; rfl), map_sum]
    simp only [map_smul, liftLin_apply]
  rw [hlin, map_sum, gradV, rip_sum_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rip_rsmul_left, map_smul, smul_eq_mul, mul_comm]

lemma rip_gradV_gradV (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (ψ₁ ψ₂ : E → ℝ) :
    rip (gradV ch N ψ₁ y) (gradV ch N ψ₂ y) = frameSum (N (ch.φ y)) fun X =>
      fderiv ℝ ψ₁ y (lift ch y X) * fderiv ℝ ψ₂ y (lift ch y X) := by
  have hsub : (⟨gradV ch N ψ₂ y, gradV_mem ψ₂ y⟩ : horSpace (N (ch.φ y))) =
      ∑ k, fderiv ℝ ψ₂ y (lift ch y (hframe (N (ch.φ y)) k)) • hframe (N (ch.φ y)) k :=
    Subtype.ext (by rw [Submodule.coe_sum]; rfl)
  have hl : lift ch y (gradV ch N ψ₂ y) =
      ∑ k, fderiv ℝ ψ₂ y (lift ch y (hframe (N (ch.φ y)) k)) • lift ch y (hframe (N (ch.φ y)) k) := by
    show lift ch y ((⟨gradV ch N ψ₂ y, gradV_mem ψ₂ y⟩ : horSpace (N (ch.φ y))) : V) = _
    rw [← liftLin_apply hE hN hy, hsub, map_sum]
    simp only [map_smul, liftLin_apply]
  rw [rip_gradV hE hN hy, projH_of_mem (mem_horSpace.mp (gradV_mem ψ₂ y)), hl, map_sum, frameSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- `π X = X − ⟨X, ν⟩ν`. -/
lemma projH_eq_nu {y : E} (hreg : (N (ch.φ y)).1 ≠ 0) (X : V) :
    (projH (N (ch.φ y)) X : V) = X - rip X (nuC ch N y) • nuC ch N y := by
  have hn : ‖(N (ch.φ y)).1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hm := nuC_smul_eq hreg
  have h1 : rip X (N (ch.φ y)).1 = ‖(N (ch.φ y)).1‖ * rip X (nuC ch N y) := by
    calc rip X (N (ch.φ y)).1 = rip X (‖(N (ch.φ y)).1‖ • nuC ch N y) := congrArg _ hm
      _ = _ := rip_rsmul_right _ _ _
  rw [projH_apply, h1]
  conv_lhs => arg 2; arg 2; rw [hm]
  rw [smul_smul]
  congr 2
  field_simp

/-- `hor(p, X) = Dφ[lift(π X)] + ⟨ν, X⟩ ν̃`. -/
lemma hor_decomp (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) (X : V) :
    hor (ch.φ y) X = fderiv ℝ ch.φ y (lift ch y (projH (N (ch.φ y)) X)) +
      rip (nuC ch N y) X • nuHor ch N y := by
  rw [fderiv_lift hE hN hy (projH (N (ch.φ y)) X).2, projH_eq_nu hreg, nuHor, ← hor_smul,
    ← hor_add, rip_comm, sub_add_cancel]

/-! ### Normal fields -/

/-- The derivative of a normal field `ψ ν̃`: `D(ψν̃)[w] = Dφ(ψ T w) + (Dψ[w] + ψ α ζ(w)) ν̃`. -/
lemma fderiv_normalField (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {ψ : E → ℝ}
    (hψ : DifferentiableAt ℝ ψ y) (w : E) :
    fderiv ℝ (fun x => ψ x • nuHor ch N x) y w =
      fderiv ℝ ch.φ y ((ψ y • shapeEnd ch N hE hN hy) w) +
        (fderiv ℝ ψ y w + ψ y * alphaN ch N y * zetaL ch N y w) • nuHor ch N y := by
  rw [fderiv_fun_smul hψ (differentiableAt_nuHor hN hy hreg)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.smul_apply, map_smul]
  rw [fderiv_nuHor_eq hE hN hy hreg, smul_add, smul_smul, add_smul]
  simp only [mul_assoc]
  abel

/-- The data of `sum_detCol_update_decomp` for a normal field. -/
lemma normalField_decomp (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {ψ : E → ℝ}
    (hψ : DifferentiableAt ℝ ψ y) (w : E) :
    (fderiv ℝ (fun x => ψ x • nuHor ch N x) y : E →ₗ[ℝ] V × ℝ) w =
      (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ) ((ψ y • shapeEnd ch N hE hN hy) w) +
        ((fderiv ℝ ψ y : E →ₗ[ℝ] ℝ) + (ψ y * alphaN ch N y) • zetaL ch N y) w • nuHor ch N y := by
  simp only [ContinuousLinearMap.coe_coe, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_normalField hE hN hy hreg hψ, LinearMap.smul_apply]

lemma detCol_cols_eq (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (a : V × ℝ) :
    detCol (colsD b ch.φ y) a = g1pair (ofProd (ch.φ y)) (N (ch.φ y)) a * chartDet ch N b y := by
  rw [show colsD b ch.φ y = fun j => fderiv ℝ ch.φ y (b j) from rfl, detCol_chart hN b hy,
    g1Lin_apply]

lemma g1pair_hor_nu {y : E} (hreg : (N (ch.φ y)).1 ≠ 0) (X : V) :
    g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (hor (ch.φ y) X) =
      ‖(N (ch.φ y)).1‖ * rip (nuC ch N y) X := by
  rw [g1pair_hor]
  calc rip (N (ch.φ y)).1 X = rip (‖(N (ch.φ y)).1‖ • nuC ch N y) X := by rw [← nuC_smul_eq hreg]
    _ = _ := rip_rsmul_left _ _ _

lemma g1pair_eT (y : E) : g1pair (ofProd (ch.φ y)) (N (ch.φ y)) eT = (N (ch.φ y)).2 := by
  rw [g1pair_eq]; simp [Θc, eT]

lemma nuHor_apply (y : E) : nuHor ch N y = hor (ch.φ y) (nuC ch N y) := rfl

lemma rip_nuC_self {y : E} (hreg : (N (ch.φ y)).1 ≠ 0) : rip (nuC ch N y) (nuC ch N y) = 1 := by
  have h : ‖nuC ch N y‖ = 1 := norm_nuOf hreg
  rw [rip_self, h, one_pow]

/-- **`Ġ` of a normal field**: `Ġ_{ψν̃} = c|N_H| (∇ψ + 2αψ Z − ψ H₀ ν)`. -/
theorem gdot_normal (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hinj : InjOn ch.φ ch.U) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {ψ : E → ℝ}
    (hψ : DifferentiableAt ℝ ψ y) :
    gdot ch b (Wof ch fun x => ψ x • nuHor ch N x) y =
      (chartDet ch N b y * ‖(N (ch.φ y)).1‖) • (gradV ch N ψ y +
        (2 * alphaN ch N y * ψ y) • (I • nuC ch N y) - (ψ y * H0C ch N y) • nuC ch N y) := by
  set M := N (ch.φ y)
  set cd := chartDet ch N b y
  set α := alphaN ch N y
  set ν := nuC ch N y
  set D := fderiv ℝ ch.φ y
  set Vψ : E → V × ℝ := fun x => ψ x • nuHor ch N x
  have hn : ‖M.1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  apply ext_inner_right ℝ
  intro X
  rw [← rip_eq_real_inner, ← rip_eq_real_inner, rip_gdot_eq, Wof_apply hinj _ hy,
    fderiv_Wof_comp hinj _ hy]
  -- the `horD` term
  have hhD : horD (Vψ y) X = (-(ψ y * rip (I • ν) X)) • eT := by
    simp only [Vψ, nuHor_apply, horD, hor, eT, Prod.smul_fst, Prod.smul_snd, smul_comm (I : ℂ) (ψ y),
      rip_rsmul_left]
    ext <;> simp [ν]
  rw [hhD, map_smul, detCol_cols_eq b hN hy, g1pair_eT]
  -- the column sum
  have hsum : ∑ k, detCol (Function.update (colsD b ch.φ y) k (fderiv ℝ Vψ y (b k)))
      (hor (ch.φ y) X) = ψ y * H0C ch N y * (‖M.1‖ * rip ν X * cd) -
        (rip (gradV ch N ψ y) X + ψ y * α * rip (I • ν) X) * (‖M.1‖ * cd) := by
    rw [hor_decomp hE hN hy hreg X]
    have h := sum_detCol_update_decomp b (D : E →ₗ[ℝ] V × ℝ) (ψ y • shapeEnd ch N hE hN hy)
      ((fderiv ℝ ψ y : E →ₗ[ℝ] ℝ) + (ψ y * α) • zetaL ch N y) (nuHor ch N y)
      (fderiv ℝ Vψ y : E →ₗ[ℝ] V × ℝ) (normalField_decomp hE hN hy hreg hψ)
      (lift ch y (projH M X)) (rip ν X)
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [show colsD b ch.φ y = fun j => D (b j) from rfl, h, ← hor_decomp hE hN hy hreg X,
      ← show colsD b ch.φ y = fun j => D (b j) from rfl, detCol_cols_eq b hN hy,
      detCol_cols_eq b hN hy, nuHor_apply, g1pair_hor_nu hreg, g1pair_hor_nu hreg, rip_nuC_self hreg,
      LinearMap.map_smul, trace_shapeEnd hE hN hy hreg]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    rw [← rip_gradV hE hN hy, zetaL_lift hE hN hy (projH M X).2, rip_comm (I • ν),
      rip_projH_of_mem _ (I_nuC_mem hreg), rip_comm X]
    ring
  rw [hsum]
  simp only [rip_rsmul_left, rip_add_left, rip_sub_left]
  have hα : M.2 = α * ‖M.1‖ := by rw [show α = M.2 / ‖M.1‖ from rfl, div_mul_cancel₀ _ hn]
  rw [hα]
  simp only [smul_eq_mul]
  ring

lemma sigmaH_eq (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    sigmaHDensity ch N b y = |chartDet ch N b y| * ‖(N (ch.φ y)).1‖ := by
  rw [sigmaHDensity, ← chartDet_sq hN b hy, Real.sqrt_sq_eq_abs, mul_comm]

lemma gdens0_eq_nu (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    gdens0 ch b y = (-(chartDet ch N b y * ‖(N (ch.φ y)).1‖)) • nuC ch N y := by
  rw [gdens0_chart b hN hy]
  conv_lhs => rw [nuC_smul_eq hreg]
  rw [smul_smul, neg_mul]

lemma horD_normal_nu (ψ : ℝ) (y : E) :
    horD (ψ • nuHor ch N y) (nuC ch N y) = 0 := by
  simp only [nuHor_apply, horD, hor, Prod.smul_fst, smul_comm (I : ℂ) ψ, rip_rsmul_left,
    rip_I_self, mul_zero, neg_zero]
  rfl

/-- `⟨G, G_{V₁V₂}⟩ = (c|N_H|)² ψ₁ψ₂ (H₀² − tr T²)` for normal fields. -/
theorem rip_gdens0_gmix_normal (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) (hinj : InjOn ch.φ ch.U) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) {ψ₁ ψ₂ : E → ℝ} (h₁ : DifferentiableAt ℝ ψ₁ y)
    (h₂ : DifferentiableAt ℝ ψ₂ y) :
    rip (gdens0 ch b y) (gmix ch b (Wof ch fun x => ψ₁ x • nuHor ch N x)
      (Wof ch fun x => ψ₂ x • nuHor ch N x) y) =
      (chartDet ch N b y * ‖(N (ch.φ y)).1‖) ^ 2 * (ψ₁ y * ψ₂ y) *
        (H0C ch N y ^ 2 - LinearMap.trace ℝ E (shapeEnd ch N hE hN hy ∘ₗ shapeEnd ch N hE hN hy)) := by
  set D := fderiv ℝ ch.φ y
  set T := shapeEnd ch N hE hN hy
  rw [gdens0_eq_nu b hN hy hreg, rip_rsmul_left, rip_comm, rip_gmix_eq, Wof_apply hinj _ hy,
    Wof_apply hinj _ hy, fderiv_Wof_comp hinj _ hy, fderiv_Wof_comp hinj _ hy, horD_normal_nu,
    horD_normal_nu]
  simp only [map_zero, Finset.sum_const_zero, zero_add]
  have h := sum_detCol_update2_decomp b (D : E →ₗ[ℝ] V × ℝ) (ψ₂ y • T) (ψ₁ y • T)
    ((fderiv ℝ ψ₂ y : E →ₗ[ℝ] ℝ) + (ψ₂ y * alphaN ch N y) • zetaL ch N y)
    ((fderiv ℝ ψ₁ y : E →ₗ[ℝ] ℝ) + (ψ₁ y * alphaN ch N y) • zetaL ch N y) (nuHor ch N y)
    (fderiv ℝ (fun x => ψ₂ x • nuHor ch N x) y : E →ₗ[ℝ] V × ℝ)
    (fderiv ℝ (fun x => ψ₁ x • nuHor ch N x) y : E →ₗ[ℝ] V × ℝ)
    (normalField_decomp hE hN hy hreg h₂) (normalField_decomp hE hN hy hreg h₁)
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [← nuHor_apply, show colsD b ch.φ y = fun j => D (b j) from rfl, h,
    ← show colsD b ch.φ y = fun j => D (b j) from rfl, detCol_cols_eq b hN hy, nuHor_apply,
    g1pair_hor_nu hreg, rip_nuC_self hreg, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.map_smul, LinearMap.map_smul,
    trace_shapeEnd hE hN hy hreg]
  simp only [smul_eq_mul]
  ring

/-- **The perimeter Hessian density of normal fields** (pointwise, `N_H ≠ 0`):
`b(ψ₁ν̃, ψ₂ν̃) = |G| (⟨∇ψ₁, ∇ψ₂⟩ + 2α(ψ₁ Zψ₂ + ψ₂ Zψ₁) + 4α²ψ₁ψ₂ + (H₀² − tr T²)ψ₁ψ₂)`. -/
theorem hdensP_normal (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hinj : InjOn ch.φ ch.U) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    {ψ₁ ψ₂ : E → ℝ} (h₁ : DifferentiableAt ℝ ψ₁ y) (h₂ : DifferentiableAt ℝ ψ₂ y) :
    hdensP ch b (Wof ch fun x => ψ₁ x • nuHor ch N x) (Wof ch fun x => ψ₂ x • nuHor ch N x) y =
      sigmaHDensity ch N b y * ((frameSum (N (ch.φ y)) fun X =>
          fderiv ℝ ψ₁ y (lift ch y X) * fderiv ℝ ψ₂ y (lift ch y X)) +
        2 * alphaN ch N y * (ψ₁ y * fderiv ℝ ψ₂ y (lift ch y (I • nuC ch N y)) +
          ψ₂ y * fderiv ℝ ψ₁ y (lift ch y (I • nuC ch N y))) +
        4 * alphaN ch N y ^ 2 * (ψ₁ y * ψ₂ y) +
        (H0C ch N y ^ 2 - LinearMap.trace ℝ E (shapeEnd ch N hE hN hy ∘ₗ shapeEnd ch N hE hN hy)) *
          (ψ₁ y * ψ₂ y)) := by
  have hσ : chartDet ch N b y * ‖(N (ch.φ y)).1‖ ≠ 0 :=
    mul_ne_zero (chartDet_ne_zero hN b hy) (norm_ne_zero_iff.mpr hreg)
  have hνν : rip (nuC ch N y) (nuC ch N y) = 1 := rip_nuC_self hreg
  have hIνν : rip (I • nuC ch N y) (nuC ch N y) = 0 := rip_I_self _
  have hνIν : rip (nuC ch N y) (I • nuC ch N y) = 0 := by rw [rip_comm]; exact rip_I_self _
  have hIνIν : rip (I • nuC ch N y) (I • nuC ch N y) = 1 := by rw [rip_I_I, hνν]
  have hg : ∀ ψ : E → ℝ, rip (gradV ch N ψ y) (nuC ch N y) = 0 := by
    intro ψ
    have h := mem_horSpace.mp (gradV_mem (ch := ch) (N := N) ψ y)
    rw [nuC_smul_eq hreg, rip_rsmul_left] at h
    rw [rip_comm]
    exact (mul_eq_zero.mp h).resolve_left (norm_ne_zero_iff.mpr hreg)
  have hg' : ∀ ψ : E → ℝ, rip (nuC ch N y) (gradV ch N ψ y) = 0 := fun ψ => by
    rw [rip_comm]; exact hg ψ
  have hgZ : ∀ ψ : E → ℝ, rip (gradV ch N ψ y) (I • nuC ch N y) =
      fderiv ℝ ψ y (lift ch y (I • nuC ch N y)) := by
    intro ψ
    rw [rip_gradV hE hN hy, projH_of_mem (I_nuC_mem hreg)]
  have hgZ' : ∀ ψ : E → ℝ, rip (I • nuC ch N y) (gradV ch N ψ y) =
      fderiv ℝ ψ y (lift ch y (I • nuC ch N y)) := fun ψ => by rw [rip_comm]; exact hgZ ψ
  have hG : ‖gdens0 ch b y‖ = |chartDet ch N b y * ‖(N (ch.φ y)).1‖| := by
    rw [gdens0_eq_nu b hN hy hreg, norm_smul, norm_neg, Real.norm_eq_abs,
      show ‖nuC ch N y‖ = 1 from norm_nuOf hreg, mul_one]
  have hGd : ∀ ψ : E → ℝ, DifferentiableAt ℝ ψ y →
      rip (gdens0 ch b y) (gdot ch b (Wof ch fun x => ψ x • nuHor ch N x) y) =
        (chartDet ch N b y * ‖(N (ch.φ y)).1‖) ^ 2 * (ψ y * H0C ch N y) := by
    intro ψ hψ
    rw [gdens0_eq_nu b hN hy hreg, gdot_normal b hE hN hinj hy hreg hψ]
    simp only [rip_rsmul_left, rip_rsmul_right, rip_add_right, rip_sub_right, hg', hνIν, hνν]
    ring
  have hdd : rip (gdot ch b (Wof ch fun x => ψ₁ x • nuHor ch N x) y)
      (gdot ch b (Wof ch fun x => ψ₂ x • nuHor ch N x) y) =
      (chartDet ch N b y * ‖(N (ch.φ y)).1‖) ^ 2 * ((frameSum (N (ch.φ y)) fun X =>
          fderiv ℝ ψ₁ y (lift ch y X) * fderiv ℝ ψ₂ y (lift ch y X)) +
        2 * alphaN ch N y * (ψ₁ y * fderiv ℝ ψ₂ y (lift ch y (I • nuC ch N y)) +
          ψ₂ y * fderiv ℝ ψ₁ y (lift ch y (I • nuC ch N y))) +
        4 * alphaN ch N y ^ 2 * (ψ₁ y * ψ₂ y) + H0C ch N y ^ 2 * (ψ₁ y * ψ₂ y)) := by
    rw [gdot_normal b hE hN hinj hy hreg h₁, gdot_normal b hE hN hinj hy hreg h₂]
    simp only [rip_rsmul_left, rip_rsmul_right, rip_add_left, rip_add_right, rip_sub_left,
      rip_sub_right, hg, hg', hgZ, hgZ', rip_gradV_gradV hE hN hy, hνν, hIνν, hνIν, hIνIν]
    ring
  rw [hdensP, hdd, rip_gdens0_gmix_normal b hE hN hinj hy hreg h₁ h₂, hGd ψ₁ h₁, hGd ψ₂ h₂, hG,
    sigmaH_eq b hN hy]
  have habs : |chartDet ch N b y * ‖(N (ch.φ y)).1‖| = |chartDet ch N b y| * ‖(N (ch.φ y)).1‖ := by
    rw [abs_mul, abs_norm]
  have hsq : (chartDet ch N b y * ‖(N (ch.φ y)).1‖) ^ 2 =
      |chartDet ch N b y * ‖(N (ch.φ y)).1‖| ^ 2 := (sq_abs _).symm
  have hpos : 0 < |chartDet ch N b y * ‖(N (ch.φ y)).1‖| := abs_pos.mpr hσ
  rw [← habs, hsq]
  field_simp
  ring

/-- **The zeroth-order volume term of normal fields**:
`Σ_k det[ψ₂ν̃, ∂φ with ∂_kφ ← ∂_k(ψ₁ν̃)] = ψ₁ψ₂ H₀ |N_H| c`. -/
theorem sum_detCol_normal (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {ψ₁ : E → ℝ}
    (h₁ : DifferentiableAt ℝ ψ₁ y) (ψ₂ : ℝ) :
    ∑ k, detCol (Function.update (colsD b ch.φ y) k
        (fderiv ℝ (fun x => ψ₁ x • nuHor ch N x) y (b k))) (ψ₂ • nuHor ch N y) =
      ψ₁ y * ψ₂ * H0C ch N y * (‖(N (ch.φ y)).1‖ * chartDet ch N b y) := by
  set D := fderiv ℝ ch.φ y
  have h := sum_detCol_update_decomp b (D : E →ₗ[ℝ] V × ℝ) (ψ₁ y • shapeEnd ch N hE hN hy)
    ((fderiv ℝ ψ₁ y : E →ₗ[ℝ] ℝ) + (ψ₁ y * alphaN ch N y) • zetaL ch N y) (nuHor ch N y)
    (fderiv ℝ (fun x => ψ₁ x • nuHor ch N x) y : E →ₗ[ℝ] V × ℝ)
    (normalField_decomp hE hN hy hreg h₁) 0 ψ₂
  simp only [ContinuousLinearMap.coe_coe, map_zero, zero_add] at h
  rw [show colsD b ch.φ y = fun j => D (b j) from rfl, h,
    ← show colsD b ch.φ y = fun j => D (b j) from rfl]
  simp only [map_smul, smul_eq_mul, zero_mul, sub_zero]
  rw [detCol_cols_eq b hN hy, nuHor_apply, g1pair_hor_nu hreg, rip_nuC_self hreg,
    trace_shapeEnd hE hN hy hreg]
  ring

/-! ### The divergence of `α|G| lift Z` -/

variable (ch N) in
/-- The chart field `(ε/2) α Ξ`, equal to `α |G| lift(Z)` at noncharacteristic points
(`xiVec_eq_lift`). -/
def zVec (y : E) : E := (orientC ch N b y / 2) • (alphaN ch N y • xiVec b ch y)

lemma zVec_eq (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    zVec ch N b y = (sigmaHDensity ch N b y * alphaN ch N y) • lift ch y (I • nuC ch N y) := by
  rw [zVec, xiVec_eq_lift b hN hy hreg, smul_smul, smul_smul, sigmaH_eq b hN hy,
    ← sign_mul_self (chartDet ch N b y), orientC]
  congr 1
  ring

lemma zVec_eventually (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    zVec ch N b =ᶠ[𝓝 y] fun z => (orientC ch N b y / 2) • (alphaN ch N z • xiVec b ch z) := by
  filter_upwards [orientC_eventually_eq b hN hy] with z hz
  simp [zVec, hz]

lemma contDiffAt_alphaN (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ContDiffAt ℝ 1 (alphaN ch N) y := by
  have hNφ : ContDiffAt ℝ 1 (N ∘ ch.φ) y := hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hn : ContDiffAt ℝ 1 (fun z => ‖(N (ch.φ z)).1‖) y := (contDiffAt_norm ℝ hreg).comp y hNφ.fst
  have : alphaN ch N = fun z => (N (ch.φ z)).2 * (‖(N (ch.φ z)).1‖)⁻¹ := by
    funext z; rw [alphaN, div_eq_mul_inv]
  rw [this]
  exact hNφ.snd.mul (hn.inv (norm_ne_zero_iff.mpr hreg))

lemma contDiffAt_zVec (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ContDiffAt ℝ 1 (zVec ch N b) y := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (zVec_eventually b hN hy)
  exact ((contDiffAt_alphaN hN hy hreg).smul
    ((contDiffOn_xiVec b).contDiffAt (ch.isOpen.mem_nhds hy))).const_smul _

/-- **`div(α|G| lift Z) = |G| (Zα + 2nα²)`** (from `div Ξ = 4n c N_T`, the divergence of Z = Jν_H in chart form). -/
theorem divB_zVec (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    divB b (zVec ch N b) y = sigmaHDensity ch N b y *
      (ZalphaC ch N y + 2 * (Module.finrank ℂ V : ℝ) * alphaN ch N y ^ 2) := by
  have hd1 : DifferentiableAt ℝ (alphaN ch N) y :=
    (contDiffAt_alphaN hN hy hreg).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ (xiVec b ch) y :=
    ((contDiffOn_xiVec b).contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
  have hdiv : divB b (zVec ch N b) y =
      orientC ch N b y / 2 * divB b (fun z => alphaN ch N z • xiVec b ch z) y := by
    have hcd : DifferentiableAt ℝ (fun z => alphaN ch N z • xiVec b ch z) y := hd1.smul hd2
    simp only [divB, (zVec_eventually b hN hy).fderiv_eq]
    rw [fderiv_fun_const_smul hcd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_apply, map_smul, smul_eq_mul]
  rw [hdiv, divB_smul b hd1 hd2, divB_xiVec b hN hy, xiVec_eq_lift b hN hy hreg, map_smul,
    fderiv_alphaN_lift hN hy hreg, sigmaH_eq b hN hy]
  have hZ : ZalphaC ch N y = fderiv ℝ (tiltC ch N) y (lift ch y (I • nuC ch N y)) /
      Real.cos (tiltC ch N y) ^ 2 := rfl
  have hn : ‖(N (ch.φ y)).1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hα : (N (ch.φ y)).2 = alphaN ch N y * ‖(N (ch.φ y)).1‖ := by
    rw [alphaN, div_mul_cancel₀ _ hn]
  have hm : (Module.finrank ℝ V : ℝ) = 2 * (Module.finrank ℂ V : ℝ) := by
    rw [finrank_real_of_complex]; push_cast; ring
  rw [hZ, hα, hm, ← sign_mul_self (chartDet ch N b y), orientC, smul_eq_mul]
  ring

end PansuC2
