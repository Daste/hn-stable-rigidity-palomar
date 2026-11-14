/-
**the Hessian of vertical fields**: the Hessian of vertical fields `a₁T`, `a₂T`.

For a vertical field `aT` the chart map `φ + r a₁T + s a₂T` only changes the `t`-coordinate, the cofactor
vector `G` is affine and the volume density is affine in `(r, s)`: `G_{a₁T a₂T} = 0`, `v_{a₁T a₂T} = 0`
(`gmix_vertical`, `vmix_vertical`). At a noncharacteristic point
`Ġ_{aT} = c|N_H| (α ∇a − (e₀a) ν_H)` (`gdot_vertical`; `c` the chart determinant, `e₀` the tangent vector
with `Dφ e₀ = T − α ν̃`), hence `b(a₁T, a₂T) = |G| α² ⟨∇a₁, ∇a₂⟩` (`hdensP_vertical`). Integrated:

  `Hess_h(a₁T, a₂T) = ∫_Σ α² ⟨∇^H_Σ a₁, ∇^H_Σ a₂⟩ dσ_H` (`hessF_vertical`),

for all `C¹` functions `a₁, a₂` (the source states it in a characteristic chart for functions of `z` with
compact support; the identity is chart independent and global). The linear algebra behind
`gdot_vertical` was checked numerically beforehand (script not included).
-/
module

public import PansuC2.PairingNormal
public import PansuC2.PairingTangent

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-- The vertical field `aT`. -/
def vertF (a : V × ℝ → ℝ) : V × ℝ → V × ℝ := fun p => a p • eT

lemma contDiff_vertF {a : V × ℝ → ℝ} {k : ℕ∞} (ha : ContDiff ℝ k a) : ContDiff ℝ k (vertF a) :=
  ha.smul contDiff_const

section Pointwise

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma horD_vertF (a : V × ℝ → ℝ) (p : V × ℝ) (X : V) : horD (vertF a p) X = 0 := by
  simp [horD, vertF, eT]

lemma fderiv_vertF_comp {a : V × ℝ → ℝ} {y : E} (ha : DifferentiableAt ℝ (fun z => a (ch.φ z)) y)
    (v : E) : fderiv ℝ (vertF a ∘ ch.φ) y v = fderiv ℝ (fun z => a (ch.φ z)) y v • eT := by
  have : vertF a ∘ ch.φ = fun z => a (ch.φ z) • (eT : V × ℝ) := rfl
  rw [this, fderiv_smul_const ha]
  rfl

/-- `eT = Dφ e₀ + α ν̃` at a noncharacteristic point. -/
lemma eT_decomp (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    (eT : V × ℝ) = fderiv ℝ ch.φ y (e0C ch N y) + alphaN ch N y • nuHor ch N y := by
  rw [fderiv_e0C hE hN hy hreg, nuHor_apply]
  ext
  · simp [u0C, eT, hor]
  · simp [u0C, eT, hor]

/-- **`Ġ` of a vertical field** (`N_H ≠ 0`): `Ġ_{aT} = c|N_H| (α ∇a − (e₀ a) ν_H)`. -/
theorem gdot_vertical (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {a : V × ℝ → ℝ}
    (ha : DifferentiableAt ℝ (fun z => a (ch.φ z)) y) :
    gdot ch b (vertF a) y = (chartDet ch N b y * ‖(N (ch.φ y)).1‖) •
      (alphaN ch N y • gradV ch N (fun z => a (ch.φ z)) y -
        fderiv ℝ (fun z => a (ch.φ z)) y (e0C ch N y) • nuC ch N y) := by
  set M := N (ch.φ y)
  set cd := chartDet ch N b y
  set α := alphaN ch N y
  set ν := nuC ch N y
  set D := fderiv ℝ ch.φ y
  set ψ : E → ℝ := fun z => a (ch.φ z)
  apply ext_inner_right ℝ
  intro X
  rw [← rip_eq_real_inner, ← rip_eq_real_inner, rip_gdot_eq, horD_vertF, map_zero, zero_add]
  have hM : ∀ v, (fderiv ℝ (vertF a ∘ ch.φ) y : E →ₗ[ℝ] V × ℝ) v =
      (D : E →ₗ[ℝ] V × ℝ) (((fderiv ℝ ψ y : E →ₗ[ℝ] ℝ).smulRight (e0C ch N y)) v) +
        (α • (fderiv ℝ ψ y : E →ₗ[ℝ] ℝ)) v • nuHor ch N y := by
    intro v
    simp only [ContinuousLinearMap.coe_coe, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, map_smul]
    rw [fderiv_vertF_comp ha, eT_decomp hE hN hy hreg, smul_add, smul_smul]
    congr 1
    rw [mul_comm]
  have hsum : ∑ k, detCol (Function.update (colsD b ch.φ y) k (fderiv ℝ (vertF a ∘ ch.φ) y (b k)))
      (hor (ch.φ y) X) = fderiv ℝ ψ y (e0C ch N y) * (‖M.1‖ * rip ν X * cd) -
        α * rip (gradV ch N ψ y) X * (‖M.1‖ * cd) := by
    rw [hor_decomp hE hN hy hreg X]
    have h := sum_detCol_update_decomp b (D : E →ₗ[ℝ] V × ℝ)
      ((fderiv ℝ ψ y : E →ₗ[ℝ] ℝ).smulRight (e0C ch N y)) (α • (fderiv ℝ ψ y : E →ₗ[ℝ] ℝ))
      (nuHor ch N y) (fderiv ℝ (vertF a ∘ ch.φ) y : E →ₗ[ℝ] V × ℝ) hM
      (lift ch y (projH M X)) (rip ν X)
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [show colsD b ch.φ y = fun j => D (b j) from rfl, h, ← hor_decomp hE hN hy hreg X,
      ← show colsD b ch.φ y = fun j => D (b j) from rfl, detCol_cols_eq b hN hy,
      detCol_cols_eq b hN hy, nuHor_apply, g1pair_hor_nu hreg, g1pair_hor_nu hreg, rip_nuC_self hreg,
      LinearMap.trace_smulRight]
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    rw [rip_gradV hE hN hy]
    ring
  rw [hsum]
  simp only [rip_rsmul_left, rip_sub_left]
  ring

lemma rip_nuC_gradV {y : E} (hreg : (N (ch.φ y)).1 ≠ 0) (ψ : E → ℝ) :
    rip (nuC ch N y) (gradV ch N ψ y) = 0 := by
  have h := mem_horSpace.mp (gradV_mem (ch := ch) (N := N) ψ y)
  rw [nuC_smul_eq hreg, rip_rsmul_left] at h
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd (norm_eq_zero.mp h0) hreg
  · exact h0

/-- `G_{a₁T a₂T} = 0`. -/
theorem gmix_vertical (a₁ a₂ : V × ℝ → ℝ) {y : E}
    (h₁ : DifferentiableAt ℝ (fun z => a₁ (ch.φ z)) y)
    (h₂ : DifferentiableAt ℝ (fun z => a₂ (ch.φ z)) y) :
    gmix ch b (vertF a₁) (vertF a₂) y = 0 := by
  apply ext_inner_right ℝ
  intro X
  rw [← rip_eq_real_inner, inner_zero_left, rip_gmix_eq, horD_vertF, horD_vertF]
  simp only [map_zero, Finset.sum_const_zero, zero_add, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  split_ifs with hlk
  · rfl
  · rw [fderiv_vertF_comp h₁, fderiv_vertF_comp h₂, detCol_update_smul,
      Function.update_comm (fun h => hlk h.symm : k ≠ l), detCol_update_smul]
    have h0 : detCol (Function.update (Function.update (colsD b ch.φ y) l eT) k eT)
        (hor (ch.φ y) X) = 0 := by
      refine detCol_eq_zero_of_eq _ _ (i := k) (j := l) (Ne.symm hlk) ?_
      simp [Function.update_of_ne hlk, Function.update_of_ne (Ne.symm hlk)]
    rw [h0]; ring

/-- `v_{a₁T a₂T} = 0` (everywhere). -/
theorem vmix_vertical (a₁ a₂ : V × ℝ → ℝ) {y : E}
    (h₁ : DifferentiableAt ℝ (fun z => a₁ (ch.φ z)) y)
    (h₂ : DifferentiableAt ℝ (fun z => a₂ (ch.φ z)) y) :
    vmix ch b (vertF a₁) (vertF a₂) y = 0 := by
  have hz : ∀ {a : V × ℝ → ℝ}, DifferentiableAt ℝ (fun z => a (ch.φ z)) y →
      vB ch (vertF a) b y = 0 := by
    intro a ha
    rw [vB_eq_zmat]
    ext k j
    simp [zmat, fderiv_vertF_comp ha, eT]
  simp [vmix, hz h₁, hz h₂]

/-- **The perimeter Hessian density of vertical fields** (`N_H ≠ 0`):
`b(a₁T, a₂T) = |G| α² ⟨∇a₁, ∇a₂⟩`. -/
theorem hdensP_vertical (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {a₁ a₂ : V × ℝ → ℝ}
    (h₁ : DifferentiableAt ℝ (fun z => a₁ (ch.φ z)) y)
    (h₂ : DifferentiableAt ℝ (fun z => a₂ (ch.φ z)) y) :
    hdensP ch b (vertF a₁) (vertF a₂) y =
      sigmaHDensity ch N b y * (alphaN ch N y ^ 2 * gradPair ch N a₁ a₂ y) := by
  have hcd : chartDet ch N b y ≠ 0 := chartDet_ne_zero hN b hy
  have hn : ‖(N (ch.φ y)).1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hν : rip (nuC ch N y) (nuC ch N y) = 1 := rip_nuC_self hreg
  have hν1 : rip (nuC ch N y) (gradV ch N (fun z => a₁ (ch.φ z)) y) = 0 := rip_nuC_gradV hreg _
  have hν2 : rip (nuC ch N y) (gradV ch N (fun z => a₂ (ch.φ z)) y) = 0 := rip_nuC_gradV hreg _
  have hν1' : rip (gradV ch N (fun z => a₁ (ch.φ z)) y) (nuC ch N y) = 0 := by
    rw [rip_comm]; exact hν1
  have hG : gdens0 ch b y = (-(chartDet ch N b y * ‖(N (ch.φ y)).1‖)) • nuC ch N y :=
    gdens0_eq_nu b hN hy hreg
  have hGn : ‖gdens0 ch b y‖ = |chartDet ch N b y| * ‖(N (ch.φ y)).1‖ := by
    have hνn : ‖nuC ch N y‖ = 1 := norm_nuOf hreg
    rw [hG, norm_smul, norm_neg, norm_mul, Real.norm_eq_abs, norm_norm, hνn, mul_one]
  have hgp : gradPair ch N a₁ a₂ y =
      rip (gradV ch N (fun z => a₁ (ch.φ z)) y) (gradV ch N (fun z => a₂ (ch.φ z)) y) := by
    rw [rip_gradV_gradV hE hN hy]; rfl
  rw [hdensP, gdot_vertical b hE hN hy hreg h₁, gdot_vertical b hE hN hy hreg h₂,
    gmix_vertical b a₁ a₂ h₁ h₂, hGn, hG, sigmaH_eq b hN hy, hgp]
  simp only [rip_rsmul_left, rip_rsmul_right, rip_sub_left, rip_sub_right, rip_zero_right,
    hν, hν1, hν2, hν1', mul_zero, add_zero, sub_zero, zero_sub, mul_one]
  have hnpos : 0 < ‖(N (ch.φ y)).1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  rcases lt_or_gt_of_ne hcd with hneg | hpos
  · rw [abs_of_neg hneg]
    field_simp
    ring
  · rw [abs_of_pos hpos]
    field_simp
    ring

end Pointwise

namespace HPerimeterData

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- **the Hessian of vertical fields**: for `C¹` functions `a₁, a₂`,
`Hess_h(a₁T, a₂T) = ∫_Σ α² ⟨∇^H_Σ a₁, ∇^H_Σ a₂⟩ dσ_H` (every `h`; the volume part vanishes identically). -/
theorem hessF_vertical (h : Module.finrank ℝ E = 𝔪) (hN : IsUnitNormal S c N) (hh : ℝ)
    {a₁ a₂ : V × ℝ → ℝ} (ha₁ : ContDiff ℝ 1 a₁) (ha₂ : ContDiff ℝ 1 a₂) :
    σ.hessF (σ.cbasis h) N hh (vertF a₁) (vertF a₂) =
      σ.integral N fun i y => alphaC (c i) N y ^ 2 * gradPair (c i) N a₁ a₂ y := by
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  have hd : ∀ {a : V × ℝ → ℝ}, ContDiff ℝ 1 a → ∀ i, ∀ y ∈ (c i).U,
      DifferentiableAt ℝ (fun z => a ((c i).φ z)) y := fun ha i y hy =>
    (ha.differentiable one_ne_zero _).comp y
      (((c i).contDiff.contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt (by norm_num))
  have hV : σ.hessV b N (vertF a₁) (vertF a₂) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    refine (setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_).trans
      (integral_zero _ _)
    rw [vmix_vertical b a₁ a₂ (hd ha₁ i y hy) (hd ha₂ i y hy), mul_zero]
  have hw : ∀ i, ∀ y ∈ (c i).U, σ.weight N i y =
      σ.χ i ((c i).φ y) * sigmaHDensity (c i) N b y := by
    intro i y hy
    rw [weight, ← sigmaHDensity_reindex (c i) N σ.basis (finCongr h)]
    rfl
  have hμ : σ.basis.addHaar = b.addHaar := by
    simp only [b, HPerimeterData.cbasis, Module.Basis.addHaar_reindex]
  rw [hessF, hV, mul_zero, sub_zero, hessP, HPerimeterData.integral, hμ]
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  rw [hw i y hy]
  by_cases hr : (N ((c i).φ y)).1 = 0
  · have hG : gdens0 (c i) b y = 0 := by rw [gdens0_chart b (hN.chart i) hy, hr, smul_zero]
    have h0 : hdensP (c i) b (vertF a₁) (vertF a₂) y = 0 := by simp [hdensP, hG]
    rw [h0, sigmaH_eq b (hN.chart i) hy, hr, norm_zero]
    ring
  · rw [hdensP_vertical b hE (hN.chart i) hy hr (hd ha₁ i y hy) (hd ha₂ i y hy),
      alphaC_eq_alphaN (hN.chart i) hy]
    ring

end HPerimeterData

end PansuC2
