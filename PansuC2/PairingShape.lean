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

The definitions and first lemmas are in `ShapeOperator.lean`.
-/
module

public import PansuC2.ChartPartition
public import PansuC2.LocalPairing
public import PansuC2.ModelSanity
public import PansuC2.WeakCalculus
public import PansuC2.ShapeOperator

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
section Tangency
variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}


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
