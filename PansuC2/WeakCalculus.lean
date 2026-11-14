/-
The weak horizontal calculus on `Σ`: "Horizontal calculus on `Σ`",
  the Jacobi potential q = |𝔖|² + 4Zα + 2(n+1)α² and the weak statements of CKL-RIG Proposition 3.3.

Everything is in chart form, as in the rest of the project. A function on `Σ` is an ambient function
`f : V × ℝ → ℝ` read through the charts (`f ∘ φ_i`); a horizontal tangent field is given by its horizontal
part `Y : V × ℝ → V` (`Y p ∈ ν_H(p)^⊥`), and at `φ(y)` its chart vector is `lift ch y (Y (φ y))`.

* `gradPair ch N f g y = ⟨∇^H_Σ f, ∇^H_Σ g⟩(φ(y)) = Σ_a (E_a f)(E_a g)` over the frame `hframe` of
  `𝒟 ∩ TΣ`, with `E_a f = D(f∘φ)_y[lift E_a]`;
* `shapeForm ch N y X Y = ⟨𝔖X, Y⟩ = ½(⟨∇_X ν_H, Y⟩ + ⟨∇_Y ν_H, X⟩)` (the horizontal shape operator is
  the symmetric part of `X ↦ dν_H(X)`), `shapeSqC = |𝔖|² = Σ_{a,b} ⟨𝔖E_a,E_b⟩²`;
* `alphaC = α = tan u`, `ZalphaC = Zα = sec²u Zu`, and the Jacobi potential
  `qC = |𝔖|² + 4Zα + 2(n+1)α²` (the Jacobi potential q = |𝔖|² + 4Zα + 2(n+1)α²);
* `HPerimeterData.jacobiForm σ N f g = 𝒥(f,g) = ∫_Σ (⟨∇^H_Σ f, ∇^H_Σ g⟩ − q f g) dσ_H`;
* test functions `C¹_c(Σ_reg)` (`IsRegTest`: `C¹` along every chart and zero on `{|N_H| ≤ τ}` for some
  `τ > 0`; for compact `Σ` these are exactly the `C¹` functions with compact support in `Σ_reg`).

Sanity: `tr 𝔖 = H₀` (`frameSum_shapeForm_self`), `𝒥` is symmetric. Product and chain rules for `E_a`, and chart
independence of `E_a f`, `⟨∇f, ∇g⟩`, `dirDer`, `|𝔖|²`, `Zα`, `α` and `q` (`*_trans`).

The definitions and first lemmas are in `ChartCalculus.lean`.
-/
module

public import PansuC2.ChartPartition
public import PansuC2.DivergenceExtension
public import PansuC2.ChartLift
public import PansuC2.FirstVariation
public import PansuC2.FluxIdentity
public import PansuC2.ChartCalculus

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
section Trans
variable [FiniteDimensional ℝ E] {ch ch' : C2Chart E S} {N : V × ℝ → V × ℝ}


/-- `|𝔖|²` does not depend on the chart. -/
lemma shapeSqC_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch')
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    shapeSqC ch N y = shapeSqC ch' N (trans ch ch' y) := by
  have hφx : ch'.φ (trans ch ch' y) = ch.φ y := φ_trans hy
  simp only [shapeSqC]
  rw [hφx]
  unfold frameSum
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [shapeForm_trans hE hN' hinj' hy hreg (hframe (N (ch.φ y)) k).2 (hframe (N (ch.φ y)) l).2]

lemma tiltC_trans {y : E} (hy : y ∈ overlap ch ch') : tiltC ch N y = tiltC ch' N (trans ch ch' y) := by
  simp [tiltC, φ_trans hy]

lemma alphaC_trans {y : E} (hy : y ∈ overlap ch ch') :
    alphaC ch N y = alphaC ch' N (trans ch ch' y) := by
  simp only [alphaC, tiltC_trans hy]

/-- `Zα` does not depend on the chart. -/
lemma ZalphaC_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch')
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    ZalphaC ch N y = ZalphaC ch' N (trans ch ch' y) := by
  simp only [ZalphaC, ZuC_trans hE hN' hinj' hy hreg, tiltC_trans hy]

/-- **Chart independence of the Jacobi potential** `q_Σ`. -/
lemma qC_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch')
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    qC ch N y = qC ch' N (trans ch ch' y) := by
  simp only [qC, shapeSqC_trans hE hN' hinj' hy hreg, ZalphaC_trans hE hN' hinj' hy hreg,
    alphaC_trans hy]

end Trans

/-! ### Frame sums of products and of bilinear forms through a fixed basis -/

section FrameBilin

/-- Polarized `frame_sum_eq`: `Σ_a ℓ₁(E_a)ℓ₂(E_a) = Σ_k ℓ₁(Pe_k)ℓ₂(Pe_k)`. -/
theorem frame_sum_mul_eq {ν : V} (hν : ‖ν‖ = 1) {H : Submodule ℝ V} (hH : H = (ℝ ∙ ν)ᗮ)
    {ι : Type*} [Fintype ι] (Eb : OrthonormalBasis ι ℝ H) (ℓ₁ ℓ₂ : V →ₗ[ℝ] ℝ) :
    ∑ a, ℓ₁ (Eb a : V) * ℓ₂ (Eb a : V) =
      ∑ k, ℓ₁ (projPerp ν (eV k)) * ℓ₂ (projPerp ν (eV k)) := by
  have hp := frame_sum_eq hν hH Eb (ℓ₁ + ℓ₂)
  have hm := frame_sum_eq hν hH Eb (ℓ₁ - ℓ₂)
  simp only [Real.norm_eq_abs, sq_abs, LinearMap.add_apply, LinearMap.sub_apply] at hp hm
  have e : ∀ x y : ℝ, x * y = ((x + y) ^ 2 - (x - y) ^ 2) / 4 := fun x y => by ring
  simp only [e, ← Finset.sum_div, Finset.sum_sub_distrib, hp, hm]

/-- `Σ_{a,b} B(E_a,E_b)² = Σ_{k,l} B(Pe_k,Pe_l)²` for a bilinear form `B`. -/
theorem frame_sum_sq_bilin_eq {ν : V} (hν : ‖ν‖ = 1) {H : Submodule ℝ V} (hH : H = (ℝ ∙ ν)ᗮ)
    {ι : Type*} [Fintype ι] (Eb : OrthonormalBasis ι ℝ H) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ a, ∑ b, B (Eb a : V) (Eb b : V) ^ 2 =
      ∑ k, ∑ l, B (projPerp ν (eV k)) (projPerp ν (eV l)) ^ 2 := by
  have h1 : ∀ a, ∑ b, B (Eb a : V) (Eb b : V) ^ 2 =
      ∑ l, B (Eb a : V) (projPerp ν (eV l)) ^ 2 := by
    intro a
    simpa only [sq] using frame_sum_mul_eq hν hH Eb (B (Eb a : V)) (B (Eb a : V))
  have h2 : ∀ l, ∑ a, B (Eb a : V) (projPerp ν (eV l)) ^ 2 =
      ∑ k, B (projPerp ν (eV k)) (projPerp ν (eV l)) ^ 2 := by
    intro l
    simpa only [sq, LinearMap.flip_apply] using
      frame_sum_mul_eq hν hH Eb (B.flip (projPerp ν (eV l))) (B.flip (projPerp ν (eV l)))
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [h2]
  exact Finset.sum_comm

end FrameBilin

/-! ### Basis-free formulas and continuity on `Σ_reg` -/

section Continuity

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) [FiniteDimensional ℝ E]
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

variable (ch N) in
/-- `⟨𝔖X, Y⟩` with the Cramer lift `liftC`, as a bilinear form on `V`. -/
def shapeFormL (y : E) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => (rip (fderiv ℝ (nuC ch N) y (liftC b ch N y X)) Y +
      rip (fderiv ℝ (nuC ch N) y (liftC b ch N y Y)) X) / 2)
    (fun X X' Y => by
      have h := (liftCL b ch N y).map_add X X'
      simp only [liftCL, LinearMap.coe_mk, AddHom.coe_mk] at h
      simp only [h, map_add, rip_add_left, rip_add_right]; ring)
    (fun r X Y => by
      have h := (liftCL b ch N y).map_smul r X
      simp only [liftCL, LinearMap.coe_mk, AddHom.coe_mk] at h
      simp only [h, map_smul, rip_rsmul_left, rip_rsmul_right, smul_eq_mul]; ring)
    (fun X Y Y' => by
      have h := (liftCL b ch N y).map_add Y Y'
      simp only [liftCL, LinearMap.coe_mk, AddHom.coe_mk] at h
      simp only [h, map_add, rip_add_left, rip_add_right]; ring)
    (fun r X Y => by
      have h := (liftCL b ch N y).map_smul r Y
      simp only [liftCL, LinearMap.coe_mk, AddHom.coe_mk] at h
      simp only [h, map_smul, rip_rsmul_left, rip_rsmul_right, smul_eq_mul]; ring)

variable (ch N) in
/-- `|𝔖|² = Σ_{k,l} ⟨𝔖Pe_k, Pe_l⟩²` (basis-free formula, continuous on `Σ_reg`). -/
def shapeSqForm (y : E) : ℝ :=
  ∑ k, ∑ l, shapeFormL b ch N y (projPerp (nuC ch N y) (eV k)) (projPerp (nuC ch N y) (eV l)) ^ 2

lemma shapeFormL_apply (y : E) (X Y : V) :
    shapeFormL b ch N y X Y = (rip (fderiv ℝ (nuC ch N) y (liftC b ch N y X)) Y +
      rip (fderiv ℝ (nuC ch N) y (liftC b ch N y Y)) X) / 2 := rfl

lemma shapeSqC_eq_form (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    shapeSqC ch N y = shapeSqForm b ch N y := by
  have h := frame_sum_sq_bilin_eq (ν := nuC ch N y) (norm_nuOf hreg) (horSpace_eq hreg)
    (hframe (N (ch.φ y))) (shapeFormL b ch N y)
  rw [shapeSqC, frameSum, shapeSqForm, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [frameSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [shapeFormL_apply, shapeForm, liftC_eq b hE hN hy (hframe (N (ch.φ y)) k).2,
    liftC_eq b hE hN hy (hframe (N (ch.φ y)) l).2]

lemma continuousAt_fderiv_nuC (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ContinuousAt (fderiv ℝ (nuC ch N)) y :=
  ((contDiffAt_nuC hN hy hreg).fderiv_right (m := 0) le_rfl).continuousAt

lemma continuousOn_shapeSqForm (hN : ChartNormal ch N) :
    ContinuousOn (shapeSqForm b ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  intro y hyr
  obtain ⟨hy, hreg⟩ := hyr
  have hν := continuousAt_nuC hN hy hreg
  have hD := continuousAt_fderiv_nuC hN hy hreg
  refine ContinuousAt.continuousWithinAt ?_
  have hP : ∀ k, ContinuousAt (fun z => projPerp (nuC ch N z) (eV k)) y :=
    fun k => continuousAt_projPerp hν _
  have hT : ∀ k l, ContinuousAt (fun z => rip (fderiv ℝ (nuC ch N) z
      (liftC b ch N z (projPerp (nuC ch N z) (eV k)))) (projPerp (nuC ch N z) (eV l))) y := by
    intro k l
    simp only [rip_eq_real_inner]
    exact (hD.clm_apply (continuousAt_liftC_comp b hN hy (hP k))).inner (hP l)
  refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ContinuousAt.pow ?_ 2
  simp only [shapeFormL_apply]
  exact ((hT k l).add (hT l k)).div_const 2

/-- `Zu` through the Cramer lift. -/
lemma ZuC_eq_liftC (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) :
    ZuC ch N y = uDer ch N y (liftC b ch N y (I • nuC ch N y)) := by
  rw [ZuC, liftC_eq b hE hN hy (nuC_mem y)]

lemma continuousOn_ZuC (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) :
    ContinuousOn (ZuC ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  have b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by rw [hE, finrank_real_of_complex])
  intro y hyr
  obtain ⟨hy, hreg⟩ := hyr
  have hν := continuousAt_nuC hN hy hreg
  have hu : ContinuousAt (uDer ch N) y :=
    ((contDiffAt_tiltC hN hy hreg).fderiv_right (m := 0) le_rfl).continuousAt
  have h : ContinuousAt (fun z => uDer ch N z (liftC b ch N z (I • nuC ch N z))) y :=
    hu.clm_apply (continuousAt_liftC_comp b hN hy (hν.const_smul I))
  refine (h.congr ?_).continuousWithinAt
  filter_upwards [ch.isOpen.mem_nhds hy] with z hz
  exact (ZuC_eq_liftC b hE hN hz).symm

lemma cos_tiltC (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    Real.cos (tiltC ch N y) = ‖(N (ch.φ y)).1‖ :=
  cos_tiltOf (hN.unit _ (ch.mapsTo hy))

lemma continuousOn_alphaC (hN : ChartNormal ch N) :
    ContinuousOn (alphaC ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  intro y hyr
  have hc : Real.cos (tiltC ch N y) ≠ 0 := by
    rw [cos_tiltC hN hyr.1]; exact norm_ne_zero_iff.mpr hyr.2
  exact ((Real.continuousAt_tan.mpr hc).comp
    (contDiffAt_tiltC hN hyr.1 hyr.2).continuousAt).continuousWithinAt

/-- **The Jacobi potential is continuous on `Σ_reg`.** -/
theorem continuousOn_qC (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) :
    ContinuousOn (qC ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  have b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by rw [hE, finrank_real_of_complex])
  have hS : ContinuousOn (shapeSqC ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} :=
    (continuousOn_shapeSqForm b hN).congr fun y hyr => shapeSqC_eq_form b hE hN hyr.1 hyr.2
  have hZ : ContinuousOn (ZalphaC ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
    refine (continuousOn_ZuC hE hN).div
      ((Real.continuous_cos.comp_continuousOn ((continuousOn_tiltC hN).mono
        (fun y (hy : y ∈ {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0}) => hy.1))).pow 2) fun y hyr => ?_
    rw [cos_tiltC hN hyr.1]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hyr.2)
  show ContinuousOn (fun y => shapeSqC ch N y + 4 * ZalphaC ch N y +
    2 * ((Module.finrank ℂ V : ℝ) + 1) * alphaC ch N y ^ 2) _
  exact (hS.add (continuousOn_const.mul hZ)).add
    (continuousOn_const.mul ((continuousOn_alphaC hN).pow 2))

end Continuity

/-! ### Test functions, the Jacobi form, weak statements -/

section Weak

variable {ι : Type*} (c : ι → C2Chart E S) (N : V × ℝ → V × ℝ)

/-- **Test functions** `ψ ∈ C¹_c(Σ_reg)`: `C¹` on `Σ` (along every chart) and zero on `{|N_H| ≤ τ}` for some
`τ > 0`. On a compact `Σ` these are the `C¹` functions with compact support in `Σ_reg`. -/
def IsRegTest (ψ : V × ℝ → ℝ) : Prop :=
  IsChartC1 c ψ ∧ ∃ τ > 0, ∀ p ∈ S, ‖(N p).1‖ ≤ τ → ψ p = 0

/-- `f ∈ C¹(Σ_reg)`: `f ∘ φ_i` is `C¹` on the noncharacteristic part of every chart. -/
def IsRegC1 (f : V × ℝ → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ 1 (fun y => f ((c i).φ y)) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0}

/-- The density of the Jacobi form in chart `i`: `⟨∇f, ∇g⟩ − q f g`. -/
def jacDens (f g : V × ℝ → ℝ) (i : ι) (y : E) : ℝ :=
  gradPair (c i) N f g y - qC (c i) N y * f ((c i).φ y) * g ((c i).φ y)

variable {c N}

lemma IsChartC1.isRegC1 {f : V × ℝ → ℝ} (hf : IsChartC1 c f) : IsRegC1 c N f :=
  fun i => (hf i).mono fun _ hy => hy.1

lemma IsRegTest.isRegC1 {ψ : V × ℝ → ℝ} (hψ : IsRegTest c N ψ) : IsRegC1 c N ψ :=
  hψ.1.isRegC1

lemma jacDens_comm (f g : V × ℝ → ℝ) (i : ι) (y : E) : jacDens c N f g i y = jacDens c N g f i y := by
  simp only [jacDens, gradPair_comm f g]; ring

/-- A test function vanishes identically near `{|N_H| < τ}` in every chart. -/
lemma IsRegTest.eventually_zero {ψ : V × ℝ → ℝ} (hN : IsUnitNormal S c N) (hψ : IsRegTest c N ψ) :
    ∃ τ > 0, ∀ i, ∀ y ∈ (c i).U, ‖(N ((c i).φ y)).1‖ < τ →
      (fun z => ψ ((c i).φ z)) =ᶠ[𝓝 y] fun _ => 0 := by
  obtain ⟨τ, hτ, h0⟩ := hψ.2
  refine ⟨τ, hτ, fun i y hy hlt => ?_⟩
  have hc := continuousAt_normN (hN.chart i) hy
  filter_upwards [(c i).isOpen.mem_nhds hy, hc.eventually (gt_mem_nhds hlt)] with z hz hlt'
  exact h0 _ ((c i).mapsTo hz) hlt'.le

lemma horDer_eq_zero_of_eventually {ch : C2Chart E S} {ψ : V × ℝ → ℝ} {y : E}
    (h : (fun z => ψ (ch.φ z)) =ᶠ[𝓝 y] fun _ => 0) (X : V) : horDer ch ψ y X = 0 := by
  simp only [horDer, h.fderiv_eq, fderiv_const_apply, zero_apply]

lemma gradPair_eq_zero_of_eventually {ch : C2Chart E S} {f ψ : V × ℝ → ℝ} {y : E}
    (h : (fun z => ψ (ch.φ z)) =ᶠ[𝓝 y] fun _ => 0) : gradPair ch N f ψ y = 0 := by
  simp only [gradPair, frameSum, horDer_eq_zero_of_eventually h, mul_zero, Finset.sum_const_zero]

variable [FiniteDimensional ℝ E]

/-- `⟨∇f, ∇g⟩ = Σ_k (Pe_k f)(Pe_k g)` (basis-free formula). -/
lemma gradPair_eq_form (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) {ch : C2Chart E S} (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) (f g : V × ℝ → ℝ) :
    gradPair ch N f g y = ∑ k,
      fderiv ℝ (fun z => f (ch.φ z)) y (liftC b ch N y (projPerp (nuC ch N y) (eV k))) *
      fderiv ℝ (fun z => g (ch.φ z)) y (liftC b ch N y (projPerp (nuC ch N y) (eV k))) := by
  have h := frame_sum_mul_eq (ν := nuC ch N y) (norm_nuOf hreg) (horSpace_eq hreg)
    (hframe (N (ch.φ y)))
    ((fderiv ℝ (fun z => f (ch.φ z)) y : E →ₗ[ℝ] ℝ) ∘ₗ liftCL b ch N y)
    ((fderiv ℝ (fun z => g (ch.φ z)) y : E →ₗ[ℝ] ℝ) ∘ₗ liftCL b ch N y)
  simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe] at h
  rw [gradPair, frameSum]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans h
  rw [horDer, horDer, ← liftC_eq b hE hN hy (hframe (N (ch.φ y)) k).2]
  rfl

/-- `⟨∇f, ∇g⟩` is continuous on `Σ_reg` for `f, g ∈ C¹(Σ_reg)`. -/
lemma continuousOn_gradPair (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {ch : C2Chart E S} (hN : ChartNormal ch N) {f g : V × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun y => f (ch.φ y)) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0})
    (hg : ContDiffOn ℝ 1 (fun y => g (ch.φ y)) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0}) :
    ContinuousOn (gradPair ch N f g) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  have b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by rw [hE, finrank_real_of_complex])
  have ho := isOpen_reg hN
  intro y hyr
  have hn : {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} ∈ 𝓝 y := ho.mem_nhds hyr
  have hν := continuousAt_nuC hN hyr.1 hyr.2
  have hDf : ContinuousAt (fderiv ℝ (fun z => f (ch.φ z))) y :=
    (hf.continuousOn_fderiv_of_isOpen ho le_rfl).continuousAt hn
  have hDg : ContinuousAt (fderiv ℝ (fun z => g (ch.φ z))) y :=
    (hg.continuousOn_fderiv_of_isOpen ho le_rfl).continuousAt hn
  have h : ContinuousAt (fun z => ∑ k,
      fderiv ℝ (fun z => f (ch.φ z)) z (liftC b ch N z (projPerp (nuC ch N z) (eV k))) *
      fderiv ℝ (fun z => g (ch.φ z)) z (liftC b ch N z (projPerp (nuC ch N z) (eV k)))) y := by
    refine tendsto_finsetSum _ fun k _ => ?_
    have hl := continuousAt_liftC_comp b hN hyr.1 (continuousAt_projPerp hν (eV k))
    exact (hDf.clm_apply hl).mul (hDg.clm_apply hl)
  refine (h.congr ?_).continuousWithinAt
  filter_upwards [hn] with z hz
  exact (gradPair_eq_form b hE hN hz.1 hz.2 f g).symm

/-- The Jacobi density `⟨∇f,∇ψ⟩ − q f ψ` of a `C¹(Σ_reg)` function and a test function is continuous on
the whole chart (it vanishes near `Σ_char`). -/
lemma continuousOn_jacDens (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : IsUnitNormal S c N) {f ψ : V × ℝ → ℝ} (hf : IsRegC1 c N f) (hψ : IsRegTest c N ψ)
    (i : ι) : ContinuousOn (jacDens c N f ψ i) (c i).U := by
  obtain ⟨τ, hτ, hz⟩ := hψ.eventually_zero hN
  refine continuousOn_of_char_zero (hN.chart i) (fun y hy hreg => ?_) fun y hy hc => ?_
  · have hr : {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} ∈ 𝓝 y :=
      (isOpen_reg (hN.chart i)).mem_nhds ⟨hy, hreg⟩
    have h1 := (continuousOn_gradPair hE (hN.chart i) (hf i) (hψ.isRegC1 i)).continuousAt hr
    have h2 := (continuousOn_qC hE (hN.chart i)).continuousAt hr
    have h3 := ((hf i).continuousOn.continuousAt hr)
    have h4 := ((hψ.isRegC1 i).continuousOn.continuousAt hr)
    exact h1.sub ((h2.mul h3).mul h4)
  · have hlt : ‖(N ((c i).φ y)).1‖ < τ := by rw [hc, norm_zero]; exact hτ
    have h0 := hz i y hy hlt
    have hev : ∀ᶠ z in 𝓝 y, z ∈ (c i).U ∧ ‖(N ((c i).φ z)).1‖ < τ :=
      Filter.Eventually.and ((c i).isOpen.mem_nhds hy) ((continuousAt_normN (hN.chart i) hy).eventually
        (gt_mem_nhds hlt))
    filter_upwards [hev] with z hz'
    have h0' := hz i z hz'.1 hz'.2
    simp only [jacDens, gradPair_eq_zero_of_eventually h0', h0'.self_of_nhds, mul_zero, sub_zero]

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] (σ : HPerimeterData S c) (N)

/-- **The horizontal Jacobi form** (the Jacobi potential q = |𝔖|² + 4Zα + 2(n+1)α²):
`𝒥(f, g) = ∫_Σ (⟨∇^H_Σ f, ∇^H_Σ g⟩ − q_Σ f g) dσ_H`. -/
def jacobiForm (f g : V × ℝ → ℝ) : ℝ := σ.integral N (jacDens c N f g)

variable {σ N}

lemma jacobiForm_comm (f g : V × ℝ → ℝ) : σ.jacobiForm N f g = σ.jacobiForm N g f := by
  simp only [jacobiForm, HPerimeterData.integral, jacDens_comm f g]

/-- **`𝒥(f, ψ)` is an absolutely convergent integral** for `f ∈ C¹(Σ_reg)` and `ψ ∈ C¹_c(Σ_reg)`. -/
theorem integrable_jacDens (hV : 0 < Module.finrank ℂ V) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : IsUnitNormal S c N) {f ψ : V × ℝ → ℝ} (hf : IsRegC1 c N f) (hψ : IsRegTest c N ψ) :
    σ.Integrable N (jacDens c N f ψ) := by
  intro i hi
  have hc : ContinuousOn (fun y => σ.weight N i y * jacDens c N f ψ i y) (c i).U :=
    (σ.continuousOn_weight hN i).mul (continuousOn_jacDens hE hN hf hψ i)
  refine σ.integrableOn_of_reg hV hE hN hi (hc.mono fun y hy => hy.1) (fun y hy h0 => ?_)
    fun K hK hKU => ?_
  · simp [HPerimeterData.weight, h0]
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
    exact ⟨C, fun y hy _ => by simpa [Real.norm_eq_abs] using hC y hy⟩

end HPerimeterData

end Weak

end PansuC2
