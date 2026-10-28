/-
The endomorphism `T₁` (tangential part of `D(Z̃∘φ)`, `Z̃ = hor(φ, Jν_H)`) and the traces needed for
CKL-RIG Lemma 4.2 (the `C³` route).

At a noncharacteristic chart point `y`, with `ν = ν_H`, `Z = Jν`, `α = N_T/|N_H|`, `D = Dφ(y)`,
`T = shapeEnd` (`D(ν̃∘φ)[v] = D(Tv) + αζ(v)ν̃`, `PairingShape.lean`):

* `fderiv_zHor_eq`: `D(Z̃∘φ)[v] = D(T₁ v) + κ(v) ν̃`, `T₁ v = lift(π(J Dν[v])) + ζ₁(v) e₀`,
  `ζ₁(v) = −⟨(Dv)_z, ν⟩`;
* `rip_fderiv_nuC_lift` (the horizontal shape operator of a level set in chart form): `⟨Dν[lift X], Y⟩ = ⟨𝔖X, Y⟩ − α⟨JX, Y⟩` on
  `𝒟 ∩ TΣ`; in particular `⟨𝔖Z, X⟩ = ⟨Dν[lift Z], X⟩` (`shapeForm_Z`);
* `trace_zEnd`: `tr T₁ = (2n − 1)α`;
* `trace_zEnd_comp`: `tr(T₁T) = 2α(H₀ − ⟨𝔖Z, Z⟩)`.

All identities were checked numerically before formalization (random cubic charts in `ℍ²`, `ℍ³`,
mpmath).
-/
module

public import PansuC2.CodazziColumns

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

/-! ### Sums of symmetric and antisymmetric arrays -/

section Arrays

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma sum3_swap13 {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ b, ∑ c, f c b a := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma sum_sym_antisym {ι : Type*} [Fintype ι] (S J : ι → ι → ℝ) (hS : ∀ a b, S a b = S b a)
    (hJ : ∀ a b, J a b = -J b a) : ∑ a, ∑ b, J a b * S a b = 0 := by
  have h : ∑ a, ∑ b, J a b * S a b = -∑ a, ∑ b, J a b * S a b := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hJ b a, hS b a]; ring
  linarith

/-- `Σ_{a,b,c} (S − αJ)_{ab}(S − αJ)_{bc} J_{ac} = −2α Σ_{a,b} S_{ab} G_{ab}` for `S` symmetric, `J`
antisymmetric and `G_{ab} = Σ_c J_{ac}J_{bc}`. -/
lemma sum_sym_antisym3 {ι : Type*} [Fintype ι] (S J G : ι → ι → ℝ) (α : ℝ)
    (hS : ∀ a b, S a b = S b a) (hJ : ∀ a b, J a b = -J b a)
    (hG : ∀ a b, ∑ c, J a c * J b c = G a b) :
    ∑ a, ∑ b, ∑ c, (S a b - α * J a b) * (S b c - α * J b c) * J a c =
      -2 * α * ∑ a, ∑ b, S a b * G a b := by
  have hT1 : ∑ a, ∑ b, ∑ c, S a b * S b c * J a c = 0 := by
    have h := sum3_swap13 fun a b c => S a b * S b c * J a c
    have h' : ∑ a, ∑ b, ∑ c, S c b * S b a * J c a = -∑ a, ∑ b, ∑ c, S a b * S b c * J a c := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      rw [hS c b, hS b a, hJ c a]; ring
    linarith
  have hT4 : ∑ a, ∑ b, ∑ c, J a b * J b c * J a c = 0 := by
    have h := sum3_swap13 fun a b c => J a b * J b c * J a c
    have h' : ∑ a, ∑ b, ∑ c, J c b * J b a * J c a = -∑ a, ∑ b, ∑ c, J a b * J b c * J a c := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      rw [hJ c b, hJ b a, hJ c a]; ring
    linarith
  have hT2 : ∑ a, ∑ b, ∑ c, S a b * J b c * J a c = ∑ a, ∑ b, S a b * G a b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hG a b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hT3 : ∑ a, ∑ b, ∑ c, J a b * S b c * J a c = ∑ a, ∑ b, S a b * G a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hG b c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hJ a b, hJ a c]; ring
  have e : ∑ a, ∑ b, ∑ c, (S a b - α * J a b) * (S b c - α * J b c) * J a c =
      ∑ a, ∑ b, ∑ c, S a b * S b c * J a c - α * ∑ a, ∑ b, ∑ c, S a b * J b c * J a c -
        α * ∑ a, ∑ b, ∑ c, J a b * S b c * J a c + α ^ 2 * ∑ a, ∑ b, ∑ c, J a b * J b c * J a c := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [e, hT1, hT2, hT3, hT4]
  ring

end Arrays

/-! ### Frame lemmas -/

section Frame

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- Parseval for the frame of `𝒟 ∩ TΣ` completed by `ν`:
`Σ_c ⟨E_c, x⟩⟨E_c, x'⟩ = ⟨x, x'⟩ − ⟨x, ν⟩⟨x', ν⟩`. -/
lemma sum_hframe_rip_mul {M : V × ℝ} (h : M.1 ≠ 0) (x x' : V) :
    ∑ c, rip (hframe M c : V) x * rip (hframe M c : V) x' =
      rip x x' - rip x (nuOf M) * rip x' (nuOf M) := by
  have hn : ‖M.1‖ ≠ 0 := norm_ne_zero_iff.mpr h
  set P := projH M
  have hP : ∀ (c : Fin (Module.finrank ℝ (horSpace M))) (z : V),
      rip (hframe M c : V) z = inner ℝ (hframe M c) (P z) := by
    intro c z
    symm
    rw [Submodule.coe_inner, ← rip_eq_real_inner, rip_comm,
      rip_projH_of_mem _ (mem_horSpace.mp (hframe M c).2), rip_comm]
  simp only [hP]
  rw [show ∑ c, inner ℝ (hframe M c) (P x) * inner ℝ (hframe M c) (P x') =
    ∑ c, inner ℝ (P x) (hframe M c) * inner ℝ (hframe M c) (P x') from
      Finset.sum_congr rfl fun c _ => by rw [real_inner_comm],
    (hframe M).sum_inner_mul_inner, Submodule.coe_inner, ← rip_eq_real_inner]
  rw [projH_apply, projH_apply, nuOf_eq_smul]
  simp only [rip_sub_left, rip_sub_right, rip_rsmul_left, rip_rsmul_right, rip_self]
  rw [rip_comm M.1 x']
  field_simp
  ring

/-- The frame expansion of a vector of `𝒟 ∩ TΣ`. -/
lemma sum_hframe_smul {M : V × ℝ} {X : V} (hX : X ∈ horSpace M) :
    ∑ c, rip (hframe M c : V) X • (hframe M c : V) = X := by
  have h := congrArg Subtype.val ((hframe M).sum_repr' (⟨X, hX⟩ : horSpace M))
  rw [Submodule.coe_sum] at h
  calc ∑ c, rip (hframe M c : V) X • (hframe M c : V) =
      ∑ c, ((inner ℝ (hframe M c) (⟨X, hX⟩ : horSpace M) • hframe M c : horSpace M) : V) :=
        Finset.sum_congr rfl fun c _ => by
          rw [Submodule.coe_smul, Submodule.coe_inner, ← rip_eq_real_inner]
    _ = X := h

lemma fderiv_nuC_mem (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    (v : E) : fderiv ℝ (nuC ch N) y v ∈ horSpace (N (ch.φ y)) := by
  rw [mem_horSpace, nuC_smul_eq hreg, rip_rsmul_left, rip_comm,
    rip_nu_fderiv_nuC hN hy hreg v, mul_zero]

/-- **the horizontal shape operator of a level set, chart form**: `⟨Dν[lift X], Y⟩ = ⟨𝔖X, Y⟩ − α⟨JX, Y⟩` for `X, Y ∈ 𝒟 ∩ TΣ`. -/
lemma rip_fderiv_nuC_lift (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {X Y : V}
    (hX : X ∈ horSpace (N (ch.φ y))) (hY : Y ∈ horSpace (N (ch.φ y))) :
    rip (fderiv ℝ (nuC ch N) y (lift ch y X)) Y =
      shapeForm ch N y X Y - alphaN ch N y * rip (I • X) Y := by
  have h := tangency_antisymm hN hy hreg (lift ch y Y) (lift ch y X)
  rw [fderiv_lift hE hN hy hX, fderiv_lift hE hN hy hY, Θc_hor, Θc_hor] at h
  simp only [hor, mul_zero, sub_zero, add_zero] at h
  rw [shapeForm]
  linear_combination h / 2

/-- `⟨𝔖Z, X⟩ = ⟨Dν[lift Z], X⟩` on `𝒟 ∩ TΣ` (`⟨JX, Z⟩ = ⟨X, ν⟩ = 0`). -/
lemma shapeForm_Z (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {X : V}
    (hX : X ∈ horSpace (N (ch.φ y))) :
    shapeForm ch N y (I • nuC ch N y) X =
      rip (fderiv ℝ (nuC ch N) y (lift ch y (I • nuC ch N y))) X := by
  have hZ : I • nuC ch N y ∈ horSpace (N (ch.φ y)) := mem_horSpace.mpr (I_nuC_mem hreg)
  have h1 := rip_fderiv_nuC_lift hE hN hy hreg hZ hX
  have h0 : rip (I • I • nuC ch N y) X = 0 := by
    rw [smul_smul, I_mul_I, neg_one_smul, rip_neg_left]
    have : rip (nuC ch N y) X = 0 := by
      have hX' := mem_horSpace.mp hX
      rw [nuC_smul_eq hreg, rip_rsmul_left] at hX'
      rcases mul_eq_zero.mp hX' with h | h
      · exact absurd h (norm_ne_zero_iff.mpr hreg)
      · exact h
    rw [this, neg_zero]
  rw [h1, h0, mul_zero, sub_zero]

/-- `Σ_{a,b} ⟨JE_a, E_b⟩² = 2n − 2`. -/
lemma sum_rip_I_hframe_sq {M : V × ℝ} (hreg : M.1 ≠ 0) :
    ∑ k, ∑ l, rip (I • (hframe M k : V)) (hframe M l) ^ 2 = 2 * (Module.finrank ℂ V : ℝ) - 2 := by
  set Eb := hframe M
  set ν := nuOf M
  have hIν : rip M.1 (I • ν) = 0 := by
    rw [show ν = ‖M.1‖⁻¹ • M.1 from nuOf_eq_smul M, smul_comm, rip_rsmul_right, rip_comm,
      rip_I_self, mul_zero]
  have hk1 : ∀ k, ‖(Eb k : V)‖ = 1 := fun k => by
    rw [show ‖(Eb k : V)‖ = ‖Eb k‖ from rfl, Eb.orthonormal.1 k]
  have hnsm : M.1 = ‖M.1‖ • ν := by
    rw [show ν = ‖M.1‖⁻¹ • M.1 from nuOf_eq_smul M, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
  have hrow : ∀ k, ∑ l, rip (I • (Eb k : V)) (Eb l) ^ 2 = 1 - rip (Eb k : V) (I • ν) ^ 2 := by
    intro k
    have h := sum_inner_hframe_sq hreg (I • (Eb k : V))
    have hIk : ‖I • (Eb k : V)‖ = 1 := by rw [norm_smul, Complex.norm_I, one_mul, hk1]
    have e1 : rip (I • (Eb k : V)) M.1 = -‖M.1‖ * rip (Eb k : V) (I • ν) := by
      conv_lhs => rw [hnsm]
      rw [rip_rsmul_right, rip_I_left]; ring
    rw [hIk, e1] at h
    have e2 : ∑ l, rip (I • (Eb k : V)) (Eb l) ^ 2 = ∑ l, inner ℝ (Eb l : V) (I • (Eb k : V)) ^ 2 :=
      Finset.sum_congr rfl fun l _ => by rw [rip_comm, rip_eq_real_inner]
    rw [e2, h]
    have hn : ‖M.1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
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

end Frame

/-! ### The endomorphism `T₁` -/

section ZEnd

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

variable (ch N) in
/-- `Z̃ = hor(φ, Jν_H)`: the horizontal tangent vector `Z` as a coordinate vector along the chart. -/
def zHor (y : E) : V × ℝ := hor (ch.φ y) (I • nuC ch N y)

variable (ch N) in
/-- `ζ₁(v) = −⟨(Dφ v)_z, ν⟩` (the `t`-derivative of `hor(·, Jν)` along `v`). -/
def zetaZ (y : E) : E →ₗ[ℝ] ℝ where
  toFun v := -rip (fderiv ℝ ch.φ y v).1 (nuC ch N y)
  map_add' v w := by simp only [map_add, Prod.fst_add, rip_add_left]; ring
  map_smul' r v := by
    simp only [map_smul, Prod.smul_fst, rip_rsmul_left, RingHom.id_apply, smul_eq_mul]; ring

variable (ch N) in
/-- `κ(v) = ⟨J Dν[v], ν⟩ + α ζ₁(v)`, the `ν̃`-component of `D Z̃[v]`. -/
def kappaZ (y : E) : E →ₗ[ℝ] ℝ where
  toFun v := rip (I • fderiv ℝ (nuC ch N) y v) (nuC ch N y) + alphaN ch N y * zetaZ ch N y v
  map_add' v w := by simp only [map_add, smul_add, rip_add_left]; ring
  map_smul' r v := by
    simp only [map_smul, smul_comm (I : ℂ) r, rip_rsmul_left, RingHom.id_apply, smul_eq_mul]; ring

/-- **The endomorphism `T₁ v = lift(π(J Dν[v])) + ζ₁(v) e₀`**, the tangential part of `D Z̃`. -/
def zEnd (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) {y : E}
    (hy : y ∈ ch.U) : E →ₗ[ℝ] E :=
  liftLin hE hN hy ∘ₗ projH (N (ch.φ y)) ∘ₗ (Jequiv : V ≃ₗ[ℝ] V).toLinearMap ∘ₗ
      (fderiv ℝ (nuC ch N) y : E →ₗ[ℝ] V) +
    (zetaZ ch N y).smulRight (e0C ch N y)

lemma zEnd_apply (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (v : E) :
    zEnd hE hN hy v = lift ch y (projH (N (ch.φ y)) (I • fderiv ℝ (nuC ch N) y v)) +
      zetaZ ch N y v • e0C ch N y := rfl

lemma differentiableAt_zHor (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : DifferentiableAt ℝ (zHor ch N) y := by
  have hφd : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hνd : DifferentiableAt ℝ (nuC ch N) y :=
    (contDiffAt_nuC hN hy hreg).differentiableAt (by norm_num)
  exact differentiableAt_hor_comp hφd (hνd.const_smul I)

/-- **`D(Z̃∘φ)[v] = D(T₁ v) + κ(v) ν̃`.** -/
lemma fderiv_zHor_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) (v : E) :
    fderiv ℝ (zHor ch N) y v = fderiv ℝ ch.φ y (zEnd hE hN hy v) + kappaZ ch N y v • nuHor ch N y := by
  have hφd : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hνd : DifferentiableAt ℝ (nuC ch N) y :=
    (contDiffAt_nuC hN hy hreg).differentiableAt (by norm_num)
  have hz : zHor ch N = fun z => hor (ch.φ z) (I • nuC ch N z) := rfl
  have hIν : fderiv ℝ (fun z => I • nuC ch N z) y v = I • fderiv ℝ (nuC ch N) y v := by
    rw [fderiv_fun_const_smul hνd]; rfl
  have hmem : (projH (N (ch.φ y)) (I • fderiv ℝ (nuC ch N) y v) : V) ∈ horSpace (N (ch.φ y)) :=
    (projH (N (ch.φ y)) _).2
  rw [hz, fderiv_hor_comp (X := fun z => I • nuC ch N z) hφd (hνd.const_smul I) v, hIν, zEnd_apply hE hN hy v, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    fderiv_lift hE hN hy hmem, fderiv_e0C hE hN hy hreg, projH_eq_nu hreg]
  ext
  · simp only [hor, horD, u0C, nuHor, kappaZ, zetaZ, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [rip_comm (I • fderiv ℝ (nuC ch N) y v) (nuC ch N y)]
    module
  · simp only [hor, horD, u0C, nuHor, kappaZ, zetaZ, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul, rip_sub_right, rip_rsmul_right, rip_I_I]
    rw [rip_comm (I • fderiv ℝ (nuC ch N) y v) (nuC ch N y)]
    ring

lemma zetaZ_lift (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {X : V}
    (hX : X ∈ horSpace (N (ch.φ y))) : zetaZ ch N y (lift ch y X) = 0 := by
  simp only [zetaZ, LinearMap.coe_mk, AddHom.coe_mk, fderiv_lift hE hN hy hX, hor]
  have hX' := mem_horSpace.mp hX
  rw [nuC_smul_eq hreg, rip_rsmul_left] at hX'
  rcases mul_eq_zero.mp hX' with h | h
  · exact absurd h (norm_ne_zero_iff.mpr hreg)
  · rw [rip_comm, h, neg_zero]

lemma zetaZ_e0C (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    zetaZ ch N y (e0C ch N y) = alphaN ch N y := by
  simp only [zetaZ, LinearMap.coe_mk, AddHom.coe_mk, fderiv_e0C hE hN hy hreg, u0C]
  rw [rip_rsmul_left, rip_nuC_self hreg]; ring

end ZEnd

/-! ### The traces -/

section Traces

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- The frame coefficients `A_{kl} = ⟨Dν[lift E_k], E_l⟩ = S_{kl} − αJ_{kl}` and the frame Parseval
expansion of `⟨Dν[lift X], J E⟩`. -/
lemma rip_fderiv_nuC_I (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) (v : E) (x : V) :
    rip (fderiv ℝ (nuC ch N) y v) x =
      ∑ c, rip (hframe (N (ch.φ y)) c : V) (fderiv ℝ (nuC ch N) y v) *
        rip (hframe (N (ch.φ y)) c : V) x := by
  rw [sum_hframe_rip_mul hreg]
  have h0 : rip (fderiv ℝ (nuC ch N) y v) (nuOf (N (ch.φ y))) = 0 :=
    rip_nu_fderiv_nuC hN hy hreg v
  rw [h0, zero_mul, sub_zero]

/-- **`tr T₁ = (2n − 1)α`.** -/
theorem trace_zEnd (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    LinearMap.trace ℝ E (zEnd hE hN hy) =
      (2 * (Module.finrank ℂ V : ℝ) - 1) * alphaN ch N y := by
  set M := N (ch.φ y)
  set Eb := hframe M
  set α := alphaN ch N y
  set Dν := fderiv ℝ (nuC ch N) y
  set J : Fin (Module.finrank ℝ (horSpace M)) → Fin (Module.finrank ℝ (horSpace M)) → ℝ :=
    fun k c => rip (I • (Eb k : V)) (Eb c)
  set Sf : Fin (Module.finrank ℝ (horSpace M)) → Fin (Module.finrank ℝ (horSpace M)) → ℝ :=
    fun k c => shapeForm ch N y (Eb k) (Eb c)
  rw [zEnd, map_add, LinearMap.trace_smulRight, zetaZ_e0C hE hN hy hreg,
    LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ Eb]
  have hterm : ∀ k, inner ℝ (Eb k) (((projH M ∘ₗ (Jequiv : V ≃ₗ[ℝ] V).toLinearMap ∘ₗ
      (Dν : E →ₗ[ℝ] V)) ∘ₗ liftLin hE hN hy) (Eb k)) =
      -∑ c, J k c * (Sf k c - α * J k c) := by
    intro k
    rw [Submodule.coe_inner, ← rip_eq_real_inner, rip_comm]
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe, liftLin_apply,
      LinearEquiv.coe_coe]
    rw [rip_projH_of_mem _ (mem_horSpace.mp (Eb k).2)]
    change rip (I • Dν (lift ch y (Eb k))) (Eb k) = _
    rw [rip_I_left, rip_fderiv_nuC_I hN hy hreg, neg_inj]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [rip_comm (Eb c : V) (Dν _), rip_fderiv_nuC_lift hE hN hy hreg (Eb k).2 (Eb c).2,
      rip_comm (Eb c : V) (I • (Eb k : V))]
    simp only [J, Sf]; ring
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  have hJ : ∀ a b, J a b = -J b a := fun a b => by
    simp only [J]; rw [rip_I_left, rip_comm]
  have hS : ∀ a b, Sf a b = Sf b a := fun a b => shapeForm_comm (ch := ch) (N := N) y _ _
  have h0 := sum_sym_antisym Sf J hS hJ
  have hsq := sum_rip_I_hframe_sq (M := M) hreg
  have e : ∑ k, -∑ c, J k c * (Sf k c - α * J k c) =
      -∑ k, ∑ c, J k c * Sf k c + α * ∑ k, ∑ c, rip (I • (Eb k : V)) (Eb c) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [J]; ring
  rw [e, h0, hsq]
  ring

/-- `Σ_{a,b} ⟨𝔖E_a, E_b⟩ ⟨E_a, Z⟩⟨E_b, Z⟩ = ⟨𝔖Z, Z⟩`. -/
lemma sum_shapeForm_Z (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    ∑ a, ∑ c, shapeForm ch N y (hframe (N (ch.φ y)) a) (hframe (N (ch.φ y)) c) *
      (rip (hframe (N (ch.φ y)) a : V) (I • nuC ch N y) *
        rip (hframe (N (ch.φ y)) c : V) (I • nuC ch N y)) =
      shapeForm ch N y (I • nuC ch N y) (I • nuC ch N y) := by
  set M := N (ch.φ y)
  set Eb := hframe M
  set Z := I • nuC ch N y
  set B := shapeFormL b ch N y
  have hZ : Z ∈ horSpace M := mem_horSpace.mpr (I_nuC_mem hreg)
  have hB : ∀ X Y : V, X ∈ horSpace M → Y ∈ horSpace M → B X Y = shapeForm ch N y X Y := by
    intro X Y hX hY
    rw [shapeFormL_apply, shapeForm, liftC_eq b hE hN hy hX, liftC_eq b hE hN hy hY]
  have hexp := sum_hframe_smul hZ
  rw [← hB Z Z hZ hZ]
  conv_rhs => rw [← hexp]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [hB _ _ (Eb c).2 (Eb a).2, shapeForm_comm]
  ring

/-- **`tr(T₁T) = 2α(H₀ − ⟨𝔖Z, Z⟩)`.** -/
theorem trace_zEnd_comp (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    LinearMap.trace ℝ E (zEnd hE hN hy ∘ₗ shapeEnd ch N hE hN hy) =
      2 * alphaN ch N y * (H0C ch N y - shapeForm ch N y (I • nuC ch N y) (I • nuC ch N y)) := by
  set M := N (ch.φ y)
  set Eb := hframe M
  set ν := nuC ch N y
  set α := alphaN ch N y
  set Dν := fderiv ℝ (nuC ch N) y
  set L := liftLin hE hN hy
  set A : E →ₗ[ℝ] horSpace M := projH M ∘ₗ (Dν : E →ₗ[ℝ] V)
  set A₁ : E →ₗ[ℝ] horSpace M :=
    projH M ∘ₗ (Jequiv : V ≃ₗ[ℝ] V).toLinearMap ∘ₗ (Dν : E →ₗ[ℝ] V)
  set ζ := zetaL ch N y
  set ζ₁ := zetaZ ch N y
  set e0 := e0C ch N y
  have hT : shapeEnd ch N hE hN hy = L ∘ₗ A + ζ.smulRight e0 := rfl
  have hT₁ : zEnd hE hN hy = L ∘ₗ A₁ + ζ₁.smulRight e0 := rfl
  have hsplit : (L ∘ₗ A₁ + ζ₁.smulRight e0) ∘ₗ (L ∘ₗ A + ζ.smulRight e0) =
      L ∘ₗ ((A₁ ∘ₗ L) ∘ₗ A) + ζ.smulRight (L (A₁ e0)) + (ζ₁ ∘ₗ (L ∘ₗ A)).smulRight e0 +
        ((ζ₁ e0) • ζ).smulRight e0 := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply, map_add,
      map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]
    module
  have hIν : rip M.1 (I • ν) = 0 := I_nuC_mem hreg
  have h1 : ζ (L (A₁ e0)) = 0 := by
    rw [show ζ (L (A₁ e0)) = rip (I • ν) (A₁ e0) from zetaL_lift hE hN hy (A₁ e0).2]
    change rip (I • ν) (projH M (I • Dν e0) : V) = 0
    rw [rip_comm, rip_projH_of_mem _ hIν, rip_I_I, rip_nu_fderiv_nuC hN hy hreg]
  have h2 : (ζ₁ ∘ₗ (L ∘ₗ A)) e0 = 0 := zetaZ_lift hE hN hy hreg (A e0).2
  have h3 : ((ζ₁ e0) • ζ) e0 = 0 := by
    rw [LinearMap.smul_apply, zetaL_e0C hE hN hy hreg, smul_zero]
  rw [hT₁, hT, hsplit, map_add, map_add, map_add, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight, LinearMap.trace_comp_comm', h1, h2, h3,
    add_zero, add_zero, add_zero]
  -- the trace on `𝒟 ∩ TΣ`
  set B : horSpace M →ₗ[ℝ] horSpace M := A ∘ₗ L
  set B₁ : horSpace M →ₗ[ℝ] horSpace M := A₁ ∘ₗ L
  have hcomp : ((A₁ ∘ₗ L) ∘ₗ A) ∘ₗ L = B₁ ∘ₗ B := by rw [LinearMap.comp_assoc]
  set J : Fin (Module.finrank ℝ (horSpace M)) → Fin (Module.finrank ℝ (horSpace M)) → ℝ :=
    fun k c => rip (I • (Eb k : V)) (Eb c)
  set Sf : Fin (Module.finrank ℝ (horSpace M)) → Fin (Module.finrank ℝ (horSpace M)) → ℝ :=
    fun k c => shapeForm ch N y (Eb k) (Eb c)
  have hA : ∀ k c, rip (Dν (lift ch y (Eb k))) (Eb c) = Sf k c - α * J k c := fun k c =>
    rip_fderiv_nuC_lift hE hN hy hreg (Eb k).2 (Eb c).2
  have hB : ∀ X Y : horSpace M, inner ℝ (B X) Y = rip (Dν (lift ch y X)) Y := by
    intro X Y
    rw [Submodule.coe_inner, ← rip_eq_real_inner]
    exact rip_projH_of_mem _ (mem_horSpace.mp Y.2)
  have hB₁ : ∀ X Y : horSpace M, inner ℝ (B₁ X) Y = -rip (Dν (lift ch y X)) (I • (Y : V)) := by
    intro X Y
    rw [Submodule.coe_inner, ← rip_eq_real_inner]
    change rip (projH M (I • Dν (lift ch y X)) : V) Y = _
    rw [rip_projH_of_mem _ (mem_horSpace.mp Y.2), rip_I_left]
  have htr : LinearMap.trace ℝ (horSpace M) (B₁ ∘ₗ B) =
      -∑ k, ∑ l, ∑ c, (Sf k l - α * J k l) * (Sf l c - α * J l c) * J k c := by
    rw [LinearMap.trace_eq_sum_inner _ Eb, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.comp_apply, real_inner_comm]
    conv_lhs => rw [← Eb.sum_repr' (B (Eb k)), map_sum]
    rw [sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, inner_smul_left, conj_trivial, real_inner_comm, hB, hB₁, hA,
      rip_fderiv_nuC_I hN hy hreg, mul_neg, neg_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [rip_comm (Eb c : V) (Dν _), hA, rip_comm (Eb c : V) (I • (Eb k : V))]
    simp only [J]; ring
  have hJ : ∀ a b, J a b = -J b a := fun a b => by
    simp only [J]; rw [rip_I_left, rip_comm]
  have hS : ∀ a b, Sf a b = Sf b a := fun a b => shapeForm_comm (ch := ch) (N := N) y _ _
  set G : Fin (Module.finrank ℝ (horSpace M)) → Fin (Module.finrank ℝ (horSpace M)) → ℝ :=
    fun a b => rip (Eb a : V) (Eb b) -
      rip (Eb a : V) (I • ν) * rip (Eb b : V) (I • ν)
  have hG : ∀ a b, ∑ c, J a c * J b c = G a b := by
    intro a b
    have h := sum_hframe_rip_mul hreg (I • (Eb a : V)) (I • (Eb b : V))
    have e : ∀ c, J a c * J b c = rip (Eb c : V) (I • (Eb a : V)) * rip (Eb c : V) (I • (Eb b : V)) :=
      fun c => by simp only [J]; rw [rip_comm, rip_comm (I • (Eb b : V))]
    rw [Finset.sum_congr rfl fun c _ => e c, h, rip_I_I]
    simp only [G]
    rw [rip_I_left, rip_I_left (Eb b : V)]
    change _ - -rip (Eb a : V) (I • ν) * -rip (Eb b : V) (I • ν) = _
    ring
  have h3s := sum_sym_antisym3 Sf J G α hS hJ hG
  have hdiag : ∑ a, ∑ c, Sf a c * rip (Eb a : V) (Eb c) = H0C ch N y := by
    rw [← frameSum_shapeForm_self (ch := ch) (N := N) y]
    unfold frameSum
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [Sf]
      have : rip (Eb a : V) (Eb a) = 1 := by
        rw [rip_self, show ‖(Eb a : V)‖ = ‖Eb a‖ from rfl, Eb.orthonormal.1 a, one_pow]
      rw [this, mul_one]
    · intro c _ hca
      have : rip (Eb a : V) (Eb c) = 0 := by
        rw [rip_eq_real_inner, ← Submodule.coe_inner]
        exact Eb.orthonormal.2 (Ne.symm hca)
      rw [this, mul_zero]
    · simp
  have hZZ := sum_shapeForm_Z b hE hN hy hreg
  have hSG : ∑ a, ∑ c, Sf a c * G a c =
      H0C ch N y - shapeForm ch N y (I • ν) (I • ν) := by
    rw [← hdiag, ← hZZ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [G, Sf]; ring
  rw [hcomp, htr, h3s, hSG]
  ring

end Traces

end PansuC2
