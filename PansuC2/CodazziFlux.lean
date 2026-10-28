/-
The Codazzi flux of CKL-RIG Lemma 4.2 (the `C³` route).

In a chart, with `ν̃ = hor(φ, ν_H)`, `Z̃ = hor(φ, Jν_H)`, `c = chartDet`:

* `codFlux b ch N = Σ_k Σ_{l≠k} det[ν̃, ∂φ, Z̃ (slot k), ∂_l ν̃ (slot l)] b_k + Σ_k det[ν̃, ∂φ, e_t (slot k)] b_k`
  (the chart field of the `(2n−1)`-form `φ^*(ι_{Z̃} ι_{ν̃} vol)` with one `dφ` replaced by `dν̃`, plus the
  field of `φ^*(ι_{e_t} ι_{ν̃} vol)`);
* `codFlux_eq`: `codFlux = c|N_H| lift(H₀Z − Dν[lift Z]) = c|N_H| lift((H₀ − 𝔖)Z)` (by `shapeForm_Z`,
  `Dν[lift Z]` is `𝔖Z`);
* `divB_codFlux`: `div codFlux = (2n − 2) c N_T H₀`, if `ν̃∘φ` is `C²` near the point. This is
  `div^H_Σ((𝔖 − H₀)Z) = −(2n − 2)αH₀`, i.e. the Codazzi contraction for C³ hypersurfaces without the derivative of `H₀`: the second
  derivatives of `ν̃` and of `φ` cancel (`divB_colVec2`), and the remaining first-order terms are
  `tr T₁`, `tr(T₁T)` (`CodazziShape.lean`).

The flux and its divergence were checked numerically first (random cubic charts in `ℍ²`, `ℍ³`, mpmath:
`Dφ(codFlux) = c|N_H| hor((H₀ − 𝔖)Z)`, `div codFlux = (2n − 2) c N_T H₀`).
-/
module

public import PansuC2.CodazziShape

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

/-! ### Regularity of `colVec2` -/

section Regularity

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

lemma contDiffOn_colVec2 {U : Set E} (hU : IsOpen U) {a w g φ : E → V × ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (hg : ContDiffOn ℝ 2 g U) (ha : ContDiffOn ℝ 1 a U)
    (hw : ContDiffOn ℝ 1 w U) : ContDiffOn ℝ 1 (colVec2 b a w g φ) U := by
  unfold colVec2
  refine ContDiffOn.sum fun k _ => ContDiffOn.smul ?_ contDiffOn_const
  refine ContDiffOn.sum fun l _ => ?_
  by_cases hlk : l = k
  · simp only [hlk, ite_true]; exact contDiffOn_const
  · simp only [ite_eq_right hlk]
    simp only [detCol_eq_detΩ, ← detΩc_apply]
    refine (ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (n := 1) (detΩc (V := V))).comp_contDiffOn
      (contDiffOn_pi.mpr fun c => ?_)
    cases c using Fin.cases with
    | zero => simpa using ha
    | succ m =>
      simp only [Matrix.cons_val_succ]
      by_cases hml : m = l
      · subst hml; simpa using contDiffOn_colsD_apply (b := b) hU hg m
      · simp only [Function.update_of_ne hml]
        by_cases hmk : m = k
        · subst hmk; simpa using hw
        · simp only [Function.update_of_ne hmk]
          exact contDiffOn_colsD_apply (b := b) hU hφ m

end Regularity

/-! ### The flux -/

section Flux

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

variable (ch N) in
/-- **The Codazzi flux** `Σ_k Σ_{l≠k} det[ν̃, ∂φ, Z̃ (slot k), ∂_lν̃ (slot l)] b_k + colVec(ν̃, e_t)`. -/
def codFlux (y : E) : E :=
  colVec2 b (nuHor ch N) (zHor ch N) (nuHor ch N) ch.φ y + colVec b (nuHor ch N) (fun _ => eT) ch.φ y

lemma detCol_nuHor (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    detCol (fun j => fderiv ℝ ch.φ y (b j)) (nuHor ch N y) =
      chartDet ch N b y * ‖(N (ch.φ y)).1‖ := by
  rw [detCol_chart hN b hy, g1Lin_apply, nuHor_apply, g1pair_hor_nu hreg, rip_nuC_self hreg]
  ring

lemma detCol_eT (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    detCol (fun j => fderiv ℝ ch.φ y (b j)) eT = chartDet ch N b y * (N (ch.φ y)).2 := by
  rw [detCol_chart hN b hy, g1Lin_apply, g1pair_eT]
  ring

/-- `e_t = Dφ e₀ + α ν̃`. -/
lemma eT_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    (eT : V × ℝ) = fderiv ℝ ch.φ y (e0C ch N y) + alphaN ch N y • nuHor ch N y := by
  rw [fderiv_e0C hE hN hy hreg, nuHor_apply]
  ext
  · simp [eT, u0C, hor]
  · simp only [eT, u0C, hor, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

/-- The decomposition of `D(ν̃∘φ)` as linear maps (data of the column lemmas). -/
lemma nuHor_decomp (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) (v : E) :
    (fderiv ℝ (nuHor ch N) y : E →ₗ[ℝ] V × ℝ) v =
      (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ) (shapeEnd ch N hE hN hy v) +
        (alphaN ch N y • zetaL ch N y) v • nuHor ch N y := by
  simp only [ContinuousLinearMap.coe_coe, LinearMap.smul_apply, smul_eq_mul]
  exact fderiv_nuHor_eq hE hN hy hreg v

/-- The decomposition of `D(Z̃∘φ)` as linear maps. -/
lemma zHor_decomp (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) (v : E) :
    (fderiv ℝ (zHor ch N) y : E →ₗ[ℝ] V × ℝ) v =
      (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ) (zEnd hE hN hy v) + kappaZ ch N y v • nuHor ch N y := by
  simp only [ContinuousLinearMap.coe_coe]
  exact fderiv_zHor_eq hE hN hy hreg v

lemma zHor_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    zHor ch N y = (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ) (lift ch y (I • nuC ch N y)) := by
  rw [ContinuousLinearMap.coe_coe, fderiv_lift hE hN hy (mem_horSpace.mpr (I_nuC_mem hreg))]
  rfl

lemma zetaL_lift_Z (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    zetaL ch N y (lift ch y (I • nuC ch N y)) = 1 := by
  rw [zetaL_lift hE hN hy (mem_horSpace.mpr (I_nuC_mem hreg)), rip_I_I, rip_nuC_self hreg]

/-- `T(lift Z) = lift(Dν[lift Z]) + e₀`. -/
lemma shapeEnd_lift_Z (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    shapeEnd ch N hE hN hy (lift ch y (I • nuC ch N y)) =
      lift ch y (fderiv ℝ (nuC ch N) y (lift ch y (I • nuC ch N y))) + e0C ch N y := by
  rw [shapeEnd_apply, zetaL_lift_Z hE hN hy hreg, one_smul,
    projH_of_mem (mem_horSpace.mp (fderiv_nuC_mem hN hy hreg _))]

/-- **The Codazzi flux is `c|N_H| lift(H₀Z − Dν[lift Z])`.** -/
theorem codFlux_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    codFlux b ch N y = (chartDet ch N b y * ‖(N (ch.φ y)).1‖) •
      lift ch y (H0C ch N y • (I • nuC ch N y) -
        fderiv ℝ (nuC ch N) y (lift ch y (I • nuC ch N y))) := by
  set D : E →ₗ[ℝ] V × ℝ := (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ)
  set T := shapeEnd ch N hE hN hy
  set z := lift ch y (I • nuC ch N y)
  set cr := chartDet ch N b y * ‖(N (ch.φ y)).1‖
  have hZm : I • nuC ch N y ∈ horSpace (N (ch.φ y)) := mem_horSpace.mpr (I_nuC_mem hreg)
  have hDm : fderiv ℝ (nuC ch N) y z ∈ horSpace (N (ch.φ y)) := fderiv_nuC_mem hN hy hreg _
  -- the two-slot part
  have h2 : colVec2 b (nuHor ch N) (zHor ch N) (nuHor ch N) ch.φ y =
      cr • (H0C ch N y • z - T z) := by
    have hk : ∀ k, (∑ l, if l = k then (0 : ℝ) else
        detCol (Function.update (Function.update (colsD b ch.φ y) k (zHor ch N y)) l
          (colsD b (nuHor ch N) y l)) (nuHor ch N y)) =
        (b.repr z k * H0C ch N y - b.repr (T z) k) * cr := by
      intro k
      have h := sum_detCol_update2_n b D T (alphaN ch N y • zetaL ch N y) (nuHor ch N y)
        (fderiv ℝ (nuHor ch N) y : E →ₗ[ℝ] V × ℝ) (nuHor_decomp hE hN hy hreg) z k
      have hdet : detCol (fun j => D (b j)) (nuHor ch N y) = cr := detCol_nuHor b hN hy hreg
      have htr : LinearMap.trace ℝ E T = H0C ch N y := trace_shapeEnd hE hN hy hreg
      rw [hdet, htr] at h
      rw [← h, zHor_eq hE hN hy hreg]
      rfl
    rw [colVec2]
    simp only [hk]
    conv_rhs => rw [← b.sum_repr (H0C ch N y • z - T z)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    ring_nf
  -- the `e_t` part
  have h1 : colVec b (nuHor ch N) (fun _ => eT) ch.φ y = cr • e0C ch N y := by
    apply ch.immersion y hy
    rw [fderiv_colVec, map_smul]
    have hc : colsD b ch.φ y = fun j => fderiv ℝ ch.φ y (b j) := rfl
    rw [hc, detCol_nuHor b hN hy hreg, detCol_eT b hN hy, eT_eq hE hN hy hreg]
    have hα : (N (ch.φ y)).2 = alphaN ch N y * ‖(N (ch.φ y)).1‖ := by
      rw [alphaN, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hreg)]
    rw [hα]
    simp only [cr, smul_add, smul_smul]
    module
  rw [codFlux, h2, h1, shapeEnd_lift_Z hE hN hy hreg, ← smul_add]
  congr 1
  rw [← liftLin_apply hE hN hy ⟨_, Submodule.sub_mem _ (Submodule.smul_mem _ _ hZm) hDm⟩]
  have e : (⟨H0C ch N y • (I • nuC ch N y) - fderiv ℝ (nuC ch N) y z,
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hZm) hDm⟩ : horSpace (N (ch.φ y))) =
      H0C ch N y • ⟨_, hZm⟩ - ⟨_, hDm⟩ := rfl
  rw [e, map_sub, map_smul, liftLin_apply, liftLin_apply]
  abel

omit [FiniteDimensional ℝ E] in
lemma divB_add' {A B : E → E} {y : E} (hA : DifferentiableAt ℝ A y) (hB : DifferentiableAt ℝ B y) :
    divB b (fun x => A x + B x) y = divB b A y + divB b B y := by
  simp only [divB, fderiv_fun_add hA hB, add_apply, map_add,
    Finset.sum_add_distrib]

/-- `Z̃` is `C¹` where `ν̃` is. -/
lemma contDiffOn_zHor {U' : Set E} (hU'U : U' ⊆ ch.U) (h1 : ContDiffOn ℝ 1 (nuHor ch N) U') :
    ContDiffOn ℝ 1 (zHor ch N) U' := by
  have hφ : ContDiffOn ℝ 1 ch.φ U' := (ch.contDiff.of_le (by norm_num)).mono hU'U
  have hν : ContDiffOn ℝ 1 (fun z => (nuHor ch N z).1) U' := h1.fst
  have e : zHor ch N = fun z => (I • (nuHor ch N z).1,
      -inner ℝ (I • (ch.φ z).1) (I • (nuHor ch N z).1)) := by
    funext z; simp [zHor, nuHor, hor, rip_eq_real_inner]
  rw [e]
  exact (hν.const_smul I).prodMk ((hφ.fst.const_smul I).inner ℝ (hν.const_smul I)).neg

/-- The Codazzi flux is `C¹` where `ν̃∘φ` is `C²`. -/
lemma contDiffOn_codFlux {U' : Set E} (hU' : IsOpen U') (hU'U : U' ⊆ ch.U)
    (h2 : ContDiffOn ℝ 2 (nuHor ch N) U') : ContDiffOn ℝ 1 (codFlux b ch N) U' := by
  have hφ : ContDiffOn ℝ 2 ch.φ U' := ch.contDiff.mono hU'U
  have h1 : ContDiffOn ℝ 1 (nuHor ch N) U' := h2.of_le (by norm_num)
  have hz := contDiffOn_zHor hU'U h1
  exact (contDiffOn_colVec2 b hU' hφ h2 h1 hz).add
    (contDiffOn_colVec (b := b) hU' hφ h1 contDiffOn_const)

/-- **`div codFlux = (2n − 2) c N_T H₀`** (pointwise the Codazzi contraction for C³ hypersurfaces in chart form:
`div^H_Σ((H₀ − 𝔖)Z) = (2n − 2)αH₀`). -/
theorem divB_codFlux (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {U' : Set E} (hU' : IsOpen U') (hU'U : U' ⊆ ch.U) (h2 : ContDiffOn ℝ 2 (nuHor ch N) U')
    {y : E} (hyU' : y ∈ U') (hreg : (N (ch.φ y)).1 ≠ 0) :
    divB b (codFlux b ch N) y = (2 * (Module.finrank ℂ V : ℝ) - 2) *
      (chartDet ch N b y * (N (ch.φ y)).2 * H0C ch N y) := by
  have hy : y ∈ ch.U := hU'U hyU'
  have hU'y : U' ∈ 𝓝 y := hU'.mem_nhds hyU'
  have hφ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have h1 : ContDiffOn ℝ 1 (nuHor ch N) U' := h2.of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 (nuHor ch N) y := h2.contDiffAt hU'y
  have hνd : DifferentiableAt ℝ (nuHor ch N) y := (h1.contDiffAt hU'y).differentiableAt one_ne_zero
  have hzd : DifferentiableAt ℝ (zHor ch N) y :=
    ((contDiffOn_zHor hU'U h1).contDiffAt hU'y).differentiableAt one_ne_zero
  have hφ2 : ContDiffOn ℝ 2 ch.φ U' := ch.contDiff.mono hU'U
  have hd2 : DifferentiableAt ℝ (colVec2 b (nuHor ch N) (zHor ch N) (nuHor ch N) ch.φ) y :=
    ((contDiffOn_colVec2 b hU' hφ2 h2 h1 (contDiffOn_zHor hU'U h1)).contDiffAt
      hU'y).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ (colVec b (nuHor ch N) (fun _ => eT) ch.φ) y :=
    ((contDiffOn_colVec (b := b) hU' hφ2 h1 contDiffOn_const).contDiffAt hU'y).differentiableAt
      one_ne_zero
  set D : E →ₗ[ℝ] V × ℝ := (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ)
  set T := shapeEnd ch N hE hN hy
  set T₁ := zEnd hE hN hy
  set μ : E →ₗ[ℝ] ℝ := alphaN ch N y • zetaL ch N y
  set M : E →ₗ[ℝ] V × ℝ := (fderiv ℝ (nuHor ch N) y : E →ₗ[ℝ] V × ℝ)
  set M₁ : E →ₗ[ℝ] V × ℝ := (fderiv ℝ (zHor ch N) y : E →ₗ[ℝ] V × ℝ)
  set z := lift ch y (I • nuC ch N y)
  set cr := chartDet ch N b y * ‖(N (ch.φ y)).1‖
  set SZZ := shapeForm ch N y (I • nuC ch N y) (I • nuC ch N y)
  have hM : ∀ v, M v = D (T v) + μ v • nuHor ch N y := nuHor_decomp hE hN hy hreg
  have hM₁ : ∀ v, M₁ v = D (T₁ v) + kappaZ ch N y v • nuHor ch N y := zHor_decomp hE hN hy hreg
  have hdet : detCol (fun j => D (b j)) (nuHor ch N y) = cr := detCol_nuHor b hN hy hreg
  have hdetT : detCol (fun j => D (b j)) eT = chartDet ch N b y * (N (ch.φ y)).2 :=
    detCol_eT b hN hy
  have htr : LinearMap.trace ℝ E T = H0C ch N y := trace_shapeEnd hE hN hy hreg
  have htr₁ : LinearMap.trace ℝ E T₁ = (2 * (Module.finrank ℂ V : ℝ) - 1) * alphaN ch N y :=
    trace_zEnd hE hN hy hreg
  have htr₁₂ : LinearMap.trace ℝ E (T₁ ∘ₗ T) = 2 * alphaN ch N y * (H0C ch N y - SZZ) :=
    trace_zEnd_comp b hE hN hy hreg
  have hμz : μ z = alphaN ch N y := by
    simp only [μ, LinearMap.smul_apply, smul_eq_mul, z, zetaL_lift_Z hE hN hy hreg, mul_one]
  have hμTz : μ (T z) = alphaN ch N y * SZZ := by
    have hDm := fderiv_nuC_mem hN hy hreg z
    have hTz : T z = lift ch y (fderiv ℝ (nuC ch N) y z) + e0C ch N y :=
      shapeEnd_lift_Z hE hN hy hreg
    rw [hTz, map_add]
    simp only [μ, LinearMap.smul_apply, smul_eq_mul, zetaL_e0C hE hN hy hreg, mul_zero, add_zero,
      zetaL_lift hE hN hy hDm, SZZ]
    rw [shapeForm_Z hE hN hy hreg (mem_horSpace.mpr (I_nuC_mem hreg)), rip_comm]
  have hμe : μ (e0C ch N y) = 0 := by
    simp only [μ, LinearMap.smul_apply, smul_eq_mul, zetaL_e0C hE hN hy hreg, mul_zero]
  -- the three column sums
  have hS1 : ∑ k, ∑ l, (if l = k then (0 : ℝ) else
      detCol (Function.update (Function.update (colsD b ch.φ y) k (zHor ch N y)) l
        (colsD b (nuHor ch N) y l)) (fderiv ℝ (nuHor ch N) y (b k))) =
      2 * (alphaN ch N y * H0C ch N y - alphaN ch N y * SZZ) * cr := by
    have h := sum_detCol_update2_first b D T μ (nuHor ch N y) M hM z
    rw [hμz, hμTz, htr, hdet, ← zHor_eq hE hN hy hreg] at h
    exact h
  have hS2 : ∑ k, ∑ l, (if l = k then (0 : ℝ) else
      detCol (Function.update (Function.update (colsD b ch.φ y) k (fderiv ℝ (zHor ch N) y (b k))) l
        (colsD b (nuHor ch N) y l)) (nuHor ch N y)) =
      ((2 * (Module.finrank ℂ V : ℝ) - 1) * alphaN ch N y * H0C ch N y -
        2 * alphaN ch N y * (H0C ch N y - SZZ)) * cr := by
    have h := sum_detCol_update2_decomp b D T₁ T (kappaZ ch N y) μ (nuHor ch N y) M₁ M hM₁ hM
    rw [htr₁, htr, htr₁₂, hdet] at h
    exact h
  have hS3 : ∑ k, detCol (Function.update (colsD b ch.φ y) k eT) (fderiv ℝ (nuHor ch N) y (b k)) =
      -(H0C ch N y * (chartDet ch N b y * (N (ch.φ y)).2)) := by
    have h := sum_detCol_update_decomp b D T μ (nuHor ch N y) M hM (e0C ch N y) (alphaN ch N y)
    have heT : (eT : V × ℝ) = D (e0C ch N y) + alphaN ch N y • nuHor ch N y := eT_eq hE hN hy hreg
    rw [← heT, hμe, zero_mul, sub_zero, htr, hdetT] at h
    rw [← h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [detCol_update_first]
    rfl
  have hS4 : ∑ k, detCol (Function.update (colsD b ch.φ y) k
      (fderiv ℝ (fun _ => (eT : V × ℝ)) y (b k))) (nuHor ch N y) = 0 := by
    simp [detCol_update_zero]
  rw [show codFlux b ch N = fun x => colVec2 b (nuHor ch N) (zHor ch N) (nuHor ch N) ch.φ x +
      colVec b (nuHor ch N) (fun _ => eT) ch.φ x from rfl, divB_add' b hd2 hd1,
    divB_colVec2 hφ hg hνd hzd, divB_colVec hφ hνd (differentiableAt_const _), hS1, hS2, hS3, hS4]
  have hα : (N (ch.φ y)).2 = alphaN ch N y * ‖(N (ch.φ y)).1‖ := by
    rw [alphaN, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hreg)]
  simp only [cr]
  rw [hα]
  ring

variable (ch N) in
/-- The chart field of `Z = Jν_H`: `Σ_k det[ν̃, ∂φ, Z̃ (slot k)] b_k = c|N_H| lift Z`. -/
def zFlux (y : E) : E := colVec b (nuHor ch N) (zHor ch N) ch.φ y

theorem zFlux_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    zFlux b ch N y = (chartDet ch N b y * ‖(N (ch.φ y)).1‖) • lift ch y (I • nuC ch N y) := by
  apply ch.immersion y hy
  have hc : colsD b ch.φ y = fun j => fderiv ℝ ch.φ y (b j) := rfl
  have hZ0 : detCol (fun j => fderiv ℝ ch.φ y (b j)) (zHor ch N y) = 0 := by
    rw [detCol_chart hN b hy, g1Lin_apply, zHor, g1pair_hor_nu hreg, rip_comm (nuC ch N y),
      rip_I_self, mul_zero, zero_mul]
  rw [zFlux, fderiv_colVec, hc, detCol_nuHor b hN hy hreg, hZ0, zero_smul, sub_zero, map_smul,
    fderiv_lift hE hN hy (mem_horSpace.mpr (I_nuC_mem hreg))]
  rfl

/-- `div(c|N_H| lift Z) = 2n c N_T` (the divergence of Z = Jν_H, `div^H_Σ Z = 2nα`). -/
theorem divB_zFlux (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {U' : Set E} (hU' : IsOpen U') (hU'U : U' ⊆ ch.U) (h1 : ContDiffOn ℝ 1 (nuHor ch N) U')
    {y : E} (hyU' : y ∈ U') (hreg : (N (ch.φ y)).1 ≠ 0) :
    divB b (zFlux b ch N) y = 2 * (Module.finrank ℂ V : ℝ) * (chartDet ch N b y * (N (ch.φ y)).2) := by
  have hy : y ∈ ch.U := hU'U hyU'
  have hU'y : U' ∈ 𝓝 y := hU'.mem_nhds hyU'
  have hφ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hνd : DifferentiableAt ℝ (nuHor ch N) y := (h1.contDiffAt hU'y).differentiableAt one_ne_zero
  have hzd : DifferentiableAt ℝ (zHor ch N) y :=
    ((contDiffOn_zHor hU'U h1).contDiffAt hU'y).differentiableAt one_ne_zero
  set D : E →ₗ[ℝ] V × ℝ := (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ)
  set T := shapeEnd ch N hE hN hy
  set T₁ := zEnd hE hN hy
  set μ : E →ₗ[ℝ] ℝ := alphaN ch N y • zetaL ch N y
  set M : E →ₗ[ℝ] V × ℝ := (fderiv ℝ (nuHor ch N) y : E →ₗ[ℝ] V × ℝ)
  set M₁ : E →ₗ[ℝ] V × ℝ := (fderiv ℝ (zHor ch N) y : E →ₗ[ℝ] V × ℝ)
  set z := lift ch y (I • nuC ch N y)
  set cr := chartDet ch N b y * ‖(N (ch.φ y)).1‖
  have hM : ∀ v, M v = D (T v) + μ v • nuHor ch N y := nuHor_decomp hE hN hy hreg
  have hM₁ : ∀ v, M₁ v = D (T₁ v) + kappaZ ch N y v • nuHor ch N y := zHor_decomp hE hN hy hreg
  have hdet : detCol (fun j => D (b j)) (nuHor ch N y) = cr := detCol_nuHor b hN hy hreg
  have hdetZ : detCol (fun j => D (b j)) (D z) = 0 := by
    have : D z = zHor ch N y := (zHor_eq hE hN hy hreg).symm
    rw [this]
    show detCol (fun j => fderiv ℝ ch.φ y (b j)) (zHor ch N y) = 0
    rw [detCol_chart hN b hy, g1Lin_apply, zHor, g1pair_hor_nu hreg, rip_comm (nuC ch N y),
      rip_I_self, mul_zero, zero_mul]
  have htr₁ : LinearMap.trace ℝ E T₁ = (2 * (Module.finrank ℂ V : ℝ) - 1) * alphaN ch N y :=
    trace_zEnd hE hN hy hreg
  have hμz : μ z = alphaN ch N y := by
    simp only [μ, LinearMap.smul_apply, smul_eq_mul, z, zetaL_lift_Z hE hN hy hreg, mul_one]
  have hA : ∑ k, detCol (Function.update (colsD b ch.φ y) k (zHor ch N y))
      (fderiv ℝ (nuHor ch N) y (b k)) = alphaN ch N y * cr := by
    have h := sum_detCol_update_decomp b D T μ (nuHor ch N y) M hM z 0
    rw [zero_smul, add_zero, hdetZ, mul_zero, zero_sub, hμz, hdet] at h
    rw [show alphaN ch N y * cr = -(-(alphaN ch N y * cr)) by ring, ← h,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [detCol_update_first, zHor_eq hE hN hy hreg]
    rfl
  have hB : ∑ k, detCol (Function.update (colsD b ch.φ y) k (fderiv ℝ (zHor ch N) y (b k)))
      (nuHor ch N y) = (2 * (Module.finrank ℂ V : ℝ) - 1) * alphaN ch N y * cr := by
    have h := sum_detCol_update_decomp b D T₁ (kappaZ ch N y) (nuHor ch N y) M₁ hM₁ 0 1
    rw [map_zero, zero_add, one_smul, map_zero, zero_mul, sub_zero, htr₁, hdet] at h
    exact h
  rw [show zFlux b ch N = colVec b (nuHor ch N) (zHor ch N) ch.φ from rfl,
    divB_colVec hφ hνd hzd, hA, hB]
  have hα : (N (ch.φ y)).2 = alphaN ch N y * ‖(N (ch.φ y)).1‖ := by
    rw [alphaN, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hreg)]
  simp only [cr]
  rw [hα]
  ring

lemma contDiffOn_zFlux {U' : Set E} (hU' : IsOpen U') (hU'U : U' ⊆ ch.U)
    (h1 : ContDiffOn ℝ 1 (nuHor ch N) U') : ContDiffOn ℝ 1 (zFlux b ch N) U' :=
  contDiffOn_colVec (b := b) hU' (ch.contDiff.mono hU'U) h1 (contDiffOn_zHor hU'U h1)

variable (ch N) in
/-- **The flux of CKL-RIG Lemma 4.2**: `(2n − 2) zFlux − codFlux = c|N_H| lift Y`,
`Y = (E_𝔖 − (H₀ − 2n))Z = (𝔖 − H₀)Z + (2n − 2)Z`. -/
def codYFlux (y : E) : E :=
  (2 * (Module.finrank ℂ V : ℝ) - 2) • zFlux b ch N y - codFlux b ch N y

theorem codYFlux_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    codYFlux b ch N y = (chartDet ch N b y * ‖(N (ch.φ y)).1‖) •
      lift ch y (fderiv ℝ (nuC ch N) y (lift ch y (I • nuC ch N y)) -
        H0C ch N y • (I • nuC ch N y) + (2 * (Module.finrank ℂ V : ℝ) - 2) • (I • nuC ch N y)) := by
  have hZm : I • nuC ch N y ∈ horSpace (N (ch.φ y)) := mem_horSpace.mpr (I_nuC_mem hreg)
  have hDm := fderiv_nuC_mem hN hy hreg (lift ch y (I • nuC ch N y))
  rw [codYFlux, zFlux_eq b hE hN hy hreg, codFlux_eq b hE hN hy hreg, smul_comm, ← smul_sub]
  congr 1
  have hlin : ∀ (X Y : V) (hX : X ∈ horSpace (N (ch.φ y))) (hY : Y ∈ horSpace (N (ch.φ y)))
      (r s : ℝ), lift ch y (r • X + s • Y) = r • lift ch y X + s • lift ch y Y := by
    intro X Y hX hY r s
    rw [← liftLin_apply hE hN hy ⟨X, hX⟩, ← liftLin_apply hE hN hy ⟨Y, hY⟩,
      ← liftLin_apply hE hN hy ⟨r • X + s • Y, Submodule.add_mem _ (Submodule.smul_mem _ _ hX)
        (Submodule.smul_mem _ _ hY)⟩]
    have e : (⟨r • X + s • Y, Submodule.add_mem _ (Submodule.smul_mem _ _ hX)
        (Submodule.smul_mem _ _ hY)⟩ : horSpace (N (ch.φ y))) = r • ⟨X, hX⟩ + s • ⟨Y, hY⟩ := rfl
    rw [e, map_add, map_smul, map_smul]
  have e1 := hlin _ _ hZm hDm (H0C ch N y) (-1)
  have e2 := hlin _ _ hZm hDm ((2 * (Module.finrank ℂ V : ℝ) - 2) - H0C ch N y) 1
  rw [show fderiv ℝ (nuC ch N) y (lift ch y (I • nuC ch N y)) - H0C ch N y • (I • nuC ch N y) +
      (2 * (Module.finrank ℂ V : ℝ) - 2) • (I • nuC ch N y) =
      ((2 * (Module.finrank ℂ V : ℝ) - 2) - H0C ch N y) • (I • nuC ch N y) +
        (1 : ℝ) • fderiv ℝ (nuC ch N) y (lift ch y (I • nuC ch N y)) by module, e2,
    show H0C ch N y • (I • nuC ch N y) - fderiv ℝ (nuC ch N) y (lift ch y (I • nuC ch N y)) =
      H0C ch N y • (I • nuC ch N y) + (-1 : ℝ) • fderiv ℝ (nuC ch N) y (lift ch y (I • nuC ch N y))
      by module, e1]
  module

lemma contDiffOn_codYFlux {U' : Set E} (hU' : IsOpen U') (hU'U : U' ⊆ ch.U)
    (h2 : ContDiffOn ℝ 2 (nuHor ch N) U') : ContDiffOn ℝ 1 (codYFlux b ch N) U' :=
  ((contDiffOn_zFlux b hU' hU'U (h2.of_le (by norm_num))).const_smul _).sub
    (contDiffOn_codFlux b hU' hU'U h2)

/-- **`div codYFlux = −(2n − 2) c N_T (H₀ − 2n)`**, i.e. `div^H_Σ Y = −(2n − 2)α(H₀ − 2n)`
(the Codazzi contraction for C³ hypersurfaces, consequence, in chart form). -/
theorem divB_codYFlux (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {U' : Set E} (hU' : IsOpen U') (hU'U : U' ⊆ ch.U) (h2 : ContDiffOn ℝ 2 (nuHor ch N) U')
    {y : E} (hyU' : y ∈ U') (hreg : (N (ch.φ y)).1 ≠ 0) :
    divB b (codYFlux b ch N) y = -(2 * (Module.finrank ℂ V : ℝ) - 2) *
      (chartDet ch N b y * (N (ch.φ y)).2 * (H0C ch N y - 2 * (Module.finrank ℂ V : ℝ))) := by
  have hU'y : U' ∈ 𝓝 y := hU'.mem_nhds hyU'
  have hz : DifferentiableAt ℝ (zFlux b ch N) y :=
    ((contDiffOn_zFlux b hU' hU'U (h2.of_le (by norm_num))).contDiffAt hU'y).differentiableAt
      one_ne_zero
  have hc : DifferentiableAt ℝ (codFlux b ch N) y :=
    ((contDiffOn_codFlux b hU' hU'U h2).contDiffAt hU'y).differentiableAt one_ne_zero
  have e : divB b (codYFlux b ch N) y =
      (2 * (Module.finrank ℂ V : ℝ) - 2) * divB b (zFlux b ch N) y - divB b (codFlux b ch N) y := by
    rw [show codYFlux b ch N = fun y => (2 * (Module.finrank ℂ V : ℝ) - 2) • zFlux b ch N y -
      codFlux b ch N y from rfl]
    have hz' : DifferentiableAt ℝ (fun y => (2 * (Module.finrank ℂ V : ℝ) - 2) • zFlux b ch N y) y :=
      hz.const_smul _
    simp only [divB]
    rw [fderiv_fun_sub hz' hc, fderiv_fun_const_smul hz, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sub_apply, smul_apply, map_sub, map_smul,
      smul_eq_mul]
  rw [e, divB_zFlux b hE hN hU' hU'U (h2.of_le (by norm_num)) hyU' hreg,
    divB_codFlux b hE hN hU' hU'U h2 hyU' hreg]
  ring

end Flux

end PansuC2
