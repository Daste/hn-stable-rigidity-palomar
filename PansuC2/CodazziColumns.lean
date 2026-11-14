/-
Column algebra and a divergence formula for CKL-RIG Lemma 4.2 (the `C³` route).

* `detCol_eq_zero_of_range`: `2n + 1` columns in the `2n`-dimensional range of `Dφ` have zero determinant.
* `sum_detCol_update2_n`, `sum_detCol_update2_first`: two updated columns, one of them `M b_l` with
  `M v = D(T v) + μ(v) n`, the other `D z`:
  `Σ_{l ≠ k} det[n, ∂φ with ∂_kφ ← Dz, ∂_lφ ← M b_l] = (z_k tr T − (Tz)_k) det[n, ∂φ]` and
  `Σ_k Σ_{l ≠ k} det[M b_k, ∂φ with ∂_kφ ← Dz, ∂_lφ ← M b_l] = 2(μ(z) tr T − μ(Tz)) det[n, ∂φ]`.
* `colVec2 b a w g φ = Σ_k Σ_{l ≠ k} det[a, ∂φ with ∂_kφ ← w, ∂_lφ ← ∂_l g] b_k`, the chart field of the
  `(2n−1)`-form `φ^*(ι_w ι_a vol)` with one `dφ` replaced by `dg`, and its divergence (`divB_colVec2`):
  only first derivatives of `a`, `w` appear; the terms with `D²g` and `D²φ` cancel by symmetry
  (this needs `g ∈ C²`; for `g = ν̃∘φ ∈ C¹` the integrated form is `integral_mul_div_colVec2_C1`).
-/
module

public import PansuC2.ChartDivergence
public import PansuC2.PairingAlgebra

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

/-! ### Column algebra -/

section Repr

omit [FiniteDimensional ℂ V]
variable [FiniteDimensional ℝ E]

lemma repr_apply_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ E) (T : E →ₗ[ℝ] E) (z : E) (k : κ) :
    b.repr (T z) k = ∑ l, b.repr z l * b.repr (T (b l)) k := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

lemma trace_eq_sum_repr {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ E) (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E T = ∑ l, b.repr (T (b l)) l := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b T, Matrix.trace]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]

lemma apply_eq_sum_repr {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ E) (μ : E →ₗ[ℝ] ℝ) (z : E) : μ z = ∑ l, b.repr z l * μ (b l) := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [map_sum, map_smul, smul_eq_mul]

end Repr

section Columns

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

include b in
/-- `2n + 1` columns in the range of a linear map from the `2n`-dimensional `E` have zero
determinant. -/
lemma detCol_eq_zero_of_range (D : E →ₗ[ℝ] V × ℝ) (w : Fin 𝔪 → V × ℝ) (a : V × ℝ)
    (hw : ∀ j, w j ∈ LinearMap.range D) (ha : a ∈ LinearMap.range D) : detCol w a = 0 := by
  rw [detCol_eq_detΩ]
  refine detΩ.map_linearDependent (vecCons a w) fun hli => ?_
  set R := LinearMap.range D
  have hmem : ∀ i, vecCons a w i ∈ R := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using ha
    | succ j => simpa using hw j
  set f : Fin (𝔪 + 1) → R := fun i => ⟨vecCons a w i, hmem i⟩
  have hf : LinearIndependent ℝ f := LinearIndependent.of_comp R.subtype hli
  have h1 := hf.fintype_card_le_finrank
  have h2 : Module.finrank ℝ R ≤ Module.finrank ℝ E := LinearMap.finrank_range_le D
  have h3 : Module.finrank ℝ E = 𝔪 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [Fintype.card_fin] at h1
  omega

/-- Moving the first column into slot `l`: `det[a, w with w_l ← x] = −det[x, w with w_l ← a]`. -/
lemma detCol_update_first (w : Fin 𝔪 → V × ℝ) (l : Fin 𝔪) (a x : V × ℝ) :
    detCol (Function.update w l x) a = -detCol (Function.update w l a) x := by
  have h := detCol_update_swap (Function.update w l a) l x
  rw [Function.update_idem, Function.update_self] at h
  exact h

/-- The basic two-column term: `det[n, w with w_k ← D z, w_l ← D x] = (z_k x_l − z_l x_k) det[n, w]`. -/
lemma detCol_update2_D (D : E →ₗ[ℝ] V × ℝ) (n : V × ℝ) {k l : Fin 𝔪} (hkl : k ≠ l) (z x : E) :
    detCol (Function.update (Function.update (fun j => D (b j)) k (D z)) l (D x)) n =
      (b.repr z k * b.repr x l - b.repr z l * b.repr x k) * detCol (fun j => D (b j)) n := by
  rw [map_eq_sum_repr b D z, map_eq_sum_repr b D x]
  exact detCol_update2_comb _ n hkl _ _

/-- `Σ_{l ≠ k} det[n, ∂φ with ∂_kφ ← D z, ∂_lφ ← M b_l] = (z_k tr T − (Tz)_k) det[n, ∂φ]` for
`M v = D(T v) + μ(v) n`. -/
lemma sum_detCol_update2_n (D : E →ₗ[ℝ] V × ℝ) (T : E →ₗ[ℝ] E) (μ : E →ₗ[ℝ] ℝ) (n : V × ℝ)
    (M : E →ₗ[ℝ] V × ℝ) (hM : ∀ v, M v = D (T v) + μ v • n) (z : E) (k : Fin 𝔪) :
    ∑ l, (if l = k then 0 else
      detCol (Function.update (Function.update (fun j => D (b j)) k (D z)) l (M (b l))) n) =
      (b.repr z k * LinearMap.trace ℝ E T - b.repr (T z) k) * detCol (fun j => D (b j)) n := by
  set w : Fin 𝔪 → V × ℝ := fun j => D (b j)
  have hterm : ∀ l, (if l = k then 0 else
      detCol (Function.update (Function.update w k (D z)) l (M (b l))) n) =
      (b.repr z k * b.repr (T (b l)) l - b.repr z l * b.repr (T (b l)) k) * detCol w n := by
    intro l
    by_cases hlk : l = k
    · subst hlk; simp
    · rw [ite_eq_right hlk, hM, detCol_update_add, detCol_update_smul, detCol_update_self, mul_zero,
        add_zero, detCol_update2_D b D n (Ne.symm hlk)]
  rw [Finset.sum_congr rfl fun l _ => hterm l, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, trace_eq_sum_repr b T, repr_apply_eq_sum b T z k]

/-- **Two updated columns and an updated first column**:
`Σ_k Σ_{l ≠ k} det[M b_k, ∂φ with ∂_kφ ← D z, ∂_lφ ← M b_l] = 2(μ(z) tr T − μ(Tz)) det[n, ∂φ]`. -/
lemma sum_detCol_update2_first (D : E →ₗ[ℝ] V × ℝ) (T : E →ₗ[ℝ] E) (μ : E →ₗ[ℝ] ℝ) (n : V × ℝ)
    (M : E →ₗ[ℝ] V × ℝ) (hM : ∀ v, M v = D (T v) + μ v • n) (z : E) :
    ∑ k, ∑ l, (if l = k then 0 else
      detCol (Function.update (Function.update (fun j => D (b j)) k (D z)) l (M (b l))) (M (b k))) =
      2 * (μ z * LinearMap.trace ℝ E T - μ (T z)) * detCol (fun j => D (b j)) n := by
  set w : Fin 𝔪 → V × ℝ := fun j => D (b j)
  have hR : ∀ v, D v ∈ LinearMap.range D := fun v => ⟨v, rfl⟩
  -- the term with `D(T b_k)` in the first column
  have hA : ∀ k l, l ≠ k →
      detCol (Function.update (Function.update w k (D z)) l (M (b l))) (D (T (b k))) =
        -(μ (b l) * (b.repr z k * b.repr (T (b k)) l - b.repr z l * b.repr (T (b k)) k) *
          detCol w n) := by
    intro k l hlk
    have h0 : detCol (Function.update (Function.update w k (D z)) l (D (T (b l)))) (D (T (b k))) = 0 := by
      refine detCol_eq_zero_of_range b D _ _ (fun j => ?_) (hR _)
      by_cases hjl : j = l
      · subst hjl; rw [Function.update_self]; exact hR _
      · rw [Function.update_of_ne hjl]
        by_cases hjk : j = k
        · subst hjk; rw [Function.update_self]; exact hR _
        · rw [Function.update_of_ne hjk]; exact hR _
    rw [hM, detCol_update_add, h0, zero_add, detCol_update_smul, detCol_update_first,
      detCol_update2_D b D n (Ne.symm hlk)]
    ring
  have hterm : ∀ k l, (if l = k then 0 else
      detCol (Function.update (Function.update w k (D z)) l (M (b l))) (M (b k))) =
      (-(μ (b l) * (b.repr z k * b.repr (T (b k)) l - b.repr z l * b.repr (T (b k)) k)) +
        μ (b k) * (b.repr z k * b.repr (T (b l)) l - b.repr z l * b.repr (T (b l)) k)) *
          detCol w n := by
    intro k l
    by_cases hlk : l = k
    · subst hlk; simp
    · rw [ite_eq_right hlk]
      conv_lhs => rw [hM (b k), map_add, hA k l hlk, map_smul, smul_eq_mul]
      rw [hM, detCol_update_add, detCol_update_smul, detCol_update_self, mul_zero, add_zero,
        detCol_update2_D b D n (Ne.symm hlk)]
      ring
  simp only [hterm, ← Finset.sum_mul]
  congr 1
  set zc := b.repr z
  set Tm : Fin 𝔪 → Fin 𝔪 → ℝ := fun i j => b.repr (T (b j)) i
  have hTz : ∀ i, b.repr (T z) i = ∑ j, zc j * Tm i j := fun i => repr_apply_eq_sum b T z i
  have htr : LinearMap.trace ℝ E T = ∑ j, Tm j j := trace_eq_sum_repr b T
  have hμz : μ z = ∑ j, zc j * μ (b j) := apply_eq_sum_repr b μ z
  have hμTz : μ (T z) = ∑ i, (∑ j, zc j * Tm i j) * μ (b i) := by
    rw [apply_eq_sum_repr b μ (T z)]; simp only [hTz]
  have s1 : ∑ k, ∑ l, μ (b l) * (zc k * Tm l k) = μ (T z) := by
    rw [hμTz, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  have s2 : ∑ k, ∑ l, μ (b l) * (zc l * Tm k k) = μ z * LinearMap.trace ℝ E T := by
    rw [hμz, htr, Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have s3 : ∑ k, ∑ l, μ (b k) * (zc k * Tm l l) = μ z * LinearMap.trace ℝ E T := by
    rw [hμz, htr, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have s4 : ∑ k, ∑ l, μ (b k) * (zc l * Tm k l) = μ (T z) := by
    rw [hμTz]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  have hsplit : ∑ k, ∑ l, (-(μ (b l) * (zc k * Tm l k - zc l * Tm k k)) +
      μ (b k) * (zc k * Tm l l - zc l * Tm k l)) =
      -(∑ k, ∑ l, μ (b l) * (zc k * Tm l k)) + ∑ k, ∑ l, μ (b l) * (zc l * Tm k k) +
        ∑ k, ∑ l, μ (b k) * (zc k * Tm l l) - ∑ k, ∑ l, μ (b k) * (zc l * Tm k l) := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit, s1, s2, s3, s4]
  ring

end Columns

/-! ### The two-slot chart field and its divergence -/

section Divergence

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- The chart field `Σ_k Σ_{l ≠ k} det[a, ∂φ with ∂_kφ ← w, ∂_lφ ← ∂_l g] b_k`. -/
def colVec2 (a w g φ : E → V × ℝ) (y : E) : E :=
  ∑ k, (∑ l, if l = k then 0 else
    detCol (Function.update (Function.update (colsD b φ y) k (w y)) l (colsD b g y l)) (a y)) • b k

variable {b}

/-- Swapping two slots of a doubly updated column family. -/
lemma update2_comp_swap (w : Fin 𝔪 → V × ℝ) {k l : Fin 𝔪} (hkl : k ≠ l) (x y x' : V × ℝ)
    (hx : x = x') :
    Function.update (Function.update w l y) k x ∘ Equiv.swap l k =
      Function.update (Function.update w k y) l x' := by
  subst hx
  funext r
  simp only [Function.comp_apply]
  by_cases hrk : r = k
  · subst hrk
    rw [Equiv.swap_apply_right, Function.update_of_ne (Ne.symm hkl), Function.update_self,
      Function.update_of_ne hkl, Function.update_self]
  · by_cases hrl : r = l
    · subst hrl
      rw [Equiv.swap_apply_left, Function.update_self, Function.update_self]
    · rw [Equiv.swap_apply_of_ne_of_ne hrl hrk, Function.update_of_ne hrk,
        Function.update_of_ne hrl, Function.update_of_ne hrl, Function.update_of_ne hrk]

/-- Swapping two slots `k, m` of a triply updated column family (third slot `l` fixed). -/
lemma update3_comp_swap (w : Fin 𝔪 → V × ℝ) {k m l : Fin 𝔪} (hkm : k ≠ m) (hlk : l ≠ k)
    (hml : m ≠ l) (x g h h' : V × ℝ) (hh : h = h') :
    Function.update (Function.update (Function.update w m x) l g) k h ∘ Equiv.swap m k =
      Function.update (Function.update (Function.update w k x) l g) m h' := by
  subst hh
  funext r
  simp only [Function.comp_apply]
  by_cases hrk : r = k
  · subst hrk
    rw [Equiv.swap_apply_right, Function.update_of_ne (Ne.symm hkm), Function.update_of_ne hml,
      Function.update_self, Function.update_of_ne hkm, Function.update_of_ne (Ne.symm hlk),
      Function.update_self]
  · by_cases hrm : r = m
    · subst hrm
      rw [Equiv.swap_apply_left, Function.update_self, Function.update_self]
    · rw [Equiv.swap_apply_of_ne_of_ne hrm hrk, Function.update_of_ne hrk,
        Function.update_of_ne hrm]
      by_cases hrl : r = l
      · subst hrl; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hrl, Function.update_of_ne hrl, Function.update_of_ne hrm,
          Function.update_of_ne hrk]

/-- **Divergence of `colVec2`**: for `φ, g ∈ C²` and `a, w` differentiable at `y`,
`div = Σ_k Σ_{l≠k} det[∂_k a, ∂φ, w (slot k), ∂_l g (slot l)] + Σ_k Σ_{l≠k} det[a, ∂φ, ∂_k w (slot k),
∂_l g (slot l)]`. The terms with `∂_k∂_l g` and `∂_k∂_m φ` cancel by symmetry. -/
theorem divB_colVec2 {a w g φ : E → V × ℝ} {y : E} (hφ : ContDiffAt ℝ 2 φ y)
    (hg : ContDiffAt ℝ 2 g y) (ha : DifferentiableAt ℝ a y) (hw : DifferentiableAt ℝ w y) :
    divB b (colVec2 b a w g φ) y =
      ∑ k, ∑ l, (if l = k then 0 else
        detCol (Function.update (Function.update (colsD b φ y) k (w y)) l (colsD b g y l))
          (fderiv ℝ a y (b k))) +
      ∑ k, ∑ l, (if l = k then 0 else
        detCol (Function.update (Function.update (colsD b φ y) k (fderiv ℝ w y (b k))) l
          (colsD b g y l)) (a y)) := by
  have hDφ : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hDg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsφ : IsSymmSndFDerivAt ℝ φ y := hφ.isSymmSndFDerivAt (by simp)
  have hsg : IsSymmSndFDerivAt ℝ g y := hg.isSymmSndFDerivAt (by simp)
  set Hφ : Fin 𝔪 → Fin 𝔪 → V × ℝ := fun k l => fderiv ℝ (fderiv ℝ φ) y (b k) (b l)
  set Hg : Fin 𝔪 → Fin 𝔪 → V × ℝ := fun k l => fderiv ℝ (fderiv ℝ g) y (b k) (b l)
  have hHφ : ∀ k l, Hφ k l = Hφ l k := fun k l => hsφ _ _
  have hHg : ∀ k l, Hg k l = Hg l k := fun k l => hsg _ _
  have hcolφ : ∀ l, HasFDerivAt (fun y => colsD b φ y l) ((fderiv ℝ (fderiv ℝ φ) y).flip (b l)) y := by
    intro l
    have := hDφ.clm_apply (hasFDerivAt_const (b l) y)
    simpa [colsD] using this
  have hcolg : ∀ l, HasFDerivAt (fun y => colsD b g y l) ((fderiv ℝ (fderiv ℝ g) y).flip (b l)) y := by
    intro l
    have := hDg.clm_apply (hasFDerivAt_const (b l) y)
    simpa [colsD] using this
  -- columns of the `(k, l)` determinant and their derivatives
  set u : Fin 𝔪 → Fin 𝔪 → E → Fin (𝔪 + 1) → V × ℝ := fun k l y =>
    vecCons (a y) (Function.update (Function.update (colsD b φ y) k (w y)) l (colsD b g y l))
  set u' : Fin 𝔪 → Fin 𝔪 → Fin (𝔪 + 1) → E →L[ℝ] V × ℝ := fun k l c =>
    Fin.cases (motive := fun _ => E →L[ℝ] V × ℝ) (fderiv ℝ a y)
      (fun m => if m = l then (fderiv ℝ (fderiv ℝ g) y).flip (b l) else
        if m = k then fderiv ℝ w y else (fderiv ℝ (fderiv ℝ φ) y).flip (b m)) c
  have hu : ∀ k l, l ≠ k → ∀ c, HasFDerivAt (fun y => u k l y c) (u' k l c) y := by
    intro k l hlk c
    cases c using Fin.cases with
    | zero =>
      simp only [u, u', Matrix.cons_val_zero, Fin.cases_zero]; exact ha.hasFDerivAt
    | succ m =>
      simp only [u, u', Matrix.cons_val_succ, Fin.cases_succ]
      by_cases hml : m = l
      · subst hml
        simp only [↓reduceIte, Function.update_self]
        exact hcolg m
      · simp only [ite_eq_right hml, Function.update_of_ne hml]
        by_cases hmk : m = k
        · subst hmk
          simp only [ite_eq_left rfl, Function.update_self]
          exact hw.hasFDerivAt
        · simp only [ite_eq_right hmk, Function.update_of_ne hmk]
          exact hcolφ m
  set f' : Fin 𝔪 → E →L[ℝ] ℝ := fun k => ∑ l, if l = k then 0 else
    (detΩc.linearDeriv (u k l y)).comp (ContinuousLinearMap.pi (u' k l))
  have hf : ∀ k, HasFDerivAt (fun y => ∑ l, if l = k then (0 : ℝ) else detΩ (u k l y)) (f' k) y := by
    intro k
    refine HasFDerivAt.fun_sum fun l _ => ?_
    by_cases hlk : l = k
    · simp only [ite_eq_left hlk]; exact hasFDerivAt_const 0 y
    · simp only [ite_eq_right hlk]; exact hasFDerivAt_detΩ_comp (hu k l hlk)
  have hA : colVec2 b a w g φ = fun y => ∑ k, (∑ l, if l = k then (0 : ℝ) else detΩ (u k l y)) • b k := by
    funext y; simp only [colVec2, detCol_eq_detΩ, u]
  rw [divB_eq_of_hasFDerivAt hA hf]
  simp only [f', FunLike.coe_sum, Finset.sum_apply]
  -- expand the sum over the columns
  set R : Fin 𝔪 → Fin 𝔪 → Fin 𝔪 → ℝ := fun k l m =>
    detCol (Function.update (Function.update (Function.update (colsD b φ y) k (w y)) l
      (colsD b g y l)) m (Hφ k m)) (a y)
  have hterm : ∀ k l, (if l = k then (0 : E →L[ℝ] ℝ) else
      (detΩc.linearDeriv (u k l y)).comp (ContinuousLinearMap.pi (u' k l))) (b k) =
      (if l = k then 0 else
        detCol (Function.update (Function.update (colsD b φ y) k (w y)) l (colsD b g y l))
          (fderiv ℝ a y (b k))) +
      (if l = k then 0 else
        detCol (Function.update (Function.update (colsD b φ y) k (fderiv ℝ w y (b k))) l
          (colsD b g y l)) (a y)) +
      (if l = k then 0 else
        detCol (Function.update (Function.update (colsD b φ y) k (w y)) l (Hg k l)) (a y)) +
      (if l = k then 0 else ∑ m, if m = l then 0 else if m = k then 0 else R k l m) := by
    intro k l
    by_cases hlk : l = k
    · simp [hlk]
    · simp only [ite_eq_right hlk]
      rw [hasFDerivAt_detΩ_comp_apply, Fin.sum_univ_succ]
      have h0 : detΩ (Function.update (u k l y) 0 (u' k l 0 (b k))) =
          detCol (Function.update (Function.update (colsD b φ y) k (w y)) l (colsD b g y l))
            (fderiv ℝ a y (b k)) := by
        simp only [u, u', Fin.cases_zero, detCol_eq_detΩ, vecCons_update_zero]
      rw [h0, sum_split_diag _ l]
      have hl : detΩ (Function.update (u k l y) l.succ (u' k l l.succ (b k))) =
          detCol (Function.update (Function.update (colsD b φ y) k (w y)) l (Hg k l)) (a y) := by
        simp only [u, u', Fin.cases_succ, ↓reduceIte, detCol_eq_detΩ, ← vecCons_update,
          Function.update_idem, ContinuousLinearMap.flip_apply, Hg]
      rw [hl]
      have hrest : ∑ m, (if m = l then 0 else
          detΩ (Function.update (u k l y) m.succ (u' k l m.succ (b k)))) =
          detCol (Function.update (Function.update (colsD b φ y) k (fderiv ℝ w y (b k))) l
            (colsD b g y l)) (a y) +
          ∑ m, (if m = l then 0 else if m = k then 0 else R k l m) := by
        rw [sum_split_diag _ k, ite_eq_right (Ne.symm hlk)]
        congr 1
        · simp only [u, u', Fin.cases_succ, ite_eq_right (Ne.symm hlk), ↓reduceIte, detCol_eq_detΩ,
            ← vecCons_update]
          rw [Function.update_comm (Ne.symm hlk), Function.update_idem,
            Function.update_comm hlk]
        · refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hmk : m = k
          · simp [hmk, hlk]
          · by_cases hml : m = l
            · simp [hml]
            · simp only [ite_eq_right hml, ite_eq_right hmk, u, u', Fin.cases_succ, R, detCol_eq_detΩ,
                ← vecCons_update, ContinuousLinearMap.flip_apply, Hφ]
      rw [hrest]
      ring
  simp only [hterm, Finset.sum_add_distrib]
  -- the `D²g` terms cancel
  have hcg : ∑ k, ∑ l, (if l = k then (0 : ℝ) else
      detCol (Function.update (Function.update (colsD b φ y) k (w y)) l (Hg k l)) (a y)) = 0 := by
    rw [sum_ite_antisymm_eq_zero]
    intro k l hkl
    rw [← detCol_comp_swap _ _ (Ne.symm hkl),
      update2_comp_swap _ hkl _ _ _ (hHg l k)]
  -- the `D²φ` terms cancel
  have hcφ : ∑ k, ∑ l, (if l = k then (0 : ℝ) else
      ∑ m, if m = l then 0 else if m = k then 0 else R k l m) = 0 := by
    have e : ∀ k l, (if l = k then (0 : ℝ) else
        ∑ m, if m = l then 0 else if m = k then 0 else R k l m) =
        ∑ m, (if m = k then 0 else if l = k then 0 else if m = l then 0 else R k l m) := by
      intro k l
      by_cases hlk : l = k
      · simp [hlk]
      · rw [ite_eq_right hlk]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmk : m = k <;> by_cases hml : m = l <;> simp [hmk, hml, hlk]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    refine sum_ite_antisymm_eq_zero (fun k m => if l = k then 0 else if m = l then 0 else R k l m) ?_
    intro k m hkm
    by_cases hlk : l = k
    · subst hlk; simp [Ne.symm hkm]
    · by_cases hml : m = l
      · subst hml; simp [hlk]
      · simp only [ite_eq_right hlk, ite_eq_right hml, ite_eq_right (Ne.symm hml), ite_eq_right (fun h : k = l => hlk h.symm)]
        simp only [R]
        rw [← detCol_comp_swap _ _ (Ne.symm hkm), update3_comp_swap _ hkm hlk hml _ _ _ _ (hHφ m k)]
  rw [hcg, hcφ]
  ring

end Divergence

end PansuC2
