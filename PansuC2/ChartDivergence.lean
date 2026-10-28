/-
Divergence identities for the cofactor densities in one chart (input to CKL-JS Proposition 2.7 and
the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)).

* `detΩ u = det[u_0, …, u_{2n}]`, the determinant of `2n + 1` coordinate vectors of `V × ℝ`, as an
  alternating map (`detCol w a = detΩ (vecCons a w)`); its derivative along a curve of columns is the
  sum over the columns (`hasFDerivAt_detΩ_comp`); Cramer's identity
  `Σ_i det(u with u_i ← x) u_i = det(u) x` (`sum_detΩ_update_smul`).
* `colVec b a w φ y = Σ_k det[a, ∂_1φ, …, w (slot k), …, ∂_{2n}φ] b_k` (the vector field of the
  `(2n−1)`-form `φ^*(ι_w ι_a vol)`), and its divergence (`divB_colVec`):
  `div = Σ_k det[∂_k a, …, w (slot k), …] + Σ_k det[a, …, ∂_k w (slot k), …]`;
  the terms with second derivatives of `φ` cancel by the symmetry of `D²φ`.
* integration by parts in a chart against a compactly supported `C¹` function (`integral_mul_divB`).
-/
module

public import PansuC2.ChartFunctionals

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

/-! ### The determinant of coordinate vectors as an alternating map -/

/-- The Euclidean coordinates `(t, ⟨e_1, z⟩, …, ⟨e_{2n}, z⟩)` of a coordinate vector. -/
def coordVec : (V × ℝ) →ₗ[ℝ] (Fin (𝔪 + 1) → ℝ) where
  toFun x r := Fin.cases (motive := fun _ => ℝ) x.2 (fun k => rip (eV k) x.1) r
  map_add' x y := by
    funext r; cases r using Fin.cases <;> simp [rip_add_right]
  map_smul' c x := by
    funext r; cases r using Fin.cases <;> simp [rip_rsmul_right]

@[simp] lemma coordVec_zero (x : V × ℝ) : coordVec x 0 = x.2 := rfl

@[simp] lemma coordVec_succ (x : V × ℝ) (k : Fin 𝔪) : coordVec x k.succ = rip (eV k) x.1 := rfl

lemma coordVec_injective : Function.Injective (coordVec : (V × ℝ) → Fin (𝔪 + 1) → ℝ) := by
  intro x y h
  have h0 := congrFun h 0
  have hk : ∀ k, rip (eV k) x.1 = rip (eV k) y.1 := fun k => congrFun h k.succ
  simp only [coordVec_zero] at h0
  refine Prod.ext ?_ h0
  rw [← (eV (V := V)).sum_repr' x.1, ← (eV (V := V)).sum_repr' y.1]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hk k
  rw [rip_eq_real_inner', rip_eq_real_inner'] at this
  rw [this]
where
  rip_eq_real_inner' (a b : V) : rip a b = inner ℝ a b := by
    simp [rip, real_inner_eq_re_inner]

lemma coordMat_apply' (u : Fin (𝔪 + 1) → V × ℝ) (r c : Fin (𝔪 + 1)) :
    coordMat u r c = coordVec (u c) r := rfl

/-- `det[u_0, …, u_{2n}]` as an alternating map of the columns. -/
def detΩ : (V × ℝ) [⋀^Fin (𝔪 + 1)]→ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating : (Fin (𝔪 + 1) → ℝ) [⋀^Fin (𝔪 + 1)]→ₗ[ℝ] ℝ).compLinearMap coordVec

lemma detΩ_apply (u : Fin (𝔪 + 1) → V × ℝ) : detΩ u = (coordMat u).det := by
  rw [← Matrix.det_transpose]
  rfl

lemma detCol_eq_detΩ (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) : detCol w a = detΩ (vecCons a w) := by
  rw [detCol_apply, detΩ_apply]

lemma continuous_detΩ : Continuous (fun u : Fin (𝔪 + 1) → V × ℝ => detΩ u) := by
  simp only [detΩ_apply]
  refine Continuous.matrix_det (continuous_pi fun r => continuous_pi fun c => ?_)
  simp only [coordMat_apply']
  cases r using Fin.cases with
  | zero => exact (continuous_apply c).snd
  | succ k =>
    simp only [coordVec_succ]
    have h1 : Continuous fun u : Fin (𝔪 + 1) → V × ℝ => (u c).1 := (continuous_apply c).fst
    exact Complex.continuous_re.comp (continuous_const.inner h1)

/-- `detΩ` as a continuous multilinear map. -/
def detΩc : ContinuousMultilinearMap ℝ (fun _ : Fin (𝔪 + 1) => V × ℝ) ℝ :=
  ⟨detΩ.toMultilinearMap, continuous_detΩ⟩

@[simp] lemma detΩc_apply (u : Fin (𝔪 + 1) → V × ℝ) : detΩc u = detΩ u := rfl

/-- Replacing one column by a combination of the columns. -/
lemma detΩ_update_comb (u : Fin (𝔪 + 1) → V × ℝ) (k : Fin (𝔪 + 1)) (c : Fin (𝔪 + 1) → ℝ) :
    detΩ (Function.update u k (∑ l, c l • u l)) = c k * detΩ u := by
  have h := map_sum (detΩ.toMultilinearMap.toLinearMap u k) (fun l => c l • u l) Finset.univ
  simp only [MultilinearMap.toLinearMap_apply, map_smul] at h
  rw [AlternatingMap.coe_multilinearMap] at h
  rw [h, Finset.sum_eq_single k]
  · rw [Function.update_eq_self, smul_eq_mul]
  · intro l _ hl
    rw [detΩ.map_eq_zero_of_eq _ (i := k) (j := l) (by simp [Function.update_of_ne hl]) (Ne.symm hl),
      smul_zero]
  · simp

/-- **Cramer's identity**: `Σ_i det(u with u_i ← x) u_i = det(u) x`. -/
lemma sum_detΩ_update_smul (u : Fin (𝔪 + 1) → V × ℝ) (x : V × ℝ) :
    ∑ i, detΩ (Function.update u i x) • u i = detΩ u • x := by
  apply coordVec_injective
  rw [map_sum, map_smul]
  have hc := Matrix.mulVec_cramer (coordMat u) (coordVec x)
  have hupd : ∀ i, coordMat (Function.update u i x) = (coordMat u).updateCol i (coordVec x) := by
    intro i; ext r c
    rw [coordMat_apply', Matrix.updateCol_apply]
    by_cases h : c = i
    · subst h; simp
    · rw [Function.update_of_ne h, ite_eq_right h, coordMat_apply']
  funext r
  have := congrFun hc r
  simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, ← hupd, ← detΩ_apply,
    coordMat_apply', Pi.smul_apply, smul_eq_mul] at this
  simp only [Finset.sum_apply, Pi.smul_apply, map_smul, smul_eq_mul]
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ### Column lemmas for `detCol` -/

lemma vecCons_update (a : V × ℝ) (w : Fin 𝔪 → V × ℝ) (k : Fin 𝔪) (x : V × ℝ) :
    vecCons a (Function.update w k x) = Function.update (vecCons a w) k.succ x := by
  funext r
  cases r using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero k).symm]; simp [vecCons]
  | succ j =>
    by_cases h : j = k
    · subst h; simp [vecCons]
    · rw [Function.update_of_ne (fun h' => h (Fin.succ_injective _ h'))]
      simp [vecCons, Function.update_of_ne h]

omit [FiniteDimensional ℂ V] in
lemma vecCons_update_zero (a : V × ℝ) (w : Fin 𝔪 → V × ℝ) (x : V × ℝ) :
    Function.update (vecCons a w) 0 x = vecCons x w := by
  funext r
  cases r using Fin.cases with
  | zero => simp
  | succ j => rw [Function.update_of_ne (Fin.succ_ne_zero j)]; simp

/-- `det[a, w with w_k ← Σ_l c_l w_l] = c_k det[a, w]`. -/
lemma detCol_update_comb (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) (k : Fin 𝔪) (c : Fin 𝔪 → ℝ) :
    detCol (Function.update w k (∑ l, c l • w l)) a = c k * detCol w a := by
  rw [detCol_eq_detΩ, detCol_eq_detΩ, vecCons_update]
  have : (∑ l, c l • w l) = ∑ l : Fin (𝔪 + 1), (Fin.cases (motive := fun _ => ℝ) 0 c l) •
      vecCons a w l := by
    rw [Fin.sum_univ_succ]
    simp [vecCons]
  rw [this, detΩ_update_comb]
  simp

/-- The first column moved into slot `k`: `det[w_k, w with w_k ← x] = −det[x, w]`. -/
lemma detCol_update_swap (w : Fin 𝔪 → V × ℝ) (k : Fin 𝔪) (x : V × ℝ) :
    detCol (Function.update w k x) (w k) = -detCol w x := by
  rw [detCol_eq_detΩ, detCol_eq_detΩ, vecCons_update]
  have h := detΩ.map_swap (vecCons x w) (i := 0) (j := k.succ) (Fin.succ_ne_zero k).symm
  rw [← h]
  congr 1
  funext r
  simp only [Function.comp_apply]
  by_cases h0 : r = 0
  · subst h0
    rw [Equiv.swap_apply_left, Function.update_of_ne (Fin.succ_ne_zero k).symm]
    simp [vecCons]
  · by_cases hk : r = k.succ
    · subst hk
      rw [Equiv.swap_apply_right, Function.update_self]
      simp [vecCons]
    · rw [Equiv.swap_apply_of_ne_of_ne h0 hk, Function.update_of_ne hk]
      cases r using Fin.cases with
      | zero => exact absurd rfl h0
      | succ j => simp [vecCons]

/-- Swapping two of the last columns changes the sign. -/
lemma detCol_comp_swap (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) {k l : Fin 𝔪} (hkl : k ≠ l) :
    detCol (w ∘ Equiv.swap k l) a = -detCol w a := by
  rw [detCol_eq_detΩ, detCol_eq_detΩ]
  have h := detΩ.map_swap (vecCons a w) (i := k.succ) (j := l.succ)
    (fun h => hkl (Fin.succ_injective _ h))
  rw [← h]
  congr 1
  funext r
  cases r using Fin.cases with
  | zero =>
    simp only [Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k).symm (Fin.succ_ne_zero l).symm]
    rfl
  | succ j =>
    simp only [Function.comp_apply]
    rw [Function.Injective.swap_apply (Fin.succ_injective _)]
    rfl

/-- Linearity of `detCol` in a column slot. -/
lemma detCol_update_add (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) (k : Fin 𝔪) (x x' : V × ℝ) :
    detCol (Function.update w k (x + x')) a =
      detCol (Function.update w k x) a + detCol (Function.update w k x') a := by
  simp only [detCol_eq_detΩ, vecCons_update]
  exact detΩ.map_update_add _ _ _ _

lemma detCol_update_smul (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) (k : Fin 𝔪) (r : ℝ) (x : V × ℝ) :
    detCol (Function.update w k (r • x)) a = r * detCol (Function.update w k x) a := by
  simp only [detCol_eq_detΩ, vecCons_update]
  exact detΩ.map_update_smul _ _ _ _

/-- **Cramer's identity in `detCol` form**:
`Σ_k det[a, w with w_k ← x] w_k = det[a, w] x − det[x, w] a`. -/
lemma sum_detCol_update_smul (w : Fin 𝔪 → V × ℝ) (a x : V × ℝ) :
    ∑ k, detCol (Function.update w k x) a • w k = detCol w a • x - detCol w x • a := by
  have h := sum_detΩ_update_smul (vecCons a w) x
  rw [Fin.sum_univ_succ] at h
  simp only [vecCons_update_zero, ← vecCons_update, ← detCol_eq_detΩ, Matrix.cons_val_zero,
    Matrix.cons_val_succ] at h
  rw [← h]
  abel

/-! ### Derivatives -/

/-- Derivative of `y ↦ det[u_0(y), …, u_{2n}(y)]`: the sum over the columns. -/
lemma hasFDerivAt_detΩ_comp {u : E → Fin (𝔪 + 1) → V × ℝ} {u' : Fin (𝔪 + 1) → E →L[ℝ] V × ℝ}
    {y : E} (hu : ∀ c, HasFDerivAt (fun y => u y c) (u' c) y) :
    HasFDerivAt (fun y => detΩ (u y))
      ((detΩc.linearDeriv (u y)).comp (ContinuousLinearMap.pi u')) y := by
  have h1 : HasFDerivAt u (ContinuousLinearMap.pi u') y := by
    rw [hasFDerivAt_pi]; intro c; simpa using hu c
  exact (detΩc.hasFDerivAt (u y)).comp y h1

lemma hasFDerivAt_detΩ_comp_apply {u : E → Fin (𝔪 + 1) → V × ℝ}
    {u' : Fin (𝔪 + 1) → E →L[ℝ] V × ℝ} (y v : E) :
    ((detΩc.linearDeriv (u y)).comp (ContinuousLinearMap.pi u')) v =
      ∑ c, detΩ (Function.update (u y) c (u' c v)) := by
  simp [ContinuousMultilinearMap.linearDeriv_apply]

lemma sum_ite_antisymm_eq_zero {n : ℕ} (T : Fin n → Fin n → ℝ)
    (h : ∀ k l, k ≠ l → T k l = -T l k) :
    ∑ k, ∑ l, (if l = k then 0 else T k l) = 0 := by
  have h1 : ∑ k, ∑ l, (if l = k then 0 else T k l) =
      ∑ k, ∑ l, (if k = l then 0 else T l k) := Finset.sum_comm
  have h2 : ∑ k, ∑ l, (if k = l then 0 else T l k) =
      -∑ k, ∑ l, (if l = k then 0 else T k l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hkl : l = k
    · subst hkl; simp
    · rw [ite_eq_right (Ne.symm hkl), ite_eq_right hkl, h l k hkl]
  linarith

lemma sum_split_diag {n : ℕ} (g : Fin n → ℝ) (k : Fin n) :
    ∑ l, g l = g k + ∑ l, (if l = k then 0 else g l) := by
  have : ∀ l, g l = (if l = k then g l else 0) + (if l = k then 0 else g l) := by
    intro l; split_ifs <;> simp
  conv_lhs => rw [Finset.sum_congr rfl fun l _ => this l]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k g, ite_eq_left (Finset.mem_univ _)]

section Divergence

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- The columns `∂_jφ(y) = Dφ_y(b_j)`. -/
def colsD (φ : E → V × ℝ) (y : E) : Fin 𝔪 → V × ℝ := fun j => fderiv ℝ φ y (b j)

/-- The vector field `Σ_k det[a, ∂_1φ, …, w (slot k), …, ∂_{2n}φ] b_k` of the chart. -/
def colVec (a w φ : E → V × ℝ) (y : E) : E :=
  ∑ k, detCol (Function.update (colsD b φ y) k (w y)) (a y) • b k

/-- The divergence `Σ_k ∂_k A^k` in the basis `b` (the trace of `DA`). -/
def divB (A : E → E) (y : E) : ℝ := ∑ k, b.coord k (fderiv ℝ A y (b k))

lemma coord_sum_smul (c : Fin 𝔪 → ℝ) (k : Fin 𝔪) : b.coord k (∑ l, c l • b l) = c k := by
  rw [← Module.Basis.equivFun_symm_apply, Module.Basis.coord_apply, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

variable {b}

lemma divB_eq_of_hasFDerivAt {A : E → E} {f : Fin 𝔪 → E → ℝ} {f' : Fin 𝔪 → E →L[ℝ] ℝ} {y : E}
    (hA : A = fun y => ∑ k, f k y • b k) (hf : ∀ k, HasFDerivAt (f k) (f' k) y) :
    divB b A y = ∑ k, f' k (b k) := by
  have hd : HasFDerivAt A (∑ k, (f' k).smulRight (b k)) y := by
    rw [hA]; exact HasFDerivAt.fun_sum fun k _ => (hf k).smul_const (b k)
  simp only [divB, hd.fderiv, _root_.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coord_sum_smul b (fun l => f' l (b k)) k]

/-- **Divergence of `colVec`**: for `φ ∈ C²` and `a`, `w` differentiable at `y`,
`div(Σ_k det[a, ∂φ, w (slot k)] b_k) = Σ_k det[∂_k a, ∂φ, w (slot k)] + Σ_k det[a, ∂φ, ∂_k w (slot k)]`.
The terms with `∂_k∂_lφ` cancel since `D²φ` is symmetric. -/
theorem divB_colVec {a w φ : E → V × ℝ} {y : E} (hφ : ContDiffAt ℝ 2 φ y)
    (ha : DifferentiableAt ℝ a y) (hw : DifferentiableAt ℝ w y) :
    divB b (colVec b a w φ) y =
      ∑ k, detCol (Function.update (colsD b φ y) k (w y)) (fderiv ℝ a y (b k)) +
        ∑ k, detCol (Function.update (colsD b φ y) k (fderiv ℝ w y (b k))) (a y) := by
  have hD : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ φ y := hφ.isSymmSndFDerivAt (by simp)
  set H : Fin 𝔪 → Fin 𝔪 → V × ℝ := fun k l => fderiv ℝ (fderiv ℝ φ) y (b k) (b l)
  have hH : ∀ k l, H k l = H l k := fun k l => hsymm _ _
  have hcol : ∀ l, HasFDerivAt (fun y => fderiv ℝ φ y (b l))
      ((fderiv ℝ (fderiv ℝ φ) y).flip (b l)) y := by
    intro l
    have := hD.clm_apply (hasFDerivAt_const (b l) y)
    simpa using this
  -- the columns of the `k`-th determinant and their derivatives
  set u : Fin 𝔪 → E → Fin (𝔪 + 1) → V × ℝ := fun k y =>
    vecCons (a y) (Function.update (colsD b φ y) k (w y))
  set u' : Fin 𝔪 → Fin (𝔪 + 1) → E →L[ℝ] V × ℝ := fun k c =>
    Fin.cases (motive := fun _ => E →L[ℝ] V × ℝ) (fderiv ℝ a y)
      (fun l => if l = k then fderiv ℝ w y else (fderiv ℝ (fderiv ℝ φ) y).flip (b l)) c
  have hu : ∀ k c, HasFDerivAt (fun y => u k y c) (u' k c) y := by
    intro k c
    cases c using Fin.cases with
    | zero =>
      simp only [u, u', Matrix.cons_val_zero, Fin.cases_zero]; exact ha.hasFDerivAt
    | succ l =>
      by_cases hl : l = k
      · subst hl
        simp only [u, u', Matrix.cons_val_succ, Fin.cases_succ, ite_eq_left rfl, Function.update_self]
        exact hw.hasFDerivAt
      · simp only [u, u', Matrix.cons_val_succ, Fin.cases_succ, ite_eq_right hl]
        have : (fun y => Function.update (colsD b φ y) k (w y) l) =
            fun y => fderiv ℝ φ y (b l) := by
          funext y; rw [Function.update_of_ne hl]; rfl
        rw [this]; exact hcol l
  have hf : ∀ k, HasFDerivAt (fun y => detΩ (u k y))
      ((detΩc.linearDeriv (u k y)).comp (ContinuousLinearMap.pi (u' k))) y :=
    fun k => hasFDerivAt_detΩ_comp (hu k)
  have hA : colVec b a w φ = fun y => ∑ k, detΩ (u k y) • b k := by
    funext y; simp only [colVec, detCol_eq_detΩ, u]
  rw [divB_eq_of_hasFDerivAt hA hf]
  simp only [hasFDerivAt_detΩ_comp_apply]
  -- expand the sum over the columns
  have hterm : ∀ k, ∑ c, detΩ (Function.update (u k y) c (u' k c (b k))) =
      detCol (Function.update (colsD b φ y) k (w y)) (fderiv ℝ a y (b k)) +
        detCol (Function.update (colsD b φ y) k (fderiv ℝ w y (b k))) (a y) +
        ∑ l, (if l = k then 0 else
          detCol (Function.update (Function.update (colsD b φ y) k (w y)) l (H k l)) (a y)) := by
    intro k
    rw [Fin.sum_univ_succ, add_assoc]
    congr 1
    · simp only [u, u', Fin.cases_zero, detCol_eq_detΩ, vecCons_update_zero]
    · rw [sum_split_diag _ k]
      congr 1
      · simp only [u, u', Fin.cases_succ, ↓reduceIte, detCol_eq_detΩ, ← vecCons_update,
          Function.update_idem]
      · refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l = k
        · simp [hl]
        · simp only [ite_eq_right hl, u, u', Fin.cases_succ, detCol_eq_detΩ, ← vecCons_update,
            ContinuousLinearMap.flip_apply, H]
  simp only [hterm, Finset.sum_add_distrib]
  rw [sum_ite_antisymm_eq_zero, add_zero]
  intro k l hkl
  rw [← detCol_comp_swap _ _ (Ne.symm hkl)]
  have hG : Function.update (Function.update (colsD b φ y) l (w y)) k (H l k) ∘ Equiv.swap l k =
      Function.update (Function.update (colsD b φ y) k (w y)) l (H k l) := by
    funext r
    simp only [Function.comp_apply]
    by_cases hrk : r = k
    · subst hrk
      rw [Equiv.swap_apply_right, Function.update_of_ne (Ne.symm hkl), Function.update_self,
        Function.update_of_ne hkl, Function.update_self]
    · by_cases hrl : r = l
      · subst hrl
        rw [Equiv.swap_apply_left, Function.update_self, Function.update_self, hH]
      · rw [Equiv.swap_apply_of_ne_of_ne hrl hrk, Function.update_of_ne hrk,
          Function.update_of_ne hrl, Function.update_of_ne hrl, Function.update_of_ne hrk]
  rw [hG]

/-- `Dφ(Σ_k det[a, ∂φ, w (slot k)] b_k) = det[a, ∂φ] w − det[w, ∂φ] a` (Cramer). -/
lemma fderiv_colVec (a w φ : E → V × ℝ) (y : E) :
    fderiv ℝ φ y (colVec b a w φ y) =
      detCol (colsD b φ y) (a y) • w y - detCol (colsD b φ y) (w y) • a y := by
  rw [← sum_detCol_update_smul]
  simp only [colVec, map_sum, map_smul]
  rfl

omit [FiniteDimensional ℂ V] in
lemma contDiffOn_colsD_apply {U : Set E} (hU : IsOpen U) {φ : E → V × ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    (j : Fin 𝔪) : ContDiffOn ℝ 1 (fun y => colsD b φ y j) U :=
  (hφ.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const

lemma contDiffOn_colVec {U : Set E} (hU : IsOpen U) {a w φ : E → V × ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (ha : ContDiffOn ℝ 1 a U) (hw : ContDiffOn ℝ 1 w U) :
    ContDiffOn ℝ 1 (colVec b a w φ) U := by
  unfold colVec
  refine ContDiffOn.sum fun k _ => ContDiffOn.smul ?_ contDiffOn_const
  simp only [detCol_eq_detΩ, ← detΩc_apply]
  refine (ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (n := 1) (detΩc (V := V))).comp_contDiffOn
    (contDiffOn_pi.mpr fun c => ?_)
  cases c using Fin.cases with
  | zero => simpa using ha
  | succ l =>
    simp only [Matrix.cons_val_succ]
    by_cases hl : l = k
    · subst hl; simpa using hw
    · simp only [Function.update_of_ne hl]
      exact contDiffOn_colsD_apply hU hφ l

end Divergence

/-! ### Integration by parts in a chart -/

section IBP

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℂ V] in
lemma integrable_of_continuousOn_compact (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {K : Set E}
    (hK : IsCompact K) {f : E → ℝ} (hf : ContinuousOn f K) (h0 : ∀ y ∉ K, f y = 0) :
    Integrable f μ := by
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp (hf.integrableOn_compact hK)
  intro y hy
  by_contra h
  exact hy (h0 y h)

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- **Integration by parts in a chart**: for `ψ ∈ C¹(U)` vanishing on `U ∖ K`, `K ⊆ U` compact, and a
`C¹` vector field `A` on `U`, `∫_U ψ div A = −∫_U Dψ[A]`. -/
theorem integral_mul_divB (μ : Measure E) [μ.IsAddHaarMeasure] {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {ψ : E → ℝ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hψK : ∀ y ∈ U, y ∉ K → ψ y = 0) {A : E → E} (hA : ContDiffOn ℝ 1 A U) :
    ∫ y in U, ψ y * divB b A y ∂μ = -∫ y in U, fderiv ℝ ψ y (A y) ∂μ := by
  classical
  set ψt : E → ℝ := fun y => if y ∈ U then ψ y else 0 with hψt
  have hsupp : ∀ y, ψt y ≠ 0 → y ∈ K := by
    intro y hy
    by_contra hyK
    simp only [hψt] at hy
    split_ifs at hy with hyU
    · exact hy (hψK y hyU hyK)
    · exact hy rfl
  have hKc : IsClosed K := hK.isClosed
  have hev_in : ∀ y ∈ U, ψt =ᶠ[𝓝 y] ψ := by
    intro y hy
    filter_upwards [hU.mem_nhds hy] with z hz
    simp [hψt, hz]
  have hev_out : ∀ y ∉ K, ψt =ᶠ[𝓝 y] fun _ => 0 := by
    intro y hy
    filter_upwards [hKc.isOpen_compl.mem_nhds hy] with z hz
    by_contra h
    exact hz (hsupp z h)
  have hψd : ∀ y ∈ U, DifferentiableAt ℝ ψ y := fun y hy =>
    (hψ.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hψtd : ∀ y, DifferentiableAt ℝ ψt y := by
    intro y
    by_cases hy : y ∈ U
    · exact (hψd y hy).congr_of_eventuallyEq (hev_in y hy)
    · have hyK : y ∉ K := fun h => hy (hKU h)
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (hev_out y hyK)
  have hfd_in : ∀ y ∈ U, fderiv ℝ ψt y = fderiv ℝ ψ y := fun y hy => (hev_in y hy).fderiv_eq
  have hfd_out : ∀ y ∉ K, fderiv ℝ ψt y = 0 := by
    intro y hy
    rw [(hev_out y hy).fderiv_eq, fderiv_const_apply]
  have hAd : ∀ y ∈ U, DifferentiableAt ℝ A y := fun y hy =>
    (hA.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hDψc : ContinuousOn (fderiv ℝ ψ) U := hψ.continuousOn_fderiv_of_isOpen hU le_rfl
  have hDAc : ContinuousOn (fderiv ℝ A) U := hA.continuousOn_fderiv_of_isOpen hU le_rfl
  set a : Fin (Module.finrank ℝ V) → E → ℝ := fun k y => b.coord k (A y)
  have had : ∀ k, ∀ y ∈ U, HasFDerivAt (a k) ((b.coord k).toContinuousLinearMap.comp
      (fderiv ℝ A y)) y := fun k y hy =>
    (b.coord k).toContinuousLinearMap.hasFDerivAt.comp y (hAd y hy).hasFDerivAt
  have hac : ∀ k, ContinuousOn (a k) U := fun k =>
    (b.coord k).toContinuousLinearMap.continuous.comp_continuousOn hA.continuousOn
  -- integration by parts for each coordinate
  have hk : ∀ k, ∫ y, ψt y * fderiv ℝ (a k) y (b k) ∂μ =
      -∫ y, fderiv ℝ ψt y (b k) * a k y ∂μ := by
    intro k
    have hcont1 : ContinuousOn (fun y => fderiv ℝ ψt y (b k) * a k y) K := by
      refine ((hDψc.mono hKU).clm_apply (continuousOn_const (c := b k)) |>.mul ((hac k).mono hKU)).congr ?_
      intro y hy; simp only [Pi.mul_apply, hfd_in y (hKU hy)]
    have hcont2 : ContinuousOn (fun y => ψt y * fderiv ℝ (a k) y (b k)) K := by
      refine ((hψ.continuousOn.mono hKU).mul
        (((b.coord k).toContinuousLinearMap.continuous.comp_continuousOn
          ((hDAc.mono hKU).clm_apply (continuousOn_const (c := b k)))))).congr ?_
      intro y hy
      simp only [hψt, ite_eq_left (hKU hy), (had k y (hKU hy)).fderiv]
      rfl
    have hcont3 : ContinuousOn (fun y => ψt y * a k y) K := by
      refine ((hψ.continuousOn.mono hKU).mul ((hac k).mono hKU)).congr ?_
      intro y hy; simp [hψt, hKU hy]
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_of_continuousOn_compact μ hK hcont1 ?_)
      (integrable_of_continuousOn_compact μ hK hcont2 ?_)
      (integrable_of_continuousOn_compact μ hK hcont3 ?_)
      (fun y _ => hψtd y) (fun y hy => ?_)
    · intro y hy; simp [hfd_out y hy]
    · intro y hy
      have : ψt y = 0 := by by_contra h; exact hy (hsupp y h)
      simp [this]
    · intro y hy
      have : ψt y = 0 := by by_contra h; exact hy (hsupp y h)
      simp [this]
    · have hyK : y ∈ K := closure_minimal (fun z hz => hsupp z hz) hKc hy
      exact (had k y (hKU hyK)).differentiableAt
  -- assemble
  have hint2 : ∀ k, Integrable (fun y => ψt y * fderiv ℝ (a k) y (b k)) μ := by
    intro k
    refine integrable_of_continuousOn_compact μ hK ?_ ?_
    · refine ((hψ.continuousOn.mono hKU).mul
        (((b.coord k).toContinuousLinearMap.continuous.comp_continuousOn
          ((hDAc.mono hKU).clm_apply (continuousOn_const (c := b k)))))).congr ?_
      intro y hy
      simp only [hψt, ite_eq_left (hKU hy), (had k y (hKU hy)).fderiv]
      rfl
    · intro y hy
      have : ψt y = 0 := by by_contra h; exact hy (hsupp y h)
      simp [this]
  have hint1 : ∀ k, Integrable (fun y => fderiv ℝ ψt y (b k) * a k y) μ := by
    intro k
    refine integrable_of_continuousOn_compact μ hK ?_ ?_
    · refine ((hDψc.mono hKU).clm_apply (continuousOn_const (c := b k)) |>.mul
        ((hac k).mono hKU)).congr ?_
      intro y hy; simp only [Pi.mul_apply, hfd_in y (hKU hy)]
    · intro y hy; simp [hfd_out y hy]
  have hL : ∫ y in U, ψ y * divB b A y ∂μ = ∑ k, ∫ y, ψt y * fderiv ℝ (a k) y (b k) ∂μ := by
    rw [← integral_finsetSum _ fun k _ => hint2 k]
    have e : ∫ y in U, (∑ k, ψt y * fderiv ℝ (a k) y (b k)) ∂μ =
        ∫ y, (∑ k, ψt y * fderiv ℝ (a k) y (b k)) ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      simp [hψt, hy]
    rw [← e]
    refine setIntegral_congr_fun hU.measurableSet fun y hy => ?_
    simp only [hψt, ite_eq_left hy, divB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(had k y hy).fderiv]; rfl
  have hR : ∫ y in U, fderiv ℝ ψ y (A y) ∂μ = ∑ k, ∫ y, fderiv ℝ ψt y (b k) * a k y ∂μ := by
    rw [← integral_finsetSum _ fun k _ => hint1 k]
    have e : ∫ y in U, (∑ k, fderiv ℝ ψt y (b k) * a k y) ∂μ =
        ∫ y, (∑ k, fderiv ℝ ψt y (b k) * a k y) ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      have hyK : y ∉ K := fun h => hy (hKU h)
      simp [hfd_out y hyK]
    rw [← e]
    refine setIntegral_congr_fun hU.measurableSet fun y hy => ?_
    simp only [hfd_in y hy]
    conv_lhs => rw [← b.sum_repr (A y)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  rw [hL, hR, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => hk k

end IBP

end PansuC2
