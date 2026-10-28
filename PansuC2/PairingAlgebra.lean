/-
Linear algebra of columns for CKL-JS Proposition 2.9 (the `C³` route).

* `detCol_update2_comb`: replacing two of the last columns by combinations of the columns.
* `sum_detCol_update_decomp` (**one updated column**): if `M v = D(T v) + μ(v) ñ` and `a = D v_a + λ ñ`, then
  `Σ_k det[a, ∂φ, M b_k (slot k)] = tr T · det[a, ∂φ] − μ(v_a) det[ñ, ∂φ]` (`∂_jφ = D b_j`).
* `sum_detCol_update2_decomp` (**two updated columns**): if `M_i v = D(T_i v) + μ_i(v) ñ`, then
  `Σ_{k ≠ l} det[ñ, ∂φ, M₁ b_k (slot k), M₂ b_l (slot l)] = (tr T₁ tr T₂ − tr(T₁T₂)) det[ñ, ∂φ]`.
* `fderiv2_detP_cm`: the second derivative of the determinant, column by column.
* `rip_gdot_eq`, `rip_gmix_eq`: `⟨Ġ_W, X⟩` and `⟨G_{UW}, X⟩` through determinants of columns.
* `Wof`: a chart-level field `g : E → V × ℝ` as an ambient field (`Wof ch g ∘ φ = g` on the chart domain
  when `φ` is injective there), so that the chart densities of `ChartForms.lean` apply to chart-level
  fields.
-/
module

public import PansuC2.LocalPairing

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

/-! ### Two updated columns -/

section Columns

lemma detCol_eq_zero_of_eq (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) {i j : Fin 𝔪} (hij : i ≠ j)
    (h : w i = w j) : detCol w a = 0 := by
  rw [detCol_eq_detΩ]
  exact detΩ.map_eq_zero_of_eq _ (i := i.succ) (j := j.succ) (by simpa [vecCons] using h)
    (fun h' => hij (Fin.succ_injective _ h'))

lemma detCol_update_zero (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) (k : Fin 𝔪) :
    detCol (Function.update w k 0) a = 0 := by
  have := detCol_update_smul w a k 0 0
  rwa [zero_smul, zero_mul] at this

/-- Linearity of `detCol` in a column slot, for finite sums. -/
lemma detCol_update_sum (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) (k : Fin 𝔪) {ι : Type*} (s : Finset ι)
    (d : ι → ℝ) (x : ι → V × ℝ) :
    detCol (Function.update w k (∑ p ∈ s, d p • x p)) a =
      ∑ p ∈ s, d p * detCol (Function.update w k (x p)) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [detCol_update_zero]
  | insert q s hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq, detCol_update_add, detCol_update_smul, ih]

/-- The basic two-slot determinant: `det[a, w with w_k ← w_m, w_l ← w_p]`. -/
lemma detCol_update2_basis (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) {k l : Fin 𝔪} (hkl : k ≠ l)
    (m p : Fin 𝔪) :
    detCol (Function.update (Function.update w k (w m)) l (w p)) a =
      (if m = k ∧ p = l then detCol w a else 0) - (if m = l ∧ p = k then detCol w a else 0) := by
  set w' := Function.update (Function.update w k (w m)) l (w p)
  have hk : w' k = w m := by simp [w', Function.update_of_ne hkl]
  have hl : w' l = w p := by simp [w']
  have hj : ∀ j, j ≠ k → j ≠ l → w' j = w j := fun j hjk hjl => by
    simp [w', Function.update_of_ne hjk, Function.update_of_ne hjl]
  by_cases h1 : m = k ∧ p = l
  · obtain ⟨rfl, rfl⟩ := h1
    have : w' = w := by
      funext j
      by_cases hjk : j = m
      · subst hjk; exact hk
      · by_cases hjl : j = p
        · subst hjl; exact hl
        · exact hj j hjk hjl
    rw [this, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h => hkl h.1), sub_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : m = l ∧ p = k
    · obtain ⟨rfl, rfl⟩ := h2
      have : w' = w ∘ Equiv.swap p m := by
        funext j
        by_cases hjk : j = p
        · subst hjk; rw [hk]; simp [Equiv.swap_apply_left]
        · by_cases hjl : j = m
          · subst hjl; rw [hl]; simp [Equiv.swap_apply_right]
          · rw [hj j hjk hjl]; simp [Equiv.swap_apply_of_ne_of_ne hjk hjl]
      rw [this, detCol_comp_swap w a hkl, ite_eq_left ⟨rfl, rfl⟩]; ring
    · rw [ite_eq_right h2, sub_zero]
      -- two equal columns
      by_cases hmk : m = k
      · have hpl : p ≠ l := fun h => h1 ⟨hmk, h⟩
        by_cases hpk : p = k
        · exact detCol_eq_zero_of_eq w' a hkl (by rw [hk, hl, hmk, hpk])
        · exact detCol_eq_zero_of_eq w' a (i := l) (j := p) (Ne.symm hpl)
            (by rw [hl, hj p hpk hpl])
      · by_cases hml : m = l
        · have hpk : p ≠ k := fun h => h2 ⟨hml, h⟩
          by_cases hpl : p = l
          · exact detCol_eq_zero_of_eq w' a hkl (by rw [hk, hl, hml, hpl])
          · exact detCol_eq_zero_of_eq w' a (i := l) (j := p) (Ne.symm hpl)
              (by rw [hl, hj p hpk hpl])
        · exact detCol_eq_zero_of_eq w' a (i := k) (j := m) (Ne.symm hmk)
            (by rw [hk, hj m hmk hml])

/-- `det[a, w with w_k ← Σ_m c_m w_m, w_l ← Σ_p d_p w_p] = (c_k d_l − c_l d_k) det[a, w]` (`k ≠ l`). -/
lemma detCol_update2_comb (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) {k l : Fin 𝔪} (hkl : k ≠ l)
    (c d : Fin 𝔪 → ℝ) :
    detCol (Function.update (Function.update w k (∑ m, c m • w m)) l (∑ p, d p • w p)) a =
      (c k * d l - c l * d k) * detCol w a := by
  classical
  rw [detCol_update_sum]
  have h1 : ∀ p, detCol (Function.update (Function.update w k (∑ m, c m • w m)) l (w p)) a =
      ∑ m, c m * detCol (Function.update (Function.update w k (w m)) l (w p)) a := by
    intro p
    rw [Function.update_comm hkl, detCol_update_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Function.update_comm (Ne.symm hkl)]
  simp only [h1, detCol_update2_basis w a hkl, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [mul_ite, mul_zero, ite_and]
  simp [Finset.sum_ite_eq']
  ring

lemma detCol_update_self (w : Fin 𝔪 → V × ℝ) (k : Fin 𝔪) (x : V × ℝ) :
    detCol (Function.update w k x) x = 0 := by
  have := detCol_self (Function.update w k x) k
  rwa [Function.update_self] at this

lemma detCol_update_of_ne (w : Fin 𝔪 → V × ℝ) {k l : Fin 𝔪} (hlk : l ≠ k) (x : V × ℝ) :
    detCol (Function.update w k x) (w l) = 0 := by
  have := detCol_self (Function.update w k x) l
  rwa [Function.update_of_ne hlk] at this

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

lemma map_eq_sum_repr (D : E →ₗ[ℝ] V × ℝ) (v : E) : D v = ∑ l, b.repr v l • D (b l) := by
  conv_lhs => rw [← b.sum_repr v, map_sum]
  simp only [map_smul]

/-- **One updated column.** If `M v = D(T v) + μ(v) n` and `a = D v_a + λ n`, then
`Σ_k det[a, ∂φ with ∂_kφ ← M b_k] = tr T · det[a, ∂φ] − μ(v_a) det[n, ∂φ]`, `∂_jφ = D b_j`. -/
lemma sum_detCol_update_decomp (D : E →ₗ[ℝ] V × ℝ) (T : E →ₗ[ℝ] E) (μ : E →ₗ[ℝ] ℝ) (n : V × ℝ)
    (M : E →ₗ[ℝ] V × ℝ) (hM : ∀ v, M v = D (T v) + μ v • n) (va : E) (lam : ℝ) :
    ∑ k, detCol (Function.update (fun j => D (b j)) k (M (b k))) (D va + lam • n) =
      LinearMap.trace ℝ E T * detCol (fun j => D (b j)) (D va + lam • n) -
        μ va * detCol (fun j => D (b j)) n := by
  set w : Fin 𝔪 → V × ℝ := fun j => D (b j)
  have hterm : ∀ k, detCol (Function.update w k (M (b k))) (D va + lam • n) =
      b.repr (T (b k)) k * detCol w (D va + lam • n) - b.repr va k * μ (b k) * detCol w n := by
    intro k
    rw [hM, detCol_update_add, detCol_update_smul, map_eq_sum_repr b D (T (b k)),
      detCol_update_comb]
    have h2 : detCol (Function.update w k n) (D va + lam • n) = -(b.repr va k * detCol w n) := by
      rw [map_add, map_smul, detCol_update_self, smul_zero, add_zero, map_eq_sum_repr b D va,
        map_sum, Finset.sum_eq_single k]
      · rw [map_smul, detCol_update_swap, smul_eq_mul]; ring
      · intro l _ hl
        rw [map_smul, detCol_update_of_ne w hl, smul_zero]
      · simp
    rw [h2]; ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, LinearMap.trace_eq_matrix_trace ℝ b T, Matrix.trace]
  have hμ : ∑ k, b.repr va k * μ (b k) = μ va := by
    conv_rhs => rw [← b.sum_repr va, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hμ]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]

/-- **Two updated columns.** If `M_i v = D(T_i v) + μ_i(v) n`, then
`Σ_{k ≠ l} det[n, ∂φ with ∂_kφ ← M₁ b_k, ∂_lφ ← M₂ b_l] = (tr T₁ tr T₂ − tr(T₁T₂)) det[n, ∂φ]`. -/
lemma sum_detCol_update2_decomp (D : E →ₗ[ℝ] V × ℝ) (T₁ T₂ : E →ₗ[ℝ] E) (μ₁ μ₂ : E →ₗ[ℝ] ℝ)
    (n : V × ℝ) (M₁ M₂ : E →ₗ[ℝ] V × ℝ) (hM₁ : ∀ v, M₁ v = D (T₁ v) + μ₁ v • n)
    (hM₂ : ∀ v, M₂ v = D (T₂ v) + μ₂ v • n) :
    ∑ k, ∑ l, (if l = k then 0 else
      detCol (Function.update (Function.update (fun j => D (b j)) k (M₁ (b k))) l (M₂ (b l))) n) =
      (LinearMap.trace ℝ E T₁ * LinearMap.trace ℝ E T₂ - LinearMap.trace ℝ E (T₁ ∘ₗ T₂)) *
        detCol (fun j => D (b j)) n := by
  set w : Fin 𝔪 → V × ℝ := fun j => D (b j)
  set A₁ := LinearMap.toMatrix b b T₁
  set A₂ := LinearMap.toMatrix b b T₂
  have hterm : ∀ k l, l ≠ k →
      detCol (Function.update (Function.update w k (M₁ (b k))) l (M₂ (b l))) n =
        (A₁ k k * A₂ l l - A₁ l k * A₂ k l) * detCol w n := by
    intro k l hlk
    rw [hM₂, detCol_update_add, detCol_update_smul, detCol_update_self, mul_zero, add_zero,
      Function.update_comm (Ne.symm hlk), hM₁, detCol_update_add, detCol_update_smul,
      detCol_update_self, mul_zero, add_zero, Function.update_comm hlk,
      map_eq_sum_repr b D (T₁ (b k)), map_eq_sum_repr b D (T₂ (b l)),
      detCol_update2_comb w n (Ne.symm hlk)]
    simp only [A₁, A₂, LinearMap.toMatrix_apply]
  have hsum : ∀ k, ∑ l, (if l = k then 0 else
      detCol (Function.update (Function.update w k (M₁ (b k))) l (M₂ (b l))) n) =
      ∑ l, (A₁ k k * A₂ l l - A₁ l k * A₂ k l) * detCol w n := by
    intro k
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hlk : l = k
    · subst hlk; simp
    · rw [ite_eq_right hlk, hterm k l hlk]
  rw [Finset.sum_congr rfl fun k _ => hsum k]
  simp only [← Finset.sum_mul]
  congr 1
  rw [LinearMap.trace_eq_matrix_trace ℝ b T₁, LinearMap.trace_eq_matrix_trace ℝ b T₂,
    LinearMap.trace_eq_matrix_trace ℝ b (T₁ ∘ₗ T₂), LinearMap.toMatrix_comp b b b,
    Matrix.trace, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k l => A₁ l k * A₂ k l), Finset.sum_comm (f := fun x i => A₁ i i * A₂ x x)]

end Columns

/-! ### The second derivative of the determinant -/

section Det2

lemma cm_add_smul (u u' : Fin (𝔪 + 1) → V × ℝ) (r : ℝ) :
    cm (fun c => u c + r • u' c) = cm u + r • cm u' := by
  ext i j
  cases i using Fin.cases <;> simp [cm, coordMat, rip_add_right, rip_rsmul_right]

/-- `D²det(A)[B, C] = Σ_{c ≠ c'} det(A with column c ← C_c, column c' ← B_{c'})`. -/
lemma fderiv2_detP_cm (u u' u'' : Fin (𝔪 + 1) → V × ℝ) :
    fderiv ℝ (fderiv ℝ detP) (cm u) (cm u') (cm u'') =
      ∑ c, ∑ c', (if c' = c then 0 else
        detΩ (Function.update (Function.update u c (u'' c)) c' (u' c'))) := by
  have hlin : HasDerivAt (fun r : ℝ => cm u + r • cm u') (cm u') 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (cm u')).const_add (cm u)
  have hD : Differentiable ℝ (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ detP (cm u + r • cm u') (cm u''))
      (fderiv ℝ (fderiv ℝ detP) (cm u) (cm u') (cm u'')) 0 := by
    have h0 := (hD (cm u + (0 : ℝ) • cm u')).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
    have hc : HasDerivAt (fun _ : ℝ => cm u'') 0 0 := hasDerivAt_const _ _
    have h := h0.clm_apply hc
    rw [zero_smul, add_zero, map_zero, add_zero] at h
    exact h
  have hfun : (fun r : ℝ => fderiv ℝ detP (cm u + r • cm u') (cm u'')) =
      fun r => ∑ c, detΩ (Function.update (fun c'' => u c'' + r • u' c'') c (u'' c)) := by
    funext r
    rw [← cm_add_smul, fderiv_detP_cm]
  rw [hfun] at h1
  have h2 : HasDerivAt (fun r : ℝ => ∑ c, detΩ (Function.update (fun c'' => u c'' + r • u' c'') c
      (u'' c))) (∑ c, ∑ c', detΩ (Function.update (Function.update u c (u'' c)) c'
        (if c' = c then 0 else u' c'))) 0 := by
    refine HasDerivAt.fun_sum fun c _ => ?_
    set col : ℝ → Fin (𝔪 + 1) → V × ℝ := fun r =>
      Function.update (fun c'' => u c'' + r • u' c'') c (u'' c)
    set col' : Fin (𝔪 + 1) → ℝ →L[ℝ] V × ℝ := fun c'' =>
      (ContinuousLinearMap.id ℝ ℝ).smulRight (if c'' = c then 0 else u' c'')
    have hcol : ∀ c'', HasFDerivAt (fun r => col r c'') (col' c'') 0 := by
      intro c''
      by_cases h : c'' = c
      · subst h
        simp only [col, col', Function.update_self, ite_eq_left rfl]
        simpa using hasFDerivAt_const (u'' c'') (0 : ℝ)
      · simp only [col, col', Function.update_of_ne h, ite_eq_right h]
        exact ((hasFDerivAt_id (0 : ℝ)).smul_const (u' c'')).const_add (u c'')
    have := (hasFDerivAt_detΩ_comp (E := ℝ) hcol).hasDerivAt
    rw [hasFDerivAt_detΩ_comp_apply] at this
    have hc0 : col 0 = Function.update u c (u'' c) := by
      funext c''; by_cases h : c'' = c
      · subst h; simp [col]
      · simp [col, Function.update_of_ne h]
    simpa [col', hc0] using this
  rw [h1.unique h2]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  by_cases h : c' = c
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    exact detΩ.map_update_zero _ _
  · rw [ite_eq_right h, ite_eq_right h]

end Det2

/-! ### `⟨Ġ_W, X⟩` and `⟨G_{UW}, X⟩` through columns -/

section GdotGmix

/-- `horD u` as a linear map of the horizontal vector. -/
def horDLin (u : V × ℝ) : V →ₗ[ℝ] V × ℝ where
  toFun := horD u
  map_add' X Y := by ext <;> simp [horD, rip_add_right]; ring
  map_smul' r X := horD_smul_right r u X

lemma sum_rip_eV_mul (ℓ : V →ₗ[ℝ] ℝ) (X : V) : ∑ a, rip X (eV a) * ℓ (eV a) = ℓ X := by
  conv_rhs => rw [← (eV (V := V)).sum_repr' X, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, rip_eq_real_inner, real_inner_comm]

variable (ch : C2Chart E S) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

lemma rip_gdot_eq (W : V × ℝ → V × ℝ) (y : E) (X : V) :
    rip (gdot ch b W y) X = -(detCol (colsD b ch.φ y) (horD (W (ch.φ y)) X) +
      ∑ k, detCol (Function.update (colsD b ch.φ y) k (fderiv ℝ (W ∘ ch.φ) y (b k)))
        (hor (ch.φ y) X)) := by
  set cols := colsD b ch.φ y
  set dW : Fin 𝔪 → V × ℝ := fun j => fderiv ℝ (W ∘ ch.φ) y (b j)
  have hF : ∀ a, fderiv ℝ detP (gA ch b a y) (gB ch W b a y) =
      detCol cols (horD (W (ch.φ y)) (eV a)) +
        ∑ k, detCol (Function.update cols k (dW k)) (hor (ch.φ y) (eV a)) := by
    intro a
    have h1 : gA ch b a y = cm (vecCons (hor (ch.φ y) (eV a)) cols) := rfl
    have h2 : gB ch W b a y = cm (vecCons (horD (W (ch.φ y)) (eV a)) dW) := rfl
    rw [h1, h2, fderiv_detP_cm, Fin.sum_univ_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, vecCons_update_zero, ← vecCons_update,
      ← detCol_eq_detΩ]
  set ℓ : V →ₗ[ℝ] ℝ := (detCol cols).comp (horDLin (W (ch.φ y))) +
    ∑ k, (detCol (Function.update cols k (dW k))).comp (horL (ch.φ y))
  have hℓ : ∀ X, ℓ X = detCol cols (horD (W (ch.φ y)) X) +
      ∑ k, detCol (Function.update cols k (fderiv ℝ (W ∘ ch.φ) y (b k))) (hor (ch.φ y) X) := by
    intro X; simp [ℓ, horDLin, horL, LinearMap.sum_apply, dW]
  rw [← hℓ X, gdot, rip_comm, rip_sum_right]
  simp only [rip_rsmul_right]
  rw [← sum_rip_eV_mul ℓ X, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hF a, hℓ (eV a)]
  ring

lemma rip_gmix_eq (U W : V × ℝ → V × ℝ) (y : E) (X : V) :
    rip (gmix ch b U W y) X = -(
      ∑ l, detCol (Function.update (colsD b ch.φ y) l (fderiv ℝ (U ∘ ch.φ) y (b l)))
        (horD (W (ch.φ y)) X) +
      ∑ k, detCol (Function.update (colsD b ch.φ y) k (fderiv ℝ (W ∘ ch.φ) y (b k)))
        (horD (U (ch.φ y)) X) +
      ∑ k, ∑ l, (if l = k then 0 else
        detCol (Function.update (Function.update (colsD b ch.φ y) k (fderiv ℝ (W ∘ ch.φ) y (b k)))
          l (fderiv ℝ (U ∘ ch.φ) y (b l))) (hor (ch.φ y) X))) := by
  set cols := colsD b ch.φ y
  set dU : Fin 𝔪 → V × ℝ := fun j => fderiv ℝ (U ∘ ch.φ) y (b j)
  set dW : Fin 𝔪 → V × ℝ := fun j => fderiv ℝ (W ∘ ch.φ) y (b j)
  have hF : ∀ a, fderiv ℝ (fderiv ℝ detP) (gA ch b a y) (gB ch U b a y) (gB ch W b a y) =
      ∑ l, detCol (Function.update cols l (dU l)) (horD (W (ch.φ y)) (eV a)) +
      ∑ k, detCol (Function.update cols k (dW k)) (horD (U (ch.φ y)) (eV a)) +
      ∑ k, ∑ l, (if l = k then 0 else
        detCol (Function.update (Function.update cols k (dW k)) l (dU l)) (hor (ch.φ y) (eV a))) := by
    intro a
    have h1 : gA ch b a y = cm (vecCons (hor (ch.φ y) (eV a)) cols) := rfl
    have h2 : gB ch U b a y = cm (vecCons (horD (U (ch.φ y)) (eV a)) dU) := rfl
    have h3 : gB ch W b a y = cm (vecCons (horD (W (ch.φ y)) (eV a)) dW) := rfl
    rw [h1, h2, h3, fderiv2_detP_cm, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ (f := fun c' => if c' = _ then _ else _), ite_eq_left rfl,
      Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, ite_false, zero_add, Fin.succ_inj]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, vecCons_update_zero, ← vecCons_update,
      ← detCol_eq_detΩ, Finset.sum_add_distrib]
    rw [ite_eq_left trivial, zero_add, add_assoc]
  set ℓ : V →ₗ[ℝ] ℝ := ∑ l, (detCol (Function.update cols l (dU l))).comp (horDLin (W (ch.φ y))) +
    ∑ k, (detCol (Function.update cols k (dW k))).comp (horDLin (U (ch.φ y))) +
    ∑ k, ∑ l, (if l = k then 0 else
      (detCol (Function.update (Function.update cols k (dW k)) l (dU l))).comp (horL (ch.φ y)))
  have hℓ : ∀ X, ℓ X =
      ∑ l, detCol (Function.update cols l (fderiv ℝ (U ∘ ch.φ) y (b l))) (horD (W (ch.φ y)) X) +
      ∑ k, detCol (Function.update cols k (fderiv ℝ (W ∘ ch.φ) y (b k))) (horD (U (ch.φ y)) X) +
      ∑ k, ∑ l, (if l = k then 0 else
        detCol (Function.update (Function.update cols k (fderiv ℝ (W ∘ ch.φ) y (b k)))
          l (fderiv ℝ (U ∘ ch.φ) y (b l))) (hor (ch.φ y) X)) := by
    intro X
    simp only [ℓ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, horDLin, horL,
      LinearMap.coe_mk, AddHom.coe_mk, dU, dW]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  rw [← hℓ X, gmix, rip_comm, rip_sum_right]
  simp only [rip_rsmul_right]
  rw [← sum_rip_eV_mul ℓ X, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hF a, hℓ (eV a)]
  ring

end GdotGmix

/-! ### Chart-level fields and restricted charts -/

section ChartLevel

/-- A chart-level field `g : E → V × ℝ` as an ambient field: `Wof ch g (φ y) = g y` on the chart domain
(when `φ` is injective there). -/
def Wof (ch : C2Chart E S) (g : E → V × ℝ) : V × ℝ → V × ℝ :=
  fun p => g (Function.invFunOn ch.φ ch.U p)

variable {ch : C2Chart E S}

lemma Wof_apply (hinj : InjOn ch.φ ch.U) (g : E → V × ℝ) {y : E} (hy : y ∈ ch.U) :
    Wof ch g (ch.φ y) = g y := by
  simp only [Wof]
  rw [hinj.leftInvOn_invFunOn hy]

lemma Wof_comp_eventually (hinj : InjOn ch.φ ch.U) (g : E → V × ℝ) {y : E} (hy : y ∈ ch.U) :
    (Wof ch g ∘ ch.φ) =ᶠ[𝓝 y] g := by
  filter_upwards [ch.isOpen.mem_nhds hy] with z hz using Wof_apply hinj g hz

lemma fderiv_Wof_comp (hinj : InjOn ch.φ ch.U) (g : E → V × ℝ) {y : E} (hy : y ∈ ch.U) :
    fderiv ℝ (Wof ch g ∘ ch.φ) y = fderiv ℝ g y :=
  (Wof_comp_eventually hinj g hy).fderiv_eq

lemma Wof_add (g g' : E → V × ℝ) : Wof ch (g + g') = Wof ch g + Wof ch g' := rfl

end ChartLevel

end PansuC2
