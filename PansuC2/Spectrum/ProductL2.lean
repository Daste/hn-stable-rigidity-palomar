/-
T6 step S3 of `PLAN.md`, part 1: **Hilbert bases of `L²` of a product measure** (measure theory
only).

For σ-finite `ν₁` on `α`, `ν₂` on `β`, a Hilbert basis `e` of `L²(ν₂)` indexed by a countable `Q`
and, for each `q`, a Hilbert basis `f q` of `L²(ν₁)` (it may depend on `q`), the functions
`(x, y) ↦ f_{q,k}(x) e_q(y)` form a Hilbert basis of `L²(ν₁ ⊗ ν₂)` (`prodHilbertBasis`,
`coeFn_prodHilbertBasis`).

* Orthonormality: `⟪f ⊗ g, f' ⊗ g'⟫ = ⟪f, f'⟫ ⟪g, g'⟫` (`inner_prodFun`, Fubini).
* Completeness (`eq_zero_of_inner_prodVec`): if `F ⊥ f_{q,k} ⊗ e_q` for all `(q, k)`, then for a.e.
  `x` the slice `F(x, ·)` is in `L²(ν₂)`, `g_q(x) = ⟪e_q, F(x, ·)⟫` is in `L²(ν₁)`
  (`|g_q|² ≤ ‖F(x, ·)‖²`, Tonelli) and orthogonal to every `f_{q,k}` (Fubini), so `g_q = 0` a.e.;
  `Q` is countable, so `F(x, ·) = 0` for a.e. `x`, and `‖F‖² = ∫ ‖F(x, ·)‖² dν₁(x) = 0`.
-/
module

public import Mathlib

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section

namespace PansuC2.Spectrum

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν₁ : Measure α} {ν₂ : Measure β}
  [SigmaFinite ν₁] [SigmaFinite ν₂]

lemma real_inner_apply (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by simp [mul_comm]

omit [SigmaFinite ν₁] in
/-- `f ⊗ g ∈ L²(ν₁ ⊗ ν₂)` for `f ∈ L²(ν₁)`, `g ∈ L²(ν₂)`. -/
theorem memLp_prod_mul {f : α → ℝ} {g : β → ℝ} (hf : MemLp f 2 ν₁) (hg : MemLp g 2 ν₂) :
    MemLp (fun p : α × β => f p.1 * g p.2) 2 (ν₁.prod ν₂) := by
  have hm : AEStronglyMeasurable (fun p : α × β => f p.1 * g p.2) (ν₁.prod ν₂) :=
    hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq hm]
  have := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).mul_prod ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg)
  simpa [mul_pow] using this

/-- `f ⊗ g` as an element of `L²(ν₁ ⊗ ν₂)`. -/
def prodFun (f : Lp ℝ 2 ν₁) (g : Lp ℝ 2 ν₂) : Lp ℝ 2 (ν₁.prod ν₂) :=
  (memLp_prod_mul (Lp.memLp f) (Lp.memLp g)).toLp _

omit [SigmaFinite ν₁] in
lemma coeFn_prodFun (f : Lp ℝ 2 ν₁) (g : Lp ℝ 2 ν₂) :
    prodFun f g =ᵐ[ν₁.prod ν₂] fun p => f p.1 * g p.2 :=
  MemLp.coeFn_toLp _

theorem inner_prodFun (f f' : Lp ℝ 2 ν₁) (g g' : Lp ℝ 2 ν₂) :
    ⟪prodFun f g, prodFun f' g'⟫_ℝ = ⟪f, f'⟫_ℝ * ⟪g, g'⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  calc _ = ∫ p : α × β, (f p.1 * f' p.1) * (g p.2 * g' p.2) ∂ν₁.prod ν₂ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_prodFun f g, coeFn_prodFun f' g'] with p h1 h2
        rw [h1, h2, real_inner_apply]; ring
    _ = _ := by
        rw [integral_prod_mul (fun x => f x * f' x) (fun y => g y * g' y)]
        simp only [real_inner_apply]


variable {Q : Type*} (e : HilbertBasis Q ℝ (Lp ℝ 2 ν₂))
  (f : Q → HilbertBasis ℕ ℝ (Lp ℝ 2 ν₁))

/-- The product family `(q, k) ↦ f_q,k ⊗ e_q`. -/
def prodVec (qk : Q × ℕ) : Lp ℝ 2 (ν₁.prod ν₂) := prodFun (f qk.1 qk.2) (e qk.1)

theorem orthonormal_prodVec : Orthonormal ℝ (prodVec e f) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨q, k⟩ ⟨q', k'⟩
  simp only [prodVec, inner_prodFun]
  by_cases hq : q = q'
  · subst hq
    rw [orthonormal_iff_ite.1 e.orthonormal, orthonormal_iff_ite.1 (f q).orthonormal]
    simp
  · have hqk : ¬(q, k) = (q', k') := fun h => hq (congrArg Prod.fst h)
    rw [orthonormal_iff_ite.1 e.orthonormal q q']
    simp [hq, hqk]

/-- **Completeness**: a function orthogonal to all `f_q,k ⊗ e_q` vanishes. -/
theorem eq_zero_of_inner_prodVec [Countable Q] (F : Lp ℝ 2 (ν₁.prod ν₂))
    (hF : ∀ qk, ⟪prodVec e f qk, F⟫_ℝ = 0) : F = 0 := by
  set F₀ : α × β → ℝ := (F : α × β → ℝ) with hF₀
  have hFm : AEStronglyMeasurable F₀ (ν₁.prod ν₂) := Lp.aestronglyMeasurable F
  have hF2 : Integrable (fun p => F₀ p ^ 2) (ν₁.prod ν₂) :=
    (memLp_two_iff_integrable_sq hFm).1 (Lp.memLp F)
  -- slices
  have hsl : ∀ᵐ x ∂ν₁, MemLp (fun y => F₀ (x, y)) 2 ν₂ := by
    filter_upwards [hF2.prod_right_ae, hFm.prodMk_left] with x h1 h2
    exact (memLp_two_iff_integrable_sq h2).2 h1
  set Φ : α → ℝ := fun x => ∫ y, F₀ (x, y) ^ 2 ∂ν₂
  have hΦ : Integrable Φ ν₁ := hF2.integral_prod_left
  set g : Q → α → ℝ := fun q x => ∫ y, F₀ (x, y) * e q y ∂ν₂
  -- `g q x = ⟪e q, F(x, ·)⟫` and `‖F(x, ·)‖² = Φ x`
  have hslice : ∀ᵐ x ∂ν₁, ∃ S : Lp ℝ 2 ν₂, (S =ᵐ[ν₂] fun y => F₀ (x, y)) ∧
      (∀ q, ⟪e q, S⟫_ℝ = g q x) ∧ ‖S‖ ^ 2 = Φ x := by
    filter_upwards [hsl] with x hx
    refine ⟨hx.toLp _, hx.coeFn_toLp, fun q => ?_, ?_⟩
    · rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hx.coeFn_toLp] with y hy
      rw [hy, real_inner_apply, mul_comm]
    · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hx.coeFn_toLp] with y hy
      rw [hy, real_inner_apply, sq]
  -- `g q ∈ L²(ν₁)`
  have hgm : ∀ q, AEStronglyMeasurable (g q) ν₁ := fun q =>
    (hFm.mul (Lp.aestronglyMeasurable (e q)).comp_snd).integral_prod_right'
  have hgL : ∀ q, MemLp (g q) 2 ν₁ := by
    intro q
    rw [memLp_two_iff_integrable_sq (hgm q)]
    refine hΦ.mono' ((hgm q).pow 2) ?_
    filter_upwards [hslice] with x hx
    obtain ⟨S, -, hS, hN⟩ := hx
    rw [← hS q, Real.norm_eq_abs, abs_pow, ← hN]
    have h1 := abs_real_inner_le_norm (e q) S
    rw [e.orthonormal.1 q, one_mul] at h1
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  -- `⟪f q k, g q⟫ = ⟪f q k ⊗ e q, F⟫ = 0`
  have hgk : ∀ q k, ∫ x, f q k x * g q x ∂ν₁ = 0 := by
    intro q k
    have hint : Integrable (fun p : α × β => F₀ p * (f q k p.1 * e q p.2)) (ν₁.prod ν₂) := by
      refine (L2.integrable_inner (𝕜 := ℝ) (prodVec e f (q, k)) F).congr ?_
      filter_upwards [coeFn_prodFun (f q k) (e q)] with p hp
      simp only [prodVec]
      rw [hp, real_inner_apply, mul_comm]
    have h := hF (q, k)
    rw [L2.inner_def] at h
    have h2 : ∫ p, F₀ p * (f q k p.1 * e q p.2) ∂(ν₁.prod ν₂) = 0 := by
      rw [← h]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_prodFun (f q k) (e q)] with p hp
      simp only [prodVec]
      rw [hp, real_inner_apply, mul_comm]
    rw [integral_prod _ hint] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [g]
    rw [← integral_const_mul]
    congr 1; funext y; ring
  have hg0 : ∀ q, g q =ᵐ[ν₁] 0 := by
    intro q
    set G := (hgL q).toLp (g q)
    have hrep : (f q).repr G = 0 := by
      ext k
      rw [HilbertBasis.repr_apply_apply, L2.inner_def]
      refine (Eq.trans ?_ (hgk q k)).trans rfl
      refine integral_congr_ae ?_
      filter_upwards [(hgL q).coeFn_toLp] with x hx
      rw [hx, real_inner_apply]
    have hG : G = 0 := (f q).repr.injective (hrep.trans (map_zero _).symm)
    have := (hgL q).coeFn_toLp
    rw [show (hgL q).toLp (g q) = G from rfl, hG] at this
    exact this.symm.trans (Lp.coeFn_zero ℝ 2 ν₁)
  have hall : ∀ᵐ x ∂ν₁, ∀ q, g q x = 0 := by
    rw [ae_all_iff]; intro q; exact hg0 q
  have hΦ0 : Φ =ᵐ[ν₁] 0 := by
    filter_upwards [hslice, hall] with x hS' hx
    obtain ⟨S, -, hS, hN⟩ := hS'
    have hrep : e.repr S = 0 := by
      ext q
      rw [HilbertBasis.repr_apply_apply, hS q, hx q]
      rfl
    have : S = 0 := e.repr.injective (hrep.trans (map_zero _).symm)
    rw [← hN, this, norm_zero]
    simp
  have hnorm : ‖F‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ p, ⟪F p, F p⟫_ℝ ∂(ν₁.prod ν₂) = ∫ p, F₀ p ^ 2 ∂(ν₁.prod ν₂) := by
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          simp only [real_inner_apply, hF₀, sq]
      _ = ∫ x, Φ x ∂ν₁ := integral_prod _ hF2
      _ = 0 := by rw [integral_congr_ae hΦ0]; simp
  exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hnorm)

/-- **The product Hilbert basis** `(q, k) ↦ f_{q,k} ⊗ e_q` of `L²(ν₁ ⊗ ν₂)`. -/
def prodHilbertBasis [Countable Q] : HilbertBasis (Q × ℕ) ℝ (Lp ℝ 2 (ν₁.prod ν₂)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_prodVec e f) (by
    rw [Submodule.eq_bot_iff]
    intro F hF
    exact eq_zero_of_inner_prodVec e f F fun qk =>
      (Submodule.mem_orthogonal _ _).1 hF _ (Submodule.subset_span ⟨qk, rfl⟩))

theorem prodHilbertBasis_apply [Countable Q] (qk : Q × ℕ) : prodHilbertBasis e f qk = prodVec e f qk := by
  simp [prodHilbertBasis]

theorem coeFn_prodHilbertBasis [Countable Q] (qk : Q × ℕ) :
    prodHilbertBasis e f qk =ᵐ[ν₁.prod ν₂] fun p => f qk.1 qk.2 p.1 * e qk.1 p.2 := by
  rw [prodHilbertBasis_apply]
  exact coeFn_prodFun _ _

end PansuC2.Spectrum
