/-
Orthonormal frames of the horizontal tangent space `𝒟 ∩ T_xΣ = ν_H^⊥` (the normal data (tilt, horizontal normal)), traces and
Hilbert–Schmidt norms over such frames (the centre differential), and the dimension count
`dim(𝒟 ∩ TΣ) = 2n − 1`. Then the model values `H₀ = 2n` (CKL-RIG Proposition 2.1) and `|𝔖|² = 2n+2`
(CKL-RIG §4.1, CKL-JS (3.4)).
-/
module

public import PansuC2.ModelShape

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma rip_sum_right {ι : Type*} (s : Finset ι) (x : V) (f : ι → V) :
    rip x (∑ i ∈ s, f i) = ∑ i ∈ s, rip x (f i) := by
  simp [rip, inner_sum, Complex.re_sum]

lemma rip_sum_left {ι : Type*} (s : Finset ι) (x : V) (f : ι → V) :
    rip (∑ i ∈ s, f i) x = ∑ i ∈ s, rip (f i) x := by
  rw [rip_comm, rip_sum_right]; simp [rip_comm]

/-- An orthonormal frame `(E_a)_{a<m}` of `ν^⊥` (w.r.t. `⟨·,·⟩ = Re⟪·,·⟫`), complete in `ν^⊥`. -/
structure HFrame (ν : V) (m : ℕ) where
  E : Fin m → V
  orth : ∀ a b, rip (E a) (E b) = if a = b then 1 else 0
  perp : ∀ a, rip (E a) ν = 0
  complete : ∀ v, rip v ν = 0 → v = ∑ a, rip v (E a) • E a

namespace HFrame

variable {ν : V} {m : ℕ} (F : HFrame ν m)

/-- Expansion of a pairing in the frame: for `w ⊥ ν`, `⟨x,w⟩ = Σ_a ⟨x,E_a⟩⟨E_a,w⟩`. -/
lemma rip_expand (x : V) {w : V} (hw : rip w ν = 0) :
    rip x w = ∑ a, rip x (F.E a) * rip (F.E a) w := by
  conv_lhs => rw [F.complete w hw]
  rw [rip_sum_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rip_rsmul_right, rip_comm (F.E a) w]; ring

/-- Parseval. -/
lemma parseval {w : V} (hw : rip w ν = 0) : ∑ a, rip w (F.E a) ^ 2 = ‖w‖ ^ 2 := by
  rw [← rip_self, F.rip_expand w hw]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rip_comm (F.E a) w]; ring

/-- Trace of a (real-linear) operator over the frame. -/
def tr (S : V → V) : ℝ := ∑ a, rip (S (F.E a)) (F.E a)

/-- Squared Hilbert–Schmidt norm over the frame: `|S|² = Σ_a |S E_a|²` (the centre differential). -/
def hs (S : V → V) : ℝ := ∑ a, ‖S (F.E a)‖ ^ 2

lemma tr_id : F.tr id = m := by
  simp [tr, rip_self, F.orth, ← rip_self]

/-- `tr(Id + Z ⊗ Z) = m + 1` for a unit `Z ⊥ ν`. -/
lemma tr_model {Z : V} (hZ : rip Z ν = 0) (hZ1 : ‖Z‖ = 1) :
    F.tr (fun X => X + rip X Z • Z) = m + 1 := by
  have h := F.parseval hZ
  rw [hZ1, one_pow] at h
  simp only [tr, rip_add_left, rip_rsmul_left, Finset.sum_add_distrib]
  have h1 : ∑ a, rip (F.E a) (F.E a) = m := by simp [F.orth]
  have h2 : ∑ a, rip (F.E a) Z * rip Z (F.E a) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl fun a _ => ?_; rw [rip_comm (F.E a)]; ring
  rw [h1, h2]

/-- `|Id + Z ⊗ Z|² = m + 3` for a unit `Z ⊥ ν`. -/
lemma hs_model {Z : V} (hZ : rip Z ν = 0) (hZ1 : ‖Z‖ = 1) :
    F.hs (fun X => X + rip X Z • Z) = m + 3 := by
  have h := F.parseval hZ
  rw [hZ1, one_pow] at h
  simp only [hs]
  have : ∀ a, ‖F.E a + rip (F.E a) Z • Z‖ ^ 2 = 1 + 3 * rip Z (F.E a) ^ 2 := by
    intro a
    rw [norm_sq_add, rip_rsmul_right, norm_smul, mul_pow, hZ1, Real.norm_eq_abs, sq_abs,
      ← rip_self, F.orth]
    simp [rip_comm Z] <;> ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h]
  simp <;> ring

include F in
/-- The dimension count `dim_ℝ(ν^⊥) = 2n − 1`: a complete orthonormal frame of `ν^⊥` has
`m + 1 = 2 dim_ℂ V` elements. -/
theorem card_eq [FiniteDimensional ℂ V] (hν : ‖ν‖ = 1) : m + 1 = 2 * Module.finrank ℂ V := by
  rw [← finrank_real_of_complex]
  -- the family `(E_0, …, E_{m-1}, ν)`
  let f : Fin (m + 1) → V := Fin.lastCases ν F.E
  have hf_last : f (Fin.last m) = ν := by simp [f]
  have hf_cast : ∀ a : Fin m, f a.castSucc = F.E a := by simp [f]
  have orth : ∀ i j, rip (f i) (f j) = if i = j then 1 else 0 := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [hf_last, rip_self, hν]
      | cast b =>
        rw [hf_last, hf_cast, rip_comm, F.perp]
        simp [Fin.ext_iff, Fin.val_last, b.isLt.ne']
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        rw [hf_last, hf_cast, F.perp]
        simp [Fin.ext_iff, Fin.val_last, a.isLt.ne]
      | cast b =>
        rw [hf_cast, hf_cast, F.orth]
        simp [Fin.castSucc_inj]
  have li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun v => rip v (f i)) hg
    simp only [rip_sum_left, rip_rsmul_left, orth, rip_zero_left] at this
    simpa using this
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro v _
    have hv : rip (v - rip v ν • ν) ν = 0 := by
      rw [rip_sub_left, rip_rsmul_left, rip_self, hν]; ring
    have e := F.complete _ hv
    have : v = rip v ν • ν + ∑ a, rip (v - rip v ν • ν) (F.E a) • F.E a := by
      rw [← e]; abel
    rw [this]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, hf_last⟩))
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.castSucc, hf_cast a⟩))
  have := Module.finrank_eq_card_basis (Module.Basis.mk li sp)
  simpa using this.symm

end HFrame

/-- Non-vacuity: a frame of `1^⊥` in `ℂ` (`n = 1`). -/
def frameC : HFrame (1 : ℂ) 1 where
  E := fun _ => I
  orth := by intro a b; simp [Subsingleton.elim a b, rip_self]
  perp := by intro a; simp [rip]
  complete := by
    intro v hv
    simp only [rip] at hv ⊢
    simp at hv
    simp only [Finset.univ_unique, Finset.sum_singleton]
    apply Complex.ext <;> simp [hv]

/-! ### Model values of `H₀` and `|𝔖|²` -/

section Model
open Heis

variable {ζ : V}

/-- Every `X ∈ 𝒟 ∩ T𝒮 = ν_H^⊥` at `ι(u,ζ)` is a chart vector `(a,w)` with `⟪ζ,w⟫ = 0`. -/
lemma chart_surj (hζ : ‖ζ‖ = 1) {u : ℝ} (hu : |u| < Real.pi / 2) {X : V}
    (hX : rip X (nuH u ζ) = 0) :
    ∃ a w, inner ℂ ζ w = 0 ∧ (Xc u a ζ w).1 = X := by
  have hc : (Real.cos u : ℂ) * eJ (-u) ≠ 0 := by
    intro h0; have := congrArg norm h0
    rw [norm_chart_coeff, norm_zero, abs_eq_zero] at this
    exact (cos_pos_of_abs_lt hu).ne' this
  set a := -rip X (Zm u ζ)
  refine ⟨a, ((Real.cos u : ℂ) * eJ (-u))⁻¹ • (X + (a : ℂ) • Zm u ζ), ?_, ?_⟩
  · rw [inner_smul_right]
    apply mul_eq_zero_of_right
    -- `X + aZ ⊥_ℂ ν_H`, and `ν_H = e^{-2iu} ζ`
    have h1 : rip (X + (a : ℂ) • Zm u ζ) (Zm u ζ) = 0 := by
      rw [rip_add_left, rip_real_smul_left, rip_self, norm_Zm hζ]; simp [a]
    have h2 : rip (X + (a : ℂ) • Zm u ζ) (nuH u ζ) = 0 := by
      rw [rip_add_left, rip_real_smul_left, hX, Zm, rip_I_left, rip_comm]
      rw [rip_I_self]; simp
    have hre : (inner ℂ (nuH u ζ) (X + (a : ℂ) • Zm u ζ)).re = 0 := by
      rw [← h2, rip_comm]; rfl
    have key : ∀ y : V, rip (Zm u ζ) y = (inner ℂ (nuH u ζ) y).im := by
      intro y; simp [rip, Zm, inner_smul_left]
    have him : (inner ℂ (nuH u ζ) (X + (a : ℂ) • Zm u ζ)).im = 0 := by
      rw [← key, rip_comm]; exact h1
    have h3 : inner ℂ (nuH u ζ) (X + (a : ℂ) • Zm u ζ) = 0 := Complex.ext hre him
    simp only [nuH, inner_smul_left] at h3
    rcases mul_eq_zero.mp h3 with h | h
    · exfalso; have := congrArg norm h; simp [norm_eJ] at this
    · exact h
  · rw [Xc_fst, smul_smul, mul_inv_cancel₀ hc, one_smul]
    simp [a]

/-- CKL-RIG Proposition 2.1: `H₀ = tr 𝔖 = 2n` on `𝒮`, and `|𝔖|² = 2n + 2` (CKL-RIG §4.1, before CKL-JS (3.4)). Here `𝔖` is
`Id + Z⊗Z` by `shapeForm_model`; the frame is any orthonormal frame of `𝒟 ∩ T𝒮`. -/
theorem H0_model [FiniteDimensional ℂ V] (hζ : ‖ζ‖ = 1) (u : ℝ) {m : ℕ}
    (F : HFrame (nuH u ζ) m) :
    F.tr (fun X => X + rip X (Zm u ζ) • Zm u ζ) = 2 * Module.finrank ℂ V ∧
    F.hs (fun X => X + rip X (Zm u ζ) • Zm u ζ) = 2 * Module.finrank ℂ V + 2 := by
  have hZ : rip (Zm u ζ) (nuH u ζ) = 0 := by rw [Zm, rip_I_self]
  have hc := F.card_eq (norm_nuH hζ u)
  have hc' : (m : ℝ) + 1 = 2 * (Module.finrank ℂ V : ℝ) := by exact_mod_cast hc
  rw [F.tr_model hZ (norm_Zm hζ u), F.hs_model hZ (norm_Zm hζ u)]
  constructor <;> linarith

/-- The trace in `H0_model` is the trace of the shape operator as defined in the normal data (tilt, horizontal normal) (before the horizontal shape operator of a level set): on the
model, for frame vectors given by chart directions, the symmetrized `∇^𝒟 ν_H` is `Id + Z⊗Z`. -/
theorem H0_model_shapeForm [FiniteDimensional ℂ V] (hζ : ‖ζ‖ = 1) {u : ℝ}
    (hu : |u| < Real.pi / 2) {m : ℕ} (F : HFrame (nuH u ζ) m) (a : Fin m → ℝ) (w : Fin m → V)
    (hw : ∀ i, inner ℂ ζ (w i) = 0) (hE : ∀ i, (Xc u (a i) ζ (w i)).1 = F.E i) :
    ∑ i, (rip (Dnu u (a i) ζ (w i)) (F.E i) + rip (Dnu u (a i) ζ (w i)) (F.E i)) / 2 =
      2 * Module.finrank ℂ V := by
  rw [← (H0_model hζ u F).1]
  simp only [HFrame.tr]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := shapeForm_model hζ hu (hw i) (hw i) (a := a i) (b := a i)
  rw [hE i] at this
  rw [this, rip_add_left, rip_rsmul_left, rip_comm (Zm u ζ)]

end Model

end PansuC2
