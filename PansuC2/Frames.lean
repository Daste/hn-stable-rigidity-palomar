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

/-! ### Model values of `H₀` and `|𝔖|²` -/

section Model
open Heis

variable {ζ : V}

end Model

end PansuC2
