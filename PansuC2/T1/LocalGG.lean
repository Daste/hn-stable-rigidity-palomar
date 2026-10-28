/-
T1, step 3b: **local Gauss–Green theorem in a graph chart.**

For local graph data `L` at `p ∈ ∂Ω` and a `C¹` field `X` with compact support in the box
`Q = p + A(B_δ × (−η, η))`:
`∫_Ω div X dz dt = ∫_{B_δ} ε(y) det[X(φ y), ∂_1 φ, …, ∂_{2n} φ] d(b.addHaar)(y)`,
`ε` the orientation of the graph chart relative to `unitN ρ` (`LocalGraph.gaussGreen`).

Proof: change variables `x = p + A(y, s)` (`integral_eq_Aν`), so that `Ω ∩ Q` becomes
`{s < g(y)}` and `div X` becomes `tr DX̃`, `X̃ = A⁻¹ ∘ X ∘ (p + A ·)`; shift `s = g(y) + σ`; by the
chain rule `tr DX̃(y, g y + σ) = div_y [X̃_E(y, g y + σ)] + ∂_σ [X̃_t − dg_y(X̃_E)](y, g y + σ)`
(no second derivatives of `g`); the first term integrates to `0` over `E` for each `σ`
(`integral_divB_eq_zero_of_hasCompactSupport`), the second to its value at `σ = 0` over `σ < 0` (FTC), which is
`|ν_t|⁻¹ ε det[X(φ y), ∂φ]` (`orient_detCol_A`).
-/
module

public import PansuC2.T1.LocalGGPrelim

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix Function

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E}
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)} {p : StableRigidity.Heis n}

namespace LocalGraph

variable (L : LocalGraph b ρ O p)

/-- The affine coordinates `q ↦ A q` as a continuous linear equivalence. -/
def e : (E × ℝ) ≃L[ℝ] StableRigidity.Heis n := AνEquiv (b := b) L.ν L.ν2

@[simp] lemma e_apply (q : E × ℝ) : L.e q = Aν b L.ν q := rfl

/-- The box `B_δ × (−η, η)`. -/
def box : Set (E × ℝ) := Metric.ball (0 : E) L.δ ×ˢ Ioo (-L.η) L.η

lemma isOpen_box : IsOpen L.box := Metric.isOpen_ball.prod isOpen_Ioo

lemma mem_box {q : E × ℝ} : q ∈ L.box ↔ q.1 ∈ Metric.ball (0 : E) L.δ ∧ |q.2| < L.η := by
  rw [box, mem_prod, mem_Ioo, abs_lt]

/-- The box `Q = p + A(B_δ × (−η, η))` in `ℍⁿ`. -/
def Q : Set (StableRigidity.Heis n) := (fun q => p + L.e q) '' L.box

lemma Q_eq : L.Q = (fun x => L.e.symm (x - p)) ⁻¹' L.box := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    show L.e.symm (p + L.e q - p) ∈ L.box
    rw [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
    exact hq
  · intro hx
    refine ⟨L.e.symm (x - p), hx, ?_⟩
    show p + L.e (L.e.symm (x - p)) = x
    rw [ContinuousLinearEquiv.apply_symm_apply]; abel

lemma isOpen_Q : IsOpen L.Q := by
  rw [Q_eq]
  exact L.isOpen_box.preimage (L.e.symm.continuous.comp (continuous_id.sub continuous_const))

lemma mem_Q : p ∈ L.Q :=
  ⟨0, L.mem_box.mpr ⟨by simp [L.δpos], by simp [L.ηpos]⟩, by simp⟩

/-- The field in the coordinates `(y, s)`: `X̃ = A⁻¹ ∘ X ∘ (p + A ·)`. -/
def Xt (X : StableRigidity.Heis n → StableRigidity.Heis n) (q : E × ℝ) : E × ℝ :=
  L.e.symm (X (p + L.e q))

variable {L} {X : StableRigidity.Heis n → StableRigidity.Heis n}

lemma contDiff_Xt (hX : ContDiff ℝ 1 X) : ContDiff ℝ 1 (L.Xt X) :=
  L.e.symm.contDiff.comp (hX.comp (contDiff_const.add L.e.contDiff))

lemma tsupport_Xt (hXQ : tsupport X ⊆ L.Q) : tsupport (L.Xt X) ⊆ L.box := by
  intro q hq
  have h1 : tsupport (L.Xt X) ⊆ (fun q => p + L.e q) ⁻¹' tsupport X := by
    have h2 := tsupport_comp_subset_preimage X (f := fun q => p + L.e q)
      (continuous_const.add L.e.continuous)
    exact (tsupport_comp_subset (g := L.e.symm) (map_zero _) _).trans h2
  obtain ⟨q', hq', heq⟩ := hXQ (h1 hq)
  have : q' = q := L.e.injective (add_left_cancel heq)
  rw [← this]; exact hq'

lemma hasCompactSupport_Xt (hXc : HasCompactSupport X) : HasCompactSupport (L.Xt X) := by
  refine HasCompactSupport.intro (K := (fun x => L.e.symm (x - p)) '' tsupport X)
    (hXc.isCompact.image (L.e.symm.continuous.comp (continuous_id.sub continuous_const)))
    fun q hq => ?_
  by_contra h
  apply hq
  refine ⟨p + L.e q, subset_tsupport _ ?_, ?_⟩
  · intro h0; apply h
    show L.e.symm (X (p + L.e q)) = 0
    rw [h0, map_zero]
  · show L.e.symm (p + L.e q - p) = q
    rw [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]

lemma fderiv_Xt_eq_zero {q : E × ℝ} (hq : q ∉ tsupport (L.Xt X)) : fderiv ℝ (L.Xt X) q = 0 := by
  have : L.Xt X =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hq] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  rw [this.fderiv_eq]
  exact fderiv_const_apply 0

/-! ### Extension by zero off the chart ball -/

open Classical in
variable (L) in
/-- Extension by `0` of a function on `B_δ × ℝ`. -/
def ext0 {W : Type*} [Zero W] (F : E → ℝ → W) (q : E × ℝ) : W :=
  if q.1 ∈ Metric.ball (0 : E) L.δ then F q.1 q.2 else 0

lemma continuous_ext0 {W : Type*} [TopologicalSpace W] [Zero W] {F : E → ℝ → W}
    (hF : ContinuousOn (uncurry F) (Metric.ball (0 : E) L.δ ×ˢ univ)) {P : Set E}
    (hP : IsClosed P) (hPb : P ⊆ Metric.ball (0 : E) L.δ)
    (h0 : ∀ y ∈ Metric.ball (0 : E) L.δ, y ∉ P → ∀ σ, F y σ = 0) :
    Continuous (L.ext0 F) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q.1 ∈ Metric.ball (0 : E) L.δ
  · have hmem : Metric.ball (0 : E) L.δ ×ˢ univ ∈ 𝓝 q :=
      (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩
    refine ((hF.continuousAt hmem).congr ?_)
    filter_upwards [hmem] with q' hq'
    simp only [ext0, ite_eq_left hq'.1]
    rfl
  · have hqP : q.1 ∉ P := fun h => hq (hPb h)
    have hmem : Pᶜ ×ˢ univ ∈ 𝓝 q := (hP.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hqP, mem_univ _⟩
    refine (continuousAt_const (y := (0 : W))).congr ?_
    filter_upwards [hmem] with q' hq'
    unfold ext0
    split_ifs with h
    · exact (h0 q'.1 h hq'.1 q'.2).symm
    · rfl

lemma ext0_eq_zero_of {W : Type*} [Zero W] {F : E → ℝ → W} {q : E × ℝ}
    (h : q.1 ∉ Metric.ball (0 : E) L.δ) : L.ext0 F q = 0 := by
  simp [ext0, h]

end LocalGraph

end PansuC2
