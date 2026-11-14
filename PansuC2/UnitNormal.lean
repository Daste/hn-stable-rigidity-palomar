/-
Setting of CKL-RIG Proposition 2.2: the unit normal `IsUnitNormal` of a hypersurface given by an atlas of
`C²` charts, the points `Heis.ofProd`, and the centre `cenC` and tilt `tiltC` along a chart with their
differentiability.
-/
module

public import PansuC2.HorizontalConstancyC1
public import PansuC2.Regularity

@[expose] public section

open Complex Filter Topology Set

noncomputable section

namespace PansuC2

open Heis

/-- A point of `V × ℝ` as a point of `ℍⁿ`. -/
def Heis.ofProd {V : Type*} (p : V × ℝ) : Heis V := ⟨p.1, p.2⟩

@[simp] lemma Heis.toProd_ofProd {V : Type*} (p : V × ℝ) : toProd (Heis.ofProd p) = p := rfl
@[simp] lemma Heis.ofProd_toProd {V : Type*} (q : Heis V) : Heis.ofProd (toProd q) = q := rfl
@[simp] lemma Heis.ofProd_z {V : Type*} (p : V × ℝ) : (Heis.ofProd p).z = p.1 := rfl
@[simp] lemma Heis.ofProd_t {V : Type*} (p : V × ℝ) : (Heis.ofProd p).t = p.2 := rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `N` is a unit normal of the hypersurface `S` with atlas `c`: at every point of `S` it is a unit
vector in frame coordinates (`|N_H|² + N_T² = 1`), it is `g₁`-orthogonal to every tangent vector
`dφ_y v` of every chart, and it is `C¹` along every chart (the unit normal of a `C²` hypersurface is
`C¹`; see the README for this choice). -/
structure IsUnitNormal (S : Set (V × ℝ)) {ι : Type*} (c : ι → C2Chart E S) (N : V × ℝ → V × ℝ) :
    Prop where
  unit : ∀ p ∈ S, ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1
  normal : ∀ i, ∀ y ∈ (c i).U, ∀ v,
    g1pair (Heis.ofProd ((c i).φ y)) (N ((c i).φ y)) (fderiv ℝ (c i).φ y v) = 0
  contDiff : ∀ i, ContDiffOn ℝ 1 (N ∘ (c i).φ) (c i).U

/-! ### The centre along a chart -/

section Chart

variable {S : Set (V × ℝ)} (ch : C2Chart E S) (N : V × ℝ → V × ℝ)

/-- The centre `𝒞 = (z₀, t₀)` along the chart, `y ↦ 𝒞(φ(y))`. -/
def cenC (y : E) : Heis V := Cen (Heis.ofProd (ch.φ y)) (N (ch.φ y))

/-- The tilt along the chart, `y ↦ u(φ(y)) = arcsin N_T`. -/
def tiltC (y : E) : ℝ := tiltOf (N (ch.φ y))

variable {ch N}

lemma cenC_eq (hunit : ∀ p ∈ S, ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1) {y : E} (hy : y ∈ ch.U) :
    toProd (cenC ch N y) = CenExt (ch.φ y) (N (ch.φ y)) := by
  rw [cenC, Cen_eq_CenExt _ (hunit _ (ch.mapsTo hy))]; rfl

/-- the properties of the reconstructed centre along a chart: `y ↦ 𝒞(φ(y))` agrees on `U` with the `C¹` map
`y ↦ CenExt(φ(y), N(φ(y)))`. -/
lemma contDiffOn_cenExt (hC : ContDiffOn ℝ 1 (N ∘ ch.φ) ch.U) :
    ContDiffOn ℝ 1 (fun y => CenExt (ch.φ y) (N (ch.φ y))) ch.U :=
  contDiff_CenExt.comp_contDiffOn ((ch.contDiff.of_le (by norm_num)).prodMk hC)

lemma cenC_eventuallyEq (hunit : ∀ p ∈ S, ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1) {y : E} (hy : y ∈ ch.U) :
    (fun y => toProd (cenC ch N y)) =ᶠ[𝓝 y] (fun y => CenExt (ch.φ y) (N (ch.φ y))) := by
  filter_upwards [ch.isOpen.mem_nhds hy] with y' hy' using cenC_eq hunit hy'

lemma differentiableAt_cenC_z (hunit : ∀ p ∈ S, ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1)
    (hC : ContDiffOn ℝ 1 (N ∘ ch.φ) ch.U) {y : E} (hy : y ∈ ch.U) :
    DifferentiableAt ℝ (fun y => (cenC ch N y).z) y := by
  have h : DifferentiableAt ℝ (fun y => CenExt (ch.φ y) (N (ch.φ y))) y :=
    ((contDiffOn_cenExt hC).contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  refine (h.fst).congr_of_eventuallyEq ?_
  filter_upwards [cenC_eventuallyEq hunit hy] with y' hy'
  rw [← hy']; rfl

lemma differentiableAt_cenC_t (hunit : ∀ p ∈ S, ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1)
    (hC : ContDiffOn ℝ 1 (N ∘ ch.φ) ch.U) {y : E} (hy : y ∈ ch.U) :
    DifferentiableAt ℝ (fun y => (cenC ch N y).t) y := by
  have h : DifferentiableAt ℝ (fun y => CenExt (ch.φ y) (N (ch.φ y))) y :=
    ((contDiffOn_cenExt hC).contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  refine (h.snd).congr_of_eventuallyEq ?_
  filter_upwards [cenC_eventuallyEq hunit hy] with y' hy'
  rw [← hy']; rfl

lemma hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {y : E}
    (hf : DifferentiableAt ℝ f y) (v : E) :
    HasDerivAt (fun s : ℝ => f (y + s • v)) (fderiv ℝ f y v) 0 := by
  have hl : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hf' : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (0 : ℝ) hl

lemma hasDerivAt_fst' {f : ℝ → V × ℝ} {f' : V × ℝ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun s => (f s).1) f'.1 s :=
  (ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt.comp_hasDerivAt s h

lemma hasDerivAt_snd' {f : ℝ → V × ℝ} {f' : V × ℝ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun s => (f s).2) f'.2 s :=
  (ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.comp_hasDerivAt s h

omit [InnerProductSpace ℂ V] in
lemma abs_snd_lt_one {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) : |N.2| < 1 := by
  have : 0 < ‖N.1‖ := norm_pos_iff.mpr h0
  rw [abs_lt]; constructor <;> nlinarith
