/-
CKL-RIG Proposition 2.2 (§"Zero centre energy characterizes Pansu surfaces when n ≥ 2").

Modelling (as in `HorizontalConstancyC1.lean`): a compact connected embedded `C²` hypersurface without
boundary is a compact connected set `S ⊆ V × ℝ` covered by an atlas `c : ι → C2Chart E S`
(`dim E = 2n`). The unit normal `N` is a map `V × ℝ → V × ℝ` (frame coordinates `(N_H, N_T)`) which is
a unit vector at the points of `S`, `g₁`-orthogonal to `dφ_y(E)` in every chart, and `C¹` along every
chart (`IsUnitNormal`).
-/
module

public import PansuC2.HorizontalConstancyC1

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

/-- The tilt along the chart is differentiable at noncharacteristic points (`N_H ≠ 0`). -/
lemma differentiableAt_tiltC (hunit : ∀ p ∈ S, ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1)
    (hC : ContDiffOn ℝ 1 (N ∘ ch.φ) ch.U) {y : E} (hy : y ∈ ch.U) (h0 : (N (ch.φ y)).1 ≠ 0) :
    DifferentiableAt ℝ (tiltC ch N) y := by
  have hN : DifferentiableAt ℝ (N ∘ ch.φ) y :=
    (hC.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hs := abs_lt.mp (abs_snd_lt_one (hunit _ (ch.mapsTo hy)) h0)
  exact (Real.differentiableAt_arcsin.mpr ⟨by linarith, by linarith⟩).comp y hN.snd

/-- On a chart: `t₀ = t + ⟨Jz₀, z⟩ − t_𝒫(u)` (the coordinate formula for the reconstructed centre with `½(arcsin N_T + N_T|N_H|) = t_𝒫(u)`). -/
lemma cenC_t_eq (hunit : ∀ p ∈ S, ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1) {y : E} (hy : y ∈ ch.U) :
    (cenC ch N y).t = (ch.φ y).2 + rip (I • (cenC ch N y).z) (ch.φ y).1 - tP (tiltC ch N y) := by
  have hu := hunit _ (ch.mapsTo hy)
  have hs : Real.sin (tiltOf (N (ch.φ y))) = (N (ch.φ y)).2 :=
    Real.sin_arcsin (by nlinarith [norm_nonneg (N (ch.φ y)).1])
      (by nlinarith [norm_nonneg (N (ch.φ y)).1])
  rw [cenC, (centre_formula _ _).2, tiltC, tP_eq, hs, cos_tiltOf hu, tiltOf]
  rfl

/-- CKL-RIG (2.11) along a chart: at a noncharacteristic point, for a horizontal tangent vector
`X = dφ_y v` (`Θ(X) = 0`), `X t₀ = ⟨J(X z₀), z⟩ − cos²u (Xu + ⟨Z, X⟩)`, `Z = Jν_H`. -/
theorem dt0_chart (hunit : ∀ p ∈ S, ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1)
    (hnor : ∀ y ∈ ch.U, ∀ v,
      g1pair (Heis.ofProd (ch.φ y)) (N (ch.φ y)) (fderiv ℝ ch.φ y v) = 0)
    (hC : ContDiffOn ℝ 1 (N ∘ ch.φ) ch.U) {y : E} (hy : y ∈ ch.U) (h0 : (N (ch.φ y)).1 ≠ 0)
    {v : E} (hv : Θc (ch.φ y) (fderiv ℝ ch.φ y v) = 0) :
    fderiv ℝ (fun y => (cenC ch N y).t) y v =
      rip (I • fderiv ℝ (fun y => (cenC ch N y).z) y v) (ch.φ y).1 -
      Real.cos (tiltC ch N y) ^ 2 *
        (fderiv ℝ (tiltC ch N) y v + rip (I • nuOf (N (ch.φ y))) (fderiv ℝ ch.φ y v).1) := by
  have hφd : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hz := hasDerivAt_line (differentiableAt_cenC_z hunit hC hy) v
  have ht := hasDerivAt_line (differentiableAt_cenC_t hunit hC hy) v
  have hu := hasDerivAt_line (differentiableAt_tiltC hunit hC hy h0) v
  have hx := hasDerivAt_line hφd v
  have h0v : y + (0 : ℝ) • v = y := by simp
  have hR : HasDerivAt (fun s : ℝ => (ch.φ (y + s • v)).2 +
      rip (I • (cenC ch N (y + s • v)).z) (ch.φ (y + s • v)).1 - tP (tiltC ch N (y + s • v)))
      ((fderiv ℝ ch.φ y v).2 + (rip (I • (cenC ch N y).z) (fderiv ℝ ch.φ y v).1 +
        rip (I • fderiv ℝ (fun y => (cenC ch N y).z) y v) (ch.φ y).1) -
        Real.cos (tiltC ch N y) ^ 2 * fderiv ℝ (tiltC ch N) y v) 0 := by
    have h1 := hasDerivAt_snd' hx
    have hz' : HasDerivAt (fun s : ℝ => I • (cenC ch N (y + s • v)).z)
        (I • fderiv ℝ (fun y => (cenC ch N y).z) y v) 0 := hz.const_smul I
    have h2 := hasDerivAt_rip hz' (hasDerivAt_fst' hx)
    have h3 := (hasDerivAt_tP (tiltC ch N y)).comp_of_eq (0 : ℝ) hu (by simp)
    rw [zero_smul, add_zero] at h2
    exact (h1.add h2).sub h3
  have heq : (fun s : ℝ => (cenC ch N (y + s • v)).t) =ᶠ[𝓝 0] (fun s : ℝ => (ch.φ (y + s • v)).2 +
      rip (I • (cenC ch N (y + s • v)).z) (ch.φ (y + s • v)).1 - tP (tiltC ch N (y + s • v))) := by
    have hc : ContinuousAt (fun s : ℝ => y + s • v) 0 := by fun_prop
    have hU : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • v ∈ ch.U := by
      apply hc.preimage_mem_nhds; rw [h0v]; exact ch.isOpen.mem_nhds hy
    filter_upwards [hU] with s hs using cenC_t_eq hunit hs
  rw [ht.unique (hR.congr_of_eventuallyEq heq)]
  -- algebra
  set p := ch.φ y
  set A := fderiv ℝ ch.φ y v
  set M := N p
  have hM := hunit _ (ch.mapsTo hy)
  have hn := hnor y hy v
  simp only [g1pair, Heis.Θ] at hn
  rw [Θc] at hv
  change rip M.1 A.1 + M.2 * (A.2 + rip (I • p.1) A.1) = 0 at hn
  rw [hv, mul_zero, add_zero] at hn
  have hz0 : (cenC ch N y).z = p.1 - ((‖M.1‖ : ℝ) : ℂ) • M.1 - ((M.2 : ℝ) : ℂ) • (I • M.1) :=
    (centre_formula _ _).1
  have hcos : Real.cos (tiltC ch N y) = ‖M.1‖ := cos_tiltOf hM
  have hn0 : ‖M.1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have e1 : rip (I • (cenC ch N y).z) A.1 = rip (I • p.1) A.1 - ‖M.1‖ * rip (I • M.1) A.1 := by
    rw [hz0, smul_sub, smul_sub, rip_sub_left, rip_sub_left, smul_comm I ((‖M.1‖ : ℝ) : ℂ),
      smul_comm I ((M.2 : ℝ) : ℂ), rip_real_smul_left, rip_real_smul_left, smul_smul, I_mul_I,
      neg_one_smul, rip_neg_left, hn]
    ring
  have e2 : rip (I • nuOf M) A.1 = ‖M.1‖⁻¹ * rip (I • M.1) A.1 := by
    rw [nuOf, smul_comm I, rip_real_smul_left]
  have e3 : A.2 = - rip (I • p.1) A.1 := by
    linarith
  rw [hcos, e1, e2, e3]
  field_simp
  ring

end Chart

/-! ### Zero centre energy -/

/-- `𝔢 ≡ 0` on `Σ_reg`, read chart by chart. The density `𝔢 = |D^H_Σ z₀|² + |E_u|²` (before
the square identity for the centre energy) is a sum of squares: `|D^H_Σ z₀|² = Σ_a |E_a z₀|²` over an orthonormal frame `(E_a)` of
`𝒟 ∩ TΣ`, and `E_u = ∇^H_Σ u + Z ∈ 𝒟 ∩ TΣ` with `⟨E_u, X⟩ = Xu + ⟨Z, X⟩`, `Z = Jν_H`. Hence `𝔢(x) = 0`
iff `X z₀ = 0` and `Xu + ⟨Z, X⟩ = 0` for every `X ∈ 𝒟 ∩ T_xΣ` (see `centreEnergyAt_eq_zero_iff`).
In a chart `φ`, `Σ_reg` is `N_H(φ y) ≠ 0`, the vectors of `𝒟 ∩ TΣ` are `X = dφ_y v` with `Θ(X) = 0`
(horizontal part `X.1`), `Xf = d(f∘φ)_y v`, `z₀ = (𝒞∘φ).z`, `u = arcsin N_T`, `ν_H = N_H/|N_H|`. -/
def ZeroCentreEnergy {S : Set (V × ℝ)} {ι : Type*} (c : ι → C2Chart E S) (N : V × ℝ → V × ℝ) :
    Prop :=
  ∀ i, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 → ∀ v, Θc ((c i).φ y) (fderiv ℝ (c i).φ y v) = 0 →
    fderiv ℝ (fun y => (cenC (c i) N y).z) y v = 0 ∧
    fderiv ℝ (tiltC (c i) N) y v + rip (I • nuOf (N ((c i).φ y))) (fderiv ℝ (c i).φ y v).1 = 0

/-- The centre energy density `𝔢 = Σ_a |E_a z₀|² + |E_u|²` at `φ(y)`, computed in a frame of
`𝒟 ∩ T_{φ(y)}Σ` given by chart vectors `v_a` (`E_a = dφ_y v_a`); `|E_u|² = Σ_a ⟨E_u, E_a⟩²` when the
`E_a` are orthonormal (Parseval, `E_u ∈ 𝒟 ∩ TΣ`). -/
def centreEnergyAt {S : Set (V × ℝ)} (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) {m : ℕ}
    (v : Fin m → E) : ℝ :=
  ∑ a, ‖fderiv ℝ (fun y => (cenC ch N y).z) y (v a)‖ ^ 2 +
    ∑ a, (fderiv ℝ (tiltC ch N) y (v a) + rip (I • nuOf (N (ch.φ y))) (fderiv ℝ ch.φ y (v a)).1) ^ 2

/-- `𝔢 = 0` at a point iff `X z₀ = 0` and `⟨E_u, X⟩ = 0` for all `X ∈ 𝒟 ∩ TΣ`, for any family of chart
vectors spanning the horizontal tangent vectors (justifies the form of `ZeroCentreEnergy`). -/
lemma centreEnergyAt_eq_zero_iff {S : Set (V × ℝ)} (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E)
    {m : ℕ} (v : Fin m → E) (hv : ∀ a, Θc (ch.φ y) (fderiv ℝ ch.φ y (v a)) = 0)
    (hspan : ∀ w, Θc (ch.φ y) (fderiv ℝ ch.φ y w) = 0 → w ∈ Submodule.span ℝ (Set.range v)) :
    centreEnergyAt ch N y v = 0 ↔ ∀ w, Θc (ch.φ y) (fderiv ℝ ch.φ y w) = 0 →
      fderiv ℝ (fun y => (cenC ch N y).z) y w = 0 ∧
      fderiv ℝ (tiltC ch N) y w + rip (I • nuOf (N (ch.φ y))) (fderiv ℝ ch.φ y w).1 = 0 := by
  -- the two quantities are `ℝ`-linear in `w`
  set L1 := fderiv ℝ (fun y => (cenC ch N y).z) y
  set L2 : E →ₗ[ℝ] ℝ := (fderiv ℝ (tiltC ch N) y : E →ₗ[ℝ] ℝ) +
    ((Complex.reCLM.comp ((innerSL ℂ (I • nuOf (N (ch.φ y)))).restrictScalars ℝ)).comp
      ((ContinuousLinearMap.fst ℝ V ℝ).comp (fderiv ℝ ch.φ y)) : E →ₗ[ℝ] ℝ)
  have hL2 : ∀ w, L2 w = fderiv ℝ (tiltC ch N) y w + rip (I • nuOf (N (ch.φ y))) (fderiv ℝ ch.φ y w).1 :=
    fun w => rfl
  simp only [← hL2]
  constructor
  · intro h0
    have h1 : ∀ a, L1 (v a) = 0 ∧ L2 (v a) = 0 := by
      have hA := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun a _ => sq_nonneg ‖L1 (v a)‖)).mp
      have hB := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun a _ => sq_nonneg (L2 (v a)))).mp
      have hs1 : 0 ≤ ∑ a, ‖L1 (v a)‖ ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
      have hs2 : 0 ≤ ∑ a, L2 (v a) ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
      have e : ∑ a, ‖L1 (v a)‖ ^ 2 + ∑ a, L2 (v a) ^ 2 = 0 := h0
      intro a
      constructor
      · have := hA (by linarith) a (Finset.mem_univ a)
        simpa using this
      · have := hB (by linarith) a (Finset.mem_univ a)
        simpa using this
    intro w hw
    have hmem := hspan w hw
    constructor
    · have : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker (L1 : E →ₗ[ℝ] V) := by
        rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact (h1 a).1
      exact this hmem
    · have : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker L2 := by
        rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact (h1 a).2
      exact this hmem
  · intro h
    show ∑ a, ‖L1 (v a)‖ ^ 2 + ∑ a, L2 (v a) ^ 2 = 0
    simp [(h _ (hv _)).1, (h _ (hv _)).2]

/-- `N` is the outward unit normal of `𝒮_a = a·𝒮` at `p`: either `p = a·ι(u,ζ)` is a chart point and
`N = N_𝒮(u,ζ)` (the outward normal, CKL-RIG Proposition 2.1, `Nm_outward`), or `p = a·(0,±π/4)` is a pole and
`N = ±T` (`poles_characteristic`). In each case `p ∈ 𝒮_a`. -/
def IsOutwardNormalAt (a : Heis V) (p : V × ℝ) (N : V × ℝ) : Prop :=
  (∃ u ζ, |u| < Real.pi / 2 ∧ ‖ζ‖ = 1 ∧ Heis.ofProd p = a * ι u ζ ∧ N = Nm u ζ) ∨
  (Heis.ofProd p = a * ⟨0, Real.pi / 4⟩ ∧ N = ((0 : V), (1 : ℝ))) ∨
  (Heis.ofProd p = a * ⟨0, -(Real.pi / 4)⟩ ∧ N = ((0 : V), (-1 : ℝ)))

/-- the properties of the reconstructed centre (incidence) in the form used by CKL-RIG Proposition 2.2: if `𝒞(p) = a` then `p ∈ 𝒮_a` and
`N` is the outward normal of `𝒮_a` at `p`. -/
lemma isOutwardNormalAt_of_cen {a : Heis V} {p : V × ℝ} {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1)
    (h : Cen (Heis.ofProd p) N = a) : IsOutwardNormalAt a p N := by
  have hinc : Heis.ofProd p = a * IG N := by rw [← h, incidence]
  by_cases h0 : N.1 = 0
  · have h2 : N.2 = 1 ∨ N.2 = -1 := by
      rw [h0, norm_zero] at hN
      have : (N.2 - 1) * (N.2 + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    obtain ⟨hp1, hp2⟩ := IG_poles (V := V)
    rcases h2 with h2 | h2
    · have hNe : N = ((0 : V), (1 : ℝ)) := Prod.ext h0 h2
      right; left; rw [hinc, hNe, hp1]; exact ⟨rfl, rfl⟩
    · have hNe : N = ((0 : V), (-1 : ℝ)) := Prod.ext h0 h2
      right; right; rw [hinc, hNe, hp2]; exact ⟨rfl, rfl⟩
  · left
    refine ⟨tiltOf N, zetaOf N, abs_tiltOf hN h0, norm_zetaOf h0, ?_, (Nm_tiltOf hN h0).symm⟩
    rw [hinc, ← IG_Nm (abs_tiltOf hN h0) (norm_zetaOf h0), Nm_tiltOf hN h0]

/-- the properties of the reconstructed centre in the same terms: on `𝒮_a` with its outward normal, `𝒞 = a`; and the outward
normal is a unit vector. -/
lemma cen_of_isOutwardNormalAt {a : Heis V} {p : V × ℝ} {N : V × ℝ} (h : IsOutwardNormalAt a p N) :
    Cen (Heis.ofProd p) N = a ∧ ‖N.1‖ ^ 2 + N.2 ^ 2 = 1 := by
  rcases h with ⟨u, ζ, hu, hζ, hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · rw [hp]; exact ⟨centre_model a hu hζ, Nm_unit hζ u⟩
  · rw [hp]; exact ⟨(centre_poles a).1, by simp⟩
  · rw [hp]; exact ⟨(centre_poles a).2, by simp⟩

lemma mem_model_of_isOutwardNormalAt {a : Heis V} {p : V × ℝ} {N : V × ℝ}
    (h : IsOutwardNormalAt a p N) : p ∈ (fun q : Heis V => toProd (a * q)) '' surf := by
  rcases h with ⟨u, ζ, hu, hζ, hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩
  · exact ⟨ι u ζ, ι_mem_surf hu.le hζ, by show toProd (a * ι u ζ) = p; rw [← hp]; rfl⟩
  · refine ⟨⟨0, Real.pi / 4⟩, ⟨by simp, ?_⟩, by show toProd (a * _) = p; rw [← hp]; rfl⟩
    simp [gprof_zero, abs_of_pos Real.pi_pos]; positivity
  · refine ⟨⟨0, -(Real.pi / 4)⟩, ⟨by simp, ?_⟩, by show toProd (a * _) = p; rw [← hp]; rfl⟩
    simp [gprof_zero, abs_of_pos Real.pi_pos]; positivity

/-- At a noncharacteristic point of a chart (`Θ(dφ_y v) ≠ 0` for some `v`) the normal has `N_H ≠ 0`. -/
lemma normal_H_ne_zero {S : Set (V × ℝ)} {ch : C2Chart E S} {N : V × ℝ → V × ℝ}
    (hunit : ∀ p ∈ S, ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1)
    (hnor : ∀ y ∈ ch.U, ∀ v, g1pair (Heis.ofProd (ch.φ y)) (N (ch.φ y)) (fderiv ℝ ch.φ y v) = 0)
    {y : E} (hy : y ∈ ch.U) (hreg : ∃ v, Θc (ch.φ y) (fderiv ℝ ch.φ y v) ≠ 0) :
    (N (ch.φ y)).1 ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := hreg
  have hn := hnor y hy v
  have hM := hunit _ (ch.mapsTo hy)
  rw [h0, norm_zero] at hM
  simp only [g1pair, h0, rip, inner_zero_left, Complex.zero_re, zero_add] at hn
  have h2 : (N (ch.φ y)).2 ≠ 0 := by intro h; rw [h] at hM; norm_num at hM
  exact hv ((mul_eq_zero.mp hn).resolve_left h2)

/-- CKL-RIG Proposition 2.2, first step: if `𝔢 ≡ 0` on `Σ_reg`, then `X𝒞 = 0` for `X ∈ 𝒟 ∩ TΣ_reg`
(`X z₀ = 0` by hypothesis, `X t₀ = 0` by CKL-RIG (2.11); this is the bound |D^H 𝒞|² ≤ 3𝔢 at `𝔢 = 0`), and
CKL-RIG Lemma 2.4 applied to the coordinates of the `C¹` map `𝒞` (the properties of the reconstructed centre) gives
`𝒞 ≡ const` on the connected hypersurface. -/
theorem centre_constant_of_zero_energy [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V)
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {S : Set (V × ℝ)} (hS : IsPreconnected S) {ι : Type*} (c : ι → C2Chart E S)
    (hcov : ∀ p ∈ S, ∃ i, p ∈ (c i).φ '' (c i).U) {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N)
    (h : ZeroCentreEnergy c N) :
    ∀ p ∈ S, ∀ q ∈ S, Cen (Heis.ofProd p) (N p) = Cen (Heis.ofProd q) (N q) := by
  have hL : ∀ L : StrongDual ℝ (V × ℝ), ∀ p ∈ S, ∀ q ∈ S,
      L (CenExt p (N p)) = L (CenExt q (N q)) := by
    intro L
    refine horizontal_constancy_hypersurface hV hE hS c hcov (ψ := fun p => L (CenExt p (N p)))
      (fun i => L.contDiff.comp_contDiffOn (contDiffOn_cenExt (hN.contDiff i))) ?_
    intro i y hy hreg v hv
    have h0 := normal_H_ne_zero (hN.unit) (hN.normal i) hy hreg
    obtain ⟨hz, hu⟩ := h i y hy h0 v hv
    have ht := dt0_chart hN.unit (hN.normal i) (hN.contDiff i) hy h0 hv
    rw [hz, hu, smul_zero, rip, inner_zero_left, Complex.zero_re] at ht
    simp only [mul_zero, sub_zero] at ht
    have hdz := (differentiableAt_cenC_z hN.unit (hN.contDiff i) hy).hasFDerivAt
    have hdt := (differentiableAt_cenC_t hN.unit (hN.contDiff i) hy).hasFDerivAt
    have hd := L.hasFDerivAt.comp y (hdz.prodMk hdt)
    have heq : (fun p => L (CenExt p (N p))) ∘ (c i).φ =ᶠ[𝓝 y]
        (L ∘ fun y => ((cenC (c i) N y).z, (cenC (c i) N y).t)) := by
      filter_upwards [cenC_eventuallyEq hN.unit hy] with y' hy'
      simp only [Function.comp_apply, ← hy']; rfl
    rw [(hd.congr_of_eventuallyEq heq).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hz, ht]
    exact L.map_zero
  intro p hp q hq
  apply Heis.ext
  · have := (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr (hL · p hp q hq)
    have e1 := Cen_eq_CenExt (Heis.ofProd p) (hN.unit p hp)
    have e2 := Cen_eq_CenExt (Heis.ofProd q) (hN.unit q hq)
    simp only [Heis.toProd_ofProd] at e1 e2
    rw [← e1, ← e2] at this
    exact congrArg Prod.fst this
  · have := (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr (hL · p hp q hq)
    have e1 := Cen_eq_CenExt (Heis.ofProd p) (hN.unit p hp)
    have e2 := Cen_eq_CenExt (Heis.ofProd q) (hN.unit q hq)
    simp only [Heis.toProd_ofProd] at e1 e2
    rw [← e1, ← e2] at this
    exact congrArg Prod.snd this

/-! ### Invariance of domain, replaced by the inverse function theorem

A chart `φ : E → X` (`dim X = dim E + 1`) with values in a set `M` which, near `φ(y₀)`, lies in the zero
set of a function `F` with nonzero strict derivative, covers a neighbourhood of `φ(y₀)` in `M`. -/

section IFT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem image_mem_nhdsWithin_of_levelSet [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E + 1)
    {φ : E → X} {φ' : E →L[ℝ] X} {y0 : E} (hφ : HasStrictFDerivAt φ φ' y0)
    (hinj : Function.Injective φ') {M : Set X} (hφM : ∀ᶠ y in 𝓝 y0, φ y ∈ M)
    {F : X → ℝ} {F' : X →L[ℝ] ℝ} (hF : HasStrictFDerivAt F F' (φ y0)) {n : X} (hn : F' n = 1)
    (hFM : ∀ᶠ x in 𝓝 (φ y0), x ∈ M → F x = 0) :
    ∀ W ∈ 𝓝 y0, φ '' W ∈ 𝓝[M] (φ y0) := by
  intro W hW
  -- `F ∘ φ` vanishes near `y₀`, so `F' ∘ φ' = 0`
  have hFφ : ∀ᶠ y in 𝓝 y0, F (φ y) = 0 := by
    have h1 : ∀ᶠ y in 𝓝 y0, φ y ∈ M → F (φ y) = 0 := hφ.continuousAt.eventually hFM
    filter_upwards [h1, hφM] with y h1 h2 using h1 h2
  have hcomp : F'.comp φ' = 0 := by
    have h1 : HasFDerivAt (F ∘ φ) (F'.comp φ') y0 := hF.hasFDerivAt.comp y0 hφ.hasFDerivAt
    have h2 : HasFDerivAt (F ∘ φ) (0 : E →L[ℝ] ℝ) y0 :=
      (hasFDerivAt_const (0 : ℝ) y0).congr_of_eventuallyEq
        (by filter_upwards [hFφ] with y hy; simp [hy])
    exact h1.unique h2
  -- `Φ(w, s) = φ(w) + s n` is a local diffeomorphism at `(y₀, 0)`
  set Φ : E × ℝ → X := fun p => φ p.1 + p.2 • n with hΦdef
  set Φ' : E × ℝ →L[ℝ] X :=
    φ'.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight n
  have hΦ'apply : ∀ p : E × ℝ, Φ' p = φ' p.1 + p.2 • n := fun p => rfl
  have hΦ : HasStrictFDerivAt Φ Φ' (y0, 0) :=
    (hφ.comp (y0, (0 : ℝ)) (hasStrictFDerivAt_fst)).add (hasStrictFDerivAt_snd.smul_const n)
  have hΦinj : Function.Injective Φ' := by
    refine (injective_iff_map_eq_zero Φ').mpr ?_
    intro p hp
    have hp' : φ' p.1 + p.2 • n = 0 := hp
    have h2 : p.2 = 0 := by
      have := congrArg F' hp'
      rw [map_add, map_smul, hn, map_zero, smul_eq_mul, mul_one] at this
      have h3 : F' (φ' p.1) = 0 := by
        have := congrArg (fun L => L p.1) hcomp; simpa using this
      linarith
    rw [h2, zero_smul, add_zero] at hp'
    have h1 : p.1 = 0 := hinj (by rw [hp', map_zero])
    exact Prod.ext h1 h2
  have hdimΦ : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ X := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  set e : (E × ℝ) ≃L[ℝ] X :=
    (LinearMap.linearEquivOfInjective (Φ' : E × ℝ →ₗ[ℝ] X) hΦinj hdimΦ).toContinuousLinearEquiv
  have he : (e : E × ℝ →L[ℝ] X) = Φ' := by ext p <;> rfl
  have hΦe : HasStrictFDerivAt Φ (e : E × ℝ →L[ℝ] X) (y0, 0) := by rw [he]; exact hΦ
  have hmap := hΦe.map_nhds_eq_of_equiv
  have hΦ0 : Φ (y0, 0) = φ y0 := by simp [Φ]
  rw [hΦ0] at hmap
  -- strict differentiability of `F` at `φ(y₀)`
  set c : ℝ := 1 / (2 * (‖n‖ + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hsmall := (hasStrictFDerivAt_iff_isLittleO.mp hF).def hc0
  have hG : Tendsto (fun p : E × ℝ => (Φ p, φ p.1)) (𝓝 (y0, 0)) (𝓝 (φ y0, φ y0)) := by
    have h1 : Tendsto Φ (𝓝 (y0, 0)) (𝓝 (φ y0)) := by rw [← hΦ0]; exact hΦ.continuousAt
    have h2 : Tendsto (fun p : E × ℝ => φ p.1) (𝓝 (y0, 0)) (𝓝 (φ y0)) :=
      hφ.continuousAt.tendsto.comp (continuous_fst.tendsto' _ _ rfl)
    exact h1.prodMk_nhds h2
  have hΦt : Tendsto Φ (𝓝 (y0, 0)) (𝓝 (φ y0)) := by rw [← hΦ0]; exact hΦ.continuousAt
  have hfst : Tendsto (fun p : E × ℝ => p.1) (𝓝 (y0, 0)) (𝓝 y0) := continuous_fst.tendsto' _ _ rfl
  have hP : ∀ᶠ p in 𝓝 ((y0, 0) : E × ℝ),
      ‖F (Φ p) - F (φ p.1) - F' (Φ p - φ p.1)‖ ≤ c * ‖Φ p - φ p.1‖ ∧
      (Φ p ∈ M → F (Φ p) = 0) ∧ F (φ p.1) = 0 ∧ p.1 ∈ W :=
    (hG.eventually hsmall).and ((hΦt.eventually hFM).and ((hfst.eventually hFφ).and (hfst.eventually hW)))
  have hImg : Φ '' {p | ‖F (Φ p) - F (φ p.1) - F' (Φ p - φ p.1)‖ ≤ c * ‖Φ p - φ p.1‖ ∧
      (Φ p ∈ M → F (Φ p) = 0) ∧ F (φ p.1) = 0 ∧ p.1 ∈ W} ∈ 𝓝 (φ y0) := by
    rw [← hmap]; exact image_mem_map hP
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨_, hImg, ?_⟩
  rintro x ⟨⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩, hxM⟩
  have hd : Φ p - φ p.1 = p.2 • n := by simp [Φ]
  rw [hd, h2 hxM, h3, map_smul, hn, smul_eq_mul, mul_one, norm_smul] at h1
  have hp2 : p.2 = 0 := by
    by_contra hne
    have ha : 0 < ‖p.2‖ := norm_pos_iff.mpr hne
    simp only [neg_zero, zero_sub, sub_zero, norm_neg] at h1
    have : c * (‖p.2‖ * ‖n‖) < ‖p.2‖ := by
      rw [hc]
      have hn0 := norm_nonneg n
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨p.1, h4, ?_⟩
  simp [Φ, hp2]

end IFT

/-! ### Local defining functions of the model surface -/

section ModelLevel

/-- `|g(r₁) − g(r₂)| ≤ 2δ²|r₁ − r₂|` on `[0, δ]`, `δ ≤ 1/2`. -/
lemma gprof_lipschitz {δ r1 r2 : ℝ} (hδ : δ ≤ 1 / 2) (h1 : r1 ∈ Icc 0 δ) (h2 : r2 ∈ Icc 0 δ) :
    |gprof r1 - gprof r2| ≤ 2 * δ ^ 2 * |r1 - r2| := by
  have hder : ∀ x ∈ Icc 0 δ, HasDerivWithinAt gprof (-(x ^ 2) / Real.sqrt (1 - x ^ 2)) (Icc 0 δ) x :=
    fun x hx => (hasDerivAt_gprof (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt
  have hbd : ∀ x ∈ Icc 0 δ, ‖-(x ^ 2) / Real.sqrt (1 - x ^ 2)‖ ≤ 2 * δ ^ 2 := by
    intro x hx
    have hsq : 1 / 2 ≤ Real.sqrt (1 - x ^ 2) := by
      rw [show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
        rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg x), abs_of_pos (by linarith),
      div_le_iff₀ (by linarith)]
    nlinarith [hx.1, hx.2, sq_nonneg x, mul_le_mul hx.2 hx.2 hx.1 (by linarith [hx.1, hx.2])]
  have := (convex_Icc (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd h2 h1
  simpa [Real.norm_eq_abs] using this

/-- The graph function `z ↦ g(|z|)` of the caps is strictly differentiable at `z = 0`, with
derivative `0`. -/
lemma hasStrictFDerivAt_gprof_norm_zero :
    HasStrictFDerivAt (fun z : V => gprof ‖z‖) (0 : V →L[ℝ] ℝ) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set δ := min (1 / 2) (Real.sqrt (ε / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hδ2 : 2 * δ ^ 2 ≤ ε := by
    have : δ ^ 2 ≤ ε / 2 := by
      have h := min_le_right (1 / 2 : ℝ) (Real.sqrt (ε / 2))
      calc δ ^ 2 ≤ Real.sqrt (ε / 2) ^ 2 := pow_le_pow_left₀ hδ0.le h 2
        _ = ε / 2 := Real.sq_sqrt (by positivity)
    linarith
  have hball : Metric.ball ((0 : V), (0 : V)) δ ∈ 𝓝 ((0 : V), (0 : V)) := Metric.ball_mem_nhds _ hδ0
  filter_upwards [hball] with p hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right] at hp
  simp only [zero_apply, sub_zero, Real.norm_eq_abs]
  have h := gprof_lipschitz (min_le_left _ _) ⟨norm_nonneg p.1, hp.1.le⟩ ⟨norm_nonneg p.2, hp.2.le⟩
  calc |gprof ‖p.1‖ - gprof ‖p.2‖| ≤ 2 * δ ^ 2 * |‖p.1‖ - ‖p.2‖| := h
    _ ≤ ε * ‖p.1 - p.2‖ := by
      apply mul_le_mul hδ2 (abs_norm_sub_norm_le _ _) (abs_nonneg _) hε.le

attribute [local instance] InnerProductSpace.complexToReal in
/-- `z ↦ g(|z|)` is strictly differentiable on the open unit ball. -/
lemma exists_hasStrictFDerivAt_gprof_norm {z0 : V} (h1 : ‖z0‖ < 1) :
    ∃ G : V →L[ℝ] ℝ, HasStrictFDerivAt (fun z : V => gprof ‖z‖) G z0 := by
  rcases eq_or_ne z0 0 with rfl | hz
  · exact ⟨0, hasStrictFDerivAt_gprof_norm_zero⟩
  · have hr : 0 < ‖z0‖ := norm_pos_iff.mpr hz
    have hg : HasStrictDerivAt gprof (-(‖z0‖ ^ 2) / Real.sqrt (1 - ‖z0‖ ^ 2)) ‖z0‖ := by
      apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun r => -(r ^ 2) / Real.sqrt (1 - r ^ 2))
      · filter_upwards [Ioo_mem_nhds (show -1 < ‖z0‖ by linarith) h1] with r hr'
        exact hasDerivAt_gprof hr'.1 hr'.2
      · have : 0 < 1 - ‖z0‖ ^ 2 := by nlinarith
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        exact (Real.sqrt_pos.mpr this).ne'
    have hn : HasStrictFDerivAt (fun z : V => ‖z‖) (fderiv ℝ (fun z : V => ‖z‖) z0) z0 :=
      (contDiffAt_norm ℝ (n := 1) (x := z0) hz).hasStrictFDerivAt (by norm_num)
    exact ⟨_, hg.comp_hasStrictFDerivAt z0 hn⟩

attribute [local instance] InnerProductSpace.complexToReal in
lemma exists_hasStrictFDerivAt_norm {z0 : V} (hz : z0 ≠ 0) :
    ∃ D : V →L[ℝ] ℝ, HasStrictFDerivAt (fun z : V => ‖z‖) D z0 :=
  ⟨_, (contDiffAt_norm ℝ (n := 1) (x := z0) hz).hasStrictFDerivAt (by norm_num)⟩

/-- `g(r) = t_𝒫(arccos r)` on `[−1, 1]` (the meridian profile). -/
lemma gprof_eq_tP_arccos {r : ℝ} (h1 : -1 ≤ r) (h2 : r ≤ 1) : gprof r = tP (Real.arccos r) := by
  rw [gprof, tP_eq, Real.sin_arccos, Real.cos_arccos h1 h2]; ring

/-- If the strict derivative of `F` along the line `q₀ + s n` is `1`, then `F' n = 1`. -/
lemma strictDeriv_apply_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → ℝ}
    {F' : X →L[ℝ] ℝ} {q0 n : X} (hF : HasStrictFDerivAt F F' q0)
    (hl : HasDerivAt (fun s : ℝ => F (q0 + s • n)) 1 0) : F' n = 1 := by
  have hline : HasDerivAt (fun s : ℝ => q0 + s • n) n 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add q0
  have hF' : HasFDerivAt F F' (q0 + (0 : ℝ) • n) := by simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℝ) hline).unique hl

/-- Every point of the model surface `𝒮` has a neighbourhood in which `𝒮` lies in the zero set of a
function with nonzero strict derivative: `t − σ g(|z|)` on the caps `σ t > 0` (including the poles),
`|z| − cos(t_𝒫⁻¹(t))` near the equator `t = 0`. -/
theorem surfP_levelSet {q0 : V × ℝ} (hq0 : q0 ∈ (surfP : Set (V × ℝ))) :
    ∃ (F : V × ℝ → ℝ) (F' : V × ℝ →L[ℝ] ℝ) (n : V × ℝ), HasStrictFDerivAt F F' q0 ∧ F' n = 1 ∧
      ∀ᶠ x in 𝓝 q0, x ∈ (surfP : Set (V × ℝ)) → F x = 0 := by
  obtain ⟨hq1, hq2⟩ := hq0
  rcases eq_or_ne q0.2 0 with h0 | h0
  · -- equator: `|z| = 1`, `t = 0`
    obtain ⟨z0, t0⟩ := q0
    simp only at h0 hq1 hq2
    subst h0
    have hz1 : ‖z0‖ = 1 := by
      rcases hq1.lt_or_eq with h | h
      · exfalso; have := gprof_pos (norm_nonneg z0) h; rw [← hq2] at this; simp at this
      · exact h
    have hz0 : z0 ≠ 0 := by intro h; rw [h, norm_zero] at hz1; norm_num at hz1
    -- the local inverse `τ` of `t_𝒫` at `0`
    have hT : HasStrictDerivAt tP 1 0 := by
      have := hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f := tP)
        (f' := fun u => Real.cos u ^ 2) (x := 0) (Eventually.of_forall hasDerivAt_tP)
        (Real.continuous_cos.pow 2).continuousAt
      simpa using this
    set τ := hT.localInverse tP 1 0 one_ne_zero
    have hτ : HasStrictDerivAt τ 1⁻¹ (tP 0) := hT.to_localInverse one_ne_zero
    have hleft : ∀ᶠ u in 𝓝 (0 : ℝ), τ (tP u) = u := hT.eventually_left_inverse one_ne_zero
    have htP0 : tP 0 = 0 := by simp [tP]
    rw [htP0, inv_one] at hτ
    obtain ⟨D, hD⟩ := exists_hasStrictFDerivAt_norm hz0
    have hcos := (Real.hasStrictDerivAt_cos (τ 0)).comp (0 : ℝ) hτ
    have h1 : HasStrictFDerivAt (fun x : V × ℝ => ‖x.1‖) (D.comp (ContinuousLinearMap.fst ℝ V ℝ))
        (z0, (0 : ℝ)) := hD.comp ((z0, (0 : ℝ)) : V × ℝ) hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun x : V × ℝ => Real.cos (τ x.2))
        ((-Real.sin (τ 0) * 1) • ContinuousLinearMap.snd ℝ V ℝ) (z0, (0 : ℝ)) :=
      HasStrictDerivAt.comp_hasStrictFDerivAt_of_eq (f := fun x : V × ℝ => x.2)
        ((z0, (0 : ℝ)) : V × ℝ) hcos hasStrictFDerivAt_snd rfl
    have hF := h1.sub h2
    refine ⟨_, _, (z0, 0), hF, strictDeriv_apply_eq hF ?_, ?_⟩
    · -- along `s ↦ ((1+s) z0, 0)` the function is `(1 + s) − cos τ(0)`
      have h1 : HasDerivAt (fun s : ℝ => (1 + s) - Real.cos (τ 0)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).sub_const (Real.cos (τ 0))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
      show ‖z0 + s • z0‖ - Real.cos (τ (0 + s * 0)) = 1 + s - Real.cos (τ 0)
      rw [mul_zero, add_zero, show z0 + s • z0 = (1 + s) • z0 by rw [add_smul, one_smul], norm_smul, hz1, mul_one,
        Real.norm_eq_abs, abs_of_pos (by simp at hs; linarith)]
    · obtain ⟨ε, hε, hετ⟩ := Metric.eventually_nhds_iff.mp hleft
      have hc : ContinuousAt (fun x : V × ℝ => Real.arccos ‖x.1‖) (z0, 0) := by fun_prop
      have hev : ∀ᶠ x in 𝓝 (z0, (0 : ℝ)), Real.arccos ‖x.1‖ ∈ Metric.ball 0 ε := by
        have := hc.eventually (Metric.ball_mem_nhds _ (hε : 0 < ε))
        simpa [hz1] using this
      filter_upwards [hev] with x hx hxS
      obtain ⟨hx1, hx2⟩ := hxS
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      set r := ‖x.1‖
      have hr0 : 0 ≤ r := norm_nonneg _
      rw [gprof_eq_tP_arccos (by linarith) hx1] at hx2
      have ha0 : 0 ≤ Real.arccos r := Real.arccos_nonneg r
      have key : ∀ u : ℝ, tP u = x.2 → Real.cos u = r → |u| < ε → r - Real.cos (τ x.2) = 0 := by
        intro u h1 h2 h3
        have := hετ (y := u) (by rw [Real.dist_eq, sub_zero]; exact h3)
        rw [h1] at this; rw [this, h2, sub_self]
      show r - Real.cos (τ x.2) = 0
      rcases le_or_gt 0 x.2 with hx0 | hx0
      · exact key (Real.arccos r) (by rw [← hx2, abs_of_nonneg hx0])
          (Real.cos_arccos (by linarith) hx1) hx
      · refine key (-Real.arccos r) ?_ (by rw [Real.cos_neg, Real.cos_arccos (by linarith) hx1]) ?_
        · rw [tP_neg, ← hx2, abs_of_neg hx0, neg_neg]
        · rwa [abs_neg]
  · -- caps
    have hr1 : ‖q0.1‖ < 1 := by
      rcases hq1.lt_or_eq with h | h
      · exact h
      · exfalso; rw [h, gprof_one, abs_eq_zero] at hq2; exact h0 hq2
    obtain ⟨G, hG⟩ := exists_hasStrictFDerivAt_gprof_norm hr1
    set σ : ℝ := if 0 < q0.2 then 1 else -1 with hσ
    have hσ2 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
    have hσq : 0 < σ * q0.2 := by
      rw [hσ]; split_ifs with h
      · simpa using h
      · have : q0.2 < 0 := lt_of_le_of_ne (not_lt.mp h) h0
        linarith
    refine ⟨fun x => x.2 - σ * gprof ‖x.1‖,
      ContinuousLinearMap.snd ℝ V ℝ - σ • G.comp (ContinuousLinearMap.fst ℝ V ℝ), ((0 : V), 1),
      ?_, ?_, ?_⟩
    · exact hasStrictFDerivAt_snd.sub ((hG.comp q0 hasStrictFDerivAt_fst).const_mul σ)
    · simp
    · have hc : ContinuousAt (fun x : V × ℝ => σ * x.2) q0 := by fun_prop
      filter_upwards [hc.eventually (lt_mem_nhds hσq)] with x hx hxS
      have hx2 := hxS.2
      have : |x.2| = σ * x.2 := by
        rw [hσ] at hx ⊢; split_ifs at hx ⊢ with h
        · rw [one_mul] at hx ⊢; exact abs_of_pos hx
        · rw [neg_one_mul] at hx ⊢; exact abs_of_neg (by linarith)
      rw [this] at hx2
      have : x.2 = σ * gprof ‖x.1‖ := by rw [← hx2, ← mul_assoc, hσ2, one_mul]
      linarith

/-- Left translation in coordinates: `x ↦ b·x`. -/
def ltr (b : Heis V) (x : V × ℝ) : V × ℝ := toProd (b * Heis.ofProd x)

lemma ltr_inv_ltr (b : Heis V) (x : V × ℝ) : ltr b⁻¹ (ltr b x) = x := by
  simp only [ltr, Heis.ofProd_toProd, ← mul_assoc, inv_mul_cancel, one_mul, Heis.toProd_ofProd]

lemma ltr_ltr_inv (b : Heis V) (x : V × ℝ) : ltr b (ltr b⁻¹ x) = x := by
  simp only [ltr, Heis.ofProd_toProd, ← mul_assoc, mul_inv_cancel, one_mul, Heis.toProd_ofProd]

lemma contDiff_ltr (b : Heis V) : ContDiff ℝ 1 (ltr b) := by
  have e : ltr b = fun x : V × ℝ => (b.z + x.1, b.t + x.2 + ω b.z x.1) := rfl
  rw [e]
  exact (contDiff_const.add contDiff_fst).prodMk
    ((contDiff_const.add contDiff_snd).add (contDiff_ω contDiff_const contDiff_fst))

/-- The Pansu surface `𝒮_a = a·𝒮` in coordinates. -/
def modelSet (a : Heis V) : Set (V × ℝ) := (fun q : Heis V => toProd (a * q)) '' surf

lemma mem_modelSet_iff (a : Heis V) (x : V × ℝ) : x ∈ modelSet a ↔ ltr a⁻¹ x ∈ surfP := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have : ltr a⁻¹ (toProd (a * q)) = toProd q := by
      simp only [ltr, Heis.ofProd_toProd, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [this]; exact hq
  · intro h
    exact ⟨a⁻¹ * Heis.ofProd x, h, by
      show toProd (a * (a⁻¹ * Heis.ofProd x)) = x
      rw [← mul_assoc, mul_inv_cancel, one_mul, Heis.toProd_ofProd]⟩

/-- `surfP_levelSet` transported to `𝒮_a` by the left translation. -/
theorem modelSet_levelSet (a : Heis V) {p0 : V × ℝ} (hp0 : p0 ∈ modelSet a) :
    ∃ (F : V × ℝ → ℝ) (F' : V × ℝ →L[ℝ] ℝ) (n : V × ℝ), HasStrictFDerivAt F F' p0 ∧ F' n = 1 ∧
      ∀ᶠ x in 𝓝 p0, x ∈ modelSet a → F x = 0 := by
  set q0 := ltr a⁻¹ p0
  obtain ⟨F, F', n, hF, hn, hFM⟩ := surfP_levelSet ((mem_modelSet_iff a p0).mp hp0)
  have h1 : HasStrictFDerivAt (ltr a⁻¹) (fderiv ℝ (ltr a⁻¹) p0) p0 :=
    (contDiff_ltr a⁻¹).contDiffAt.hasStrictFDerivAt one_ne_zero
  have h2 : HasFDerivAt (ltr a) (fderiv ℝ (ltr a) q0) q0 :=
    ((contDiff_ltr a).differentiable one_ne_zero q0).hasFDerivAt
  have hid : (fderiv ℝ (ltr a⁻¹) p0).comp (fderiv ℝ (ltr a) q0) = ContinuousLinearMap.id ℝ _ := by
    have hp : ltr a q0 = p0 := ltr_ltr_inv a p0
    have h1' : HasFDerivAt (ltr a⁻¹) (fderiv ℝ (ltr a⁻¹) p0) (ltr a q0) := by
      rw [hp]; exact h1.hasFDerivAt
    have hc := h1'.comp q0 h2
    have he : ltr a⁻¹ ∘ ltr a = id := funext (ltr_inv_ltr a)
    rw [he] at hc
    exact hc.unique (hasFDerivAt_id q0)
  refine ⟨F ∘ ltr a⁻¹, F'.comp (fderiv ℝ (ltr a⁻¹) p0), fderiv ℝ (ltr a) q0 n,
    hF.comp p0 h1, ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (fderiv ℝ (ltr a⁻¹) p0),
      hid, ContinuousLinearMap.id_apply, hn]
  · have ht : Tendsto (ltr a⁻¹) (𝓝 p0) (𝓝 q0) := h1.continuousAt.tendsto
    filter_upwards [ht.eventually hFM] with x hx hxM
    exact hx ((mem_modelSet_iff a x).mp hxM)

lemma continuous_eJ : Continuous eJ := by
  have : eJ = fun θ : ℝ => Complex.exp (θ * I) := funext eJ_eq_exp
  rw [this]; fun_prop

/-- The model surface is connected (`n ≥ 1`): it is the image of `[−π/2, π/2] × 𝕊^{2n−1}` under the
meridian chart `ι`. -/
theorem isConnected_surfP [FiniteDimensional ℂ V] (hV : 1 ≤ Module.finrank ℂ V) :
    IsConnected (surfP : Set (V × ℝ)) := by
  have hrank : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank, finrank_real_of_complex]
    exact_mod_cast (by omega : 1 < 2 * Module.finrank ℂ V)
  have hsph : IsConnected (Metric.sphere (0 : V) 1) := isConnected_sphere hrank 0 zero_le_one
  have hI : IsConnected (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    isConnected_Icc (by linarith [Real.pi_pos])
  have hf : Continuous (fun p : ℝ × V => toProd (ι p.1 p.2)) := by
    have e : (fun p : ℝ × V => toProd (ι p.1 p.2)) =
        fun p => (((Real.cos p.1 : ℂ) * eJ (-p.1)) • p.2, tP p.1) := rfl
    rw [e]
    have htP : Continuous tP := by unfold tP; fun_prop
    have hc : Continuous (fun p : ℝ × V => ((Real.cos p.1 : ℂ) * eJ (-p.1))) :=
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)).mul
        (continuous_eJ.comp continuous_fst.neg)
    exact (hc.smul continuous_snd).prodMk (htP.comp continuous_fst)
  have himg : (fun p : ℝ × V => toProd (ι p.1 p.2)) '' (Icc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ
      Metric.sphere (0 : V) 1) = surfP := by
    apply Subset.antisymm
    · rintro _ ⟨⟨u, ζ⟩, ⟨hu, hζ⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hζ
      exact ι_mem_surf (abs_le.mpr hu) hζ
    · intro q hq
      obtain ⟨ζ0, hζ0⟩ := hsph.nonempty
      rw [mem_sphere_zero_iff_norm] at hζ0
      rcases eq_or_ne q.1 0 with h0 | h0
      · have h2 := hq.2
        rw [h0, norm_zero, gprof_zero] at h2
        rcases abs_eq (by positivity : 0 ≤ Real.pi / 4) |>.mp h2 with h | h
        · refine ⟨(Real.pi / 2, ζ0), ⟨⟨by linarith [Real.pi_pos], le_rfl⟩,
            mem_sphere_zero_iff_norm.mpr hζ0⟩, ?_⟩
          show toProd (ι (Real.pi / 2) ζ0) = q
          rw [ι_pi_div_two]; exact Prod.ext h0.symm h.symm
        · refine ⟨(-(Real.pi / 2), ζ0), ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩,
            mem_sphere_zero_iff_norm.mpr hζ0⟩, ?_⟩
          show toProd (ι (-(Real.pi / 2)) ζ0) = q
          rw [ι_neg_pi_div_two]; exact Prod.ext h0.symm h.symm
      · obtain ⟨u, ζ, hu, hζ, he⟩ := surf_eq_ι (p := Heis.ofProd q) hq h0
        refine ⟨(u, ζ), ⟨abs_le.mp hu.le, mem_sphere_zero_iff_norm.mpr hζ⟩, ?_⟩
        show toProd (ι u ζ) = q
        rw [he]; rfl
  rw [← himg]
  exact (hI.prod hsph).image _ hf.continuousOn

theorem isConnected_modelSet [FiniteDimensional ℂ V] (hV : 1 ≤ Module.finrank ℂ V) (a : Heis V) :
    IsConnected (modelSet a) := by
  have : modelSet a = ltr a '' surfP := by
    ext x; rw [mem_modelSet_iff]
    constructor
    · intro h; exact ⟨_, h, ltr_ltr_inv a x⟩
    · rintro ⟨q, hq, rfl⟩; rwa [ltr_inv_ltr]
  rw [this]
  exact (isConnected_surfP hV).image _ (contDiff_ltr a).continuous.continuousOn

end ModelLevel

/-- A nonempty closed subset of a preconnected set `M` which is a neighbourhood (within `M`) of each
of its points is all of `M`. -/
lemma eq_of_relOpen_of_closed {X : Type*} [TopologicalSpace X] {S M : Set X}
    (hM : IsPreconnected M) (hsub : S ⊆ M) (hS : IsClosed S) (hne : S.Nonempty)
    (hopen : ∀ p ∈ S, S ∈ 𝓝[M] p) : S = M := by
  have h : ∀ p ∈ S, ∃ u, IsOpen u ∧ p ∈ u ∧ u ∩ M ⊆ S := fun p hp => mem_nhdsWithin.mp (hopen p hp)
  choose! u hu1 hu2 hu3 using h
  set U := ⋃ p ∈ S, u p
  have hU : IsOpen U := isOpen_biUnion hu1
  refine Subset.antisymm hsub fun x hxM => ?_
  by_contra hxS
  obtain ⟨p, hp⟩ := hne
  have hcov : M ⊆ U ∪ Sᶜ := by
    intro y _
    by_cases hy : y ∈ S
    · left; exact mem_biUnion hy (hu2 y hy)
    · right; exact hy
  obtain ⟨z, hzM, hzU, hzS⟩ := hM U Sᶜ hU hS.isOpen_compl hcov
    ⟨p, hsub hp, mem_biUnion hp (hu2 p hp)⟩ ⟨x, hxM, hxS⟩
  obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp hzU
  exact hzS (hu3 q hq ⟨hzq, hzM⟩)

/-- CKL-RIG Proposition 2.2, last step (the usual argument uses invariance of domain): a compact embedded `C²`
hypersurface `S` (atlas `c`, `dim E = 2n`) contained in `𝒮_a` is all of `𝒮_a`. Proof: near each point,
`𝒮_a` lies in the zero set of a function with nonzero strict derivative (`modelSet_levelSet`), so by the
inverse function theorem each chart of `S` covers a neighbourhood in `𝒮_a`
(`image_mem_nhdsWithin_of_levelSet`); `S` is closed, and `𝒮_a` is connected. -/
theorem eq_modelSet_of_subset [FiniteDimensional ℂ V] (hV : 1 ≤ Module.finrank ℂ V)
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {S : Set (V × ℝ)} (hSc : IsCompact S) (hne : S.Nonempty) {ι : Type*} (c : ι → C2Chart E S)
    (hcov : ∀ p ∈ S, ∃ i, p ∈ (c i).φ '' (c i).U) (a : Heis V) (hsub : S ⊆ modelSet a) :
    S = modelSet a := by
  have hdim : Module.finrank ℝ (V × ℝ) = Module.finrank ℝ E + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_real_of_complex, hE]
  refine eq_of_relOpen_of_closed (isConnected_modelSet hV a).isPreconnected hsub hSc.isClosed hne ?_
  intro p hp
  obtain ⟨i, y, hy, rfl⟩ := hcov p hp
  obtain ⟨F, F', n, hF, hn, hFM⟩ := modelSet_levelSet a (hsub hp)
  have hU : (c i).U ∈ 𝓝 y := (c i).isOpen.mem_nhds hy
  have hφ : HasStrictFDerivAt (c i).φ (fderiv ℝ (c i).φ y) y :=
    ((c i).contDiff.contDiffAt hU).hasStrictFDerivAt (by norm_num)
  have hφM : ∀ᶠ y' in 𝓝 y, (c i).φ y' ∈ modelSet a := by
    filter_upwards [hU] with y' hy' using hsub ((c i).mapsTo hy')
  have := image_mem_nhdsWithin_of_levelSet hdim hφ ((c i).immersion y hy) hφM hF hn hFM _ hU
  exact mem_of_superset this (image_subset_iff.mpr (c i).mapsTo)

/-! ### CKL-RIG Proposition 2.2 -/

/-- **CKL-RIG Proposition 2.2** (Zero centre energy, `n ≥ 2`). Let `n ≥ 2` and let `Σ` be a compact connected
embedded `C²` hypersurface without boundary (`S` with the atlas `c`), with unit normal `N`. Then `𝔢 ≡ 0`
on `Σ_reg` if and only if `Σ = 𝒮_a` for some `a ∈ ℍⁿ` and `N` is its outward normal. -/
theorem zero_energy [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V)
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {S : Set (V × ℝ)} (hSc : IsCompact S) (hSconn : IsConnected S) {ι : Type*}
    (c : ι → C2Chart E S) (hcov : ∀ p ∈ S, ∃ i, p ∈ (c i).φ '' (c i).U)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) :
    ZeroCentreEnergy c N ↔
      ∃ a : Heis V, S = modelSet a ∧ ∀ p ∈ S, IsOutwardNormalAt a p (N p) := by
  constructor
  · intro h
    obtain ⟨p0, hp0⟩ := hSconn.nonempty
    set a := Cen (Heis.ofProd p0) (N p0)
    have hconst := centre_constant_of_zero_energy hV hE hSconn.isPreconnected c hcov hN h
    have hout : ∀ p ∈ S, IsOutwardNormalAt a p (N p) := fun p hp =>
      isOutwardNormalAt_of_cen (hN.unit p hp) (hconst p hp p0 hp0)
    refine ⟨a, eq_modelSet_of_subset (by omega) hE hSc hSconn.nonempty c hcov a ?_, hout⟩
    exact fun p hp => mem_model_of_isOutwardNormalAt (hout p hp)
  · rintro ⟨a, -, hout⟩ i y hy h0 v hv
    have hcen : ∀ y' ∈ (c i).U, cenC (c i) N y' = a := fun y' hy' =>
      (cen_of_isOutwardNormalAt (hout _ ((c i).mapsTo hy'))).1
    have hU : (c i).U ∈ 𝓝 y := (c i).isOpen.mem_nhds hy
    have hz : fderiv ℝ (fun y => (cenC (c i) N y).z) y = 0 := by
      have : (fun y => (cenC (c i) N y).z) =ᶠ[𝓝 y] fun _ => a.z := by
        filter_upwards [hU] with y' hy' using by rw [hcen y' hy']
      rw [this.fderiv_eq, fderiv_const_apply]
    have ht : fderiv ℝ (fun y => (cenC (c i) N y).t) y = 0 := by
      have : (fun y => (cenC (c i) N y).t) =ᶠ[𝓝 y] fun _ => a.t := by
        filter_upwards [hU] with y' hy' using by rw [hcen y' hy']
      rw [this.fderiv_eq, fderiv_const_apply]
    have hdt := dt0_chart hN.unit (hN.normal i) (hN.contDiff i) hy h0 hv
    rw [ht, hz, zero_apply, zero_apply, smul_zero, rip,
      inner_zero_left, Complex.zero_re, zero_sub] at hdt
    have hc : 0 < Real.cos (tiltC (c i) N y) := by
      rw [tiltC, cos_tiltOf (hN.unit _ ((c i).mapsTo hy))]; exact norm_pos_iff.mpr h0
    refine ⟨by rw [hz]; rfl, ?_⟩
    have hc2 : Real.cos (tiltC (c i) N y) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp (neg_eq_zero.mp hdt.symm)).resolve_left hc2

end PansuC2
