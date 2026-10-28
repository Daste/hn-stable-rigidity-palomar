/-
T1, step 2c: the graph chart of a `LocalGraph` and its properties.

For local graph data `L` at `p ∈ ∂Ω` (defining function `ρ`):
* on the box, `p + A(y, s) ∈ Ω ↔ s < g(y)` (`mem_iff`) and `p + A(y, s) ∈ ∂Ω ↔ s = g(y)`
  (`frontier_iff`);
* `L.chart : C2Chart E ∂Ω`, `φ(y) = p + A(y, g(y))` on `B_δ`, injective (`injOn_φ`);
* `unitN ρ` is a `ChartNormal` of the chart (`chartNormal`);
* `det[A(a, β), ∂φ] = ν_t (β − dg(a))` (`detCol_A`) and the orientation of the chart relative to
  `unitN ρ` is `sgn ν_t` (`orientC_chart`), so `ε det[A(a,β), ∂φ] = |ν_t| (β − dg(a))`.
-/
module

public import PansuC2.T1.GraphChart

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E}
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)} {p : StableRigidity.Heis n}

namespace LocalGraph

variable (L : LocalGraph b ρ O p)

lemma Aν_line (y : E) (s : ℝ) :
    Aν b L.ν (y, s) = Aν b L.ν (y, 0) + s • L.ν := by
  rw [show ((y, s) : E × ℝ) = (y, 0) + s • ((0 : E), (1 : ℝ)) by
    refine Prod.ext ?_ ?_ <;> simp, map_add, map_smul, Aν_zero_one]

lemma hasDerivAt_line (hD : IsDefFun Ω ρ O) (y : E) (s : ℝ) :
    HasDerivAt (fun s => ρ (p + Aν b L.ν (y, s))) (fderiv ℝ ρ (p + Aν b L.ν (y, s)) L.ν) s := by
  have hl : HasDerivAt (fun s : ℝ => p + Aν b L.ν (y, s)) L.ν s := by
    have : (fun s : ℝ => p + Aν b L.ν (y, s)) = fun s => (p + Aν b L.ν (y, 0)) + s • L.ν := by
      funext s; rw [L.Aν_line y s, add_assoc]
    rw [this]
    simpa using ((hasDerivAt_id s).smul_const L.ν).const_add (p + Aν b L.ν (y, 0))
  exact (hD.differentiable _).hasFDerivAt.comp_hasDerivAt s hl

lemma strictMonoOn (hD : IsDefFun Ω ρ O) {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ) :
    StrictMonoOn (fun s => ρ (p + Aν b L.ν (y, s))) (Ioo (-L.η) L.η) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun s _ => (L.hasDerivAt_line hD y s).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Ioo] at hs
  rw [(L.hasDerivAt_line hD y s).deriv]
  exact L.deriv_pos y hy s (abs_lt.mpr hs)

lemma g_mem {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ) : L.g y ∈ Ioo (-L.η) L.η :=
  abs_lt.mp (L.g_lt y hy)

lemma mem_iff (hD : IsDefFun Ω ρ O) {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ) {s : ℝ}
    (hs : |s| < L.η) : p + Aν b L.ν (y, s) ∈ Ω ↔ s < L.g y := by
  have hO := L.box_O y hy s hs
  have hmem : p + Aν b L.ν (y, s) ∈ Ω ↔ ρ (p + Aν b L.ν (y, s)) < 0 := by
    constructor
    · intro h
      have : p + Aν b L.ν (y, s) ∈ Ω ∩ O := ⟨h, hO⟩
      rw [hD.inter_eq] at this
      exact this.2
    · intro h
      have : p + Aν b L.ν (y, s) ∈ {x ∈ O | ρ x < 0} := ⟨hO, h⟩
      rw [← hD.inter_eq] at this
      exact this.1
  rw [hmem]
  have h0 := L.zero y hy
  have := (L.strictMonoOn hD hy).lt_iff_lt (abs_lt.mp hs) (L.g_mem hy)
  rw [h0] at this
  exact this

lemma frontier_iff (hD : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) {y : E}
    (hy : y ∈ Metric.ball (0 : E) L.δ) {s : ℝ} (hs : |s| < L.η) :
    p + Aν b L.ν (y, s) ∈ frontier Ω ↔ s = L.g y := by
  rw [hD.mem_frontier_iff hΩ (L.box_O y hy s hs)]
  have h0 := L.zero y hy
  have := (L.strictMonoOn hD hy).injOn.eq_iff (abs_lt.mp hs) (L.g_mem hy)
  rw [h0] at this
  exact this

/-- The graph parametrization `φ(y) = p + A(y, g(y))`. -/
def φ (y : E) : StableRigidity.Heis n := p + Aν b L.ν (y, L.g y)

lemma hasFDerivAt_g {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ) :
    HasFDerivAt L.g (fderiv ℝ L.g y) y :=
  ((L.g_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
    (by norm_num)).hasFDerivAt

lemma hasFDerivAt_φ {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ) :
    HasFDerivAt L.φ ((Aν b L.ν).comp ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ L.g y))) y := by
  have h1 : HasFDerivAt (fun y => ((y, L.g y) : E × ℝ))
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ L.g y)) y :=
    (hasFDerivAt_id y).prodMk (L.hasFDerivAt_g hy)
  exact ((Aν b L.ν).hasFDerivAt.comp y h1).const_add p

lemma fderiv_φ_apply {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ) (v : E) :
    fderiv ℝ L.φ y v = Aν b L.ν (v, fderiv ℝ L.g y v) := by
  rw [(L.hasFDerivAt_φ hy).fderiv]
  rfl

lemma fderiv_φ_basis {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ)
    (j : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) :
    fderiv ℝ L.φ y (b j) =
      ((eV j : EuclideanSpace ℂ (Fin n)), (0 : ℝ)) + fderiv ℝ L.g y (b j) • L.ν := by
  rw [L.fderiv_φ_apply hy, Aν_apply, Rz_basis]
  refine Prod.ext ?_ ?_ <;> simp

lemma injOn_φ : InjOn L.φ (Metric.ball (0 : E) L.δ) := by
  intro y _ y' _ h
  have h' : Aν b L.ν (y, L.g y) = Aν b L.ν (y', L.g y') := add_left_cancel h
  have := (AνEquiv (b := b) L.ν L.ν2).injective h'
  exact congrArg Prod.fst this

/-- The graph chart `φ : B_δ → ∂Ω`. -/
def chart (hD : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) : C2Chart E (frontier Ω) where
  U := Metric.ball 0 L.δ
  φ := L.φ
  isOpen := Metric.isOpen_ball
  contDiff := by
    have : ContDiffOn ℝ 2 (fun y => ((y, L.g y) : E × ℝ)) (Metric.ball 0 L.δ) :=
      contDiffOn_id.prodMk L.g_cd
    exact contDiffOn_const.add ((Aν b L.ν).contDiff.comp_contDiffOn this)
  immersion := by
    intro y hy v w hvw
    rw [(L.hasFDerivAt_φ hy).fderiv] at hvw
    have := (AνEquiv (b := b) L.ν L.ν2).injective hvw
    exact congrArg Prod.fst this
  mapsTo := fun y hy => (L.frontier_iff hD hΩ hy (L.g_lt y hy)).mpr rfl
  nhds_image := by
    intro y hy W hW
    obtain ⟨W', hW'sub, hW'o, hyW'⟩ := mem_nhds_iff.mp (inter_mem hW (Metric.isOpen_ball.mem_nhds hy))
    let e := AνEquiv (b := b) L.ν L.ν2
    let G : Set (StableRigidity.Heis n) :=
      (fun x => e.symm (x - p)) ⁻¹' (W' ×ˢ Ioo (-L.η) L.η)
    have hGo : IsOpen G :=
      (hW'o.prod isOpen_Ioo).preimage (e.symm.continuous.comp (continuous_id.sub continuous_const))
    have hsymm : ∀ q : E × ℝ, e.symm (p + Aν b L.ν q - p) = q := by
      intro q
      rw [add_sub_cancel_left]
      exact e.symm_apply_apply q
    have hyG : L.φ y ∈ G := by
      show e.symm (p + Aν b L.ν (y, L.g y) - p) ∈ W' ×ˢ Ioo (-L.η) L.η
      rw [hsymm]
      exact ⟨hyW', L.g_mem hy⟩
    refine mem_nhdsWithin.mpr ⟨G, hGo, hyG, ?_⟩
    rintro x ⟨hxG, hxS⟩
    have hx : x = p + Aν b L.ν (e.symm (x - p)) := by
      have : Aν b L.ν (e.symm (x - p)) = x - p := e.apply_symm_apply (x - p)
      rw [this]; abel
    obtain ⟨hq1, hq2⟩ := hxG
    set q := e.symm (x - p)
    have hq1U : q.1 ∈ Metric.ball (0 : E) L.δ := (hW'sub hq1).2
    have hs : |q.2| < L.η := abs_lt.mpr hq2
    have hxq : x = p + Aν b L.ν (q.1, q.2) := hx
    rw [hxq] at hxS
    have hq2g := (L.frontier_iff hD hΩ hq1U hs).mp hxS
    refine ⟨q.1, (hW'sub hq1).1, ?_⟩
    show p + Aν b L.ν (q.1, L.g q.1) = x
    rw [hxq, hq2g]

@[simp] lemma chart_U (hD : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) :
    (L.chart hD hΩ).U = Metric.ball 0 L.δ := rfl

@[simp] lemma chart_φ (hD : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) : (L.chart hD hΩ).φ = L.φ := rfl

/-- The unit normal of `ρ` is a unit normal of the graph chart. -/
theorem chartNormal (hD : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) :
    ChartNormal (L.chart hD hΩ) (unitN ρ) where
  unit := fun q hq => unitN_unit (hD.fderiv_ne q (hD.frontier_subset hq))
  normal := by
    intro y hy v
    show g1pair (ofProd (L.φ y)) (unitN ρ (L.φ y)) (fderiv ℝ L.φ y v) = 0
    rw [g1pair_unitN]
    have hzero : fderiv ℝ (ρ ∘ L.φ) y = 0 := by
      have : (ρ ∘ L.φ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with y' hy'
        exact L.zero y' hy'
      rw [this.fderiv_eq]
      exact fderiv_const_apply 0
    have hchain : fderiv ℝ (ρ ∘ L.φ) y = (fderiv ℝ ρ (L.φ y)).comp (fderiv ℝ L.φ y) :=
      fderiv_comp y (hD.differentiable _) (L.hasFDerivAt_φ hy).differentiableAt
    have := congrArg (fun T : E →L[ℝ] ℝ => T v) (hchain.symm.trans hzero)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, _root_.zero_apply] at this
    rw [this, mul_zero]
  contDiff := by
    intro y hy
    have hφy : L.φ y ∈ frontier Ω := (L.chart hD hΩ).mapsTo hy
    have hφc : ContDiffAt ℝ 1 L.φ y :=
      (((L.chart hD hΩ).contDiff.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le
        (by norm_num))
    exact ((contDiffAt_unitN hD.contDiff (hD.fderiv_ne _ (hD.frontier_subset hφy))).comp y
      hφc).contDiffWithinAt

/-- `det[A(a, β), ∂_1 φ, …, ∂_{2n} φ] = ν_t (β − dg(a))`. -/
theorem detCol_A {y : E} (hy : y ∈ Metric.ball (0 : E) L.δ) (a : E) (β : ℝ) :
    detCol (fun j => fderiv ℝ L.φ y (b j)) (Aν b L.ν (a, β)) =
      L.ν.2 * (β - fderiv ℝ L.g y a) := by
  have hdg : fderiv ℝ L.g y a = ∑ j, b.repr a j * fderiv ℝ L.g y (b j) := by
    conv_lhs => rw [← b.sum_repr a]
    simp only [map_sum, map_smul, smul_eq_mul]
  have h1 : ((a, β) : E × ℝ) = ∑ j, b.repr a j • ((b j, fderiv ℝ L.g y (b j)) : E × ℝ) +
      (β - fderiv ℝ L.g y a) • ((0 : E), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, b.sum_repr a]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one, hdg]
      ring
  have hdec : Aν b L.ν (a, β) =
      ∑ j, b.repr a j • fderiv ℝ L.φ y (b j) + (β - fderiv ℝ L.g y a) • L.ν := by
    rw [h1, map_add, map_sum, map_smul, Aν_zero_one]
    simp only [map_smul, L.fderiv_φ_apply hy]
  rw [hdec, detCol_decomp]
  have hw : (fun j => fderiv ℝ L.φ y (b j)) =
      fun j => ((eV j : EuclideanSpace ℂ (Fin n)), (0 : ℝ)) + fderiv ℝ L.g y (b j) • L.ν :=
    funext fun j => L.fderiv_φ_basis hy j
  rw [hw, detCol_shear]
  ring

/-- The orientation of the graph chart relative to `unitN ρ` is `sgn ν_t`. -/
theorem orientC_chart (hD : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) {y : E}
    (hy : y ∈ Metric.ball (0 : E) L.δ) :
    orientC (L.chart hD hΩ) (unitN ρ) b y = ((SignType.sign L.ν.2 : SignType) : ℝ) := by
  have h1 := detCol_chart (L.chartNormal hD hΩ) b hy L.ν
  have h2 : detCol (fun j => fderiv ℝ (L.chart hD hΩ).φ y (b j)) L.ν = L.ν.2 := by
    have := L.detCol_A hy 0 1
    rw [Aν_zero_one, map_zero, sub_zero, mul_one] at this
    exact this
  have hφy : L.φ y ∈ frontier Ω := (L.chart hD hΩ).mapsTo hy
  have h3 : 0 < g1Lin ((L.chart hD hΩ).φ y) (unitN ρ ((L.chart hD hΩ).φ y)) L.ν := by
    rw [g1Lin_apply, chart_φ, g1pair_unitN]
    refine mul_pos (inv_pos.mpr (frameNorm_pos (rawN_ne_zero
      (hD.fderiv_ne _ (hD.frontier_subset hφy))))) ?_
    exact L.deriv_pos y hy (L.g y) (L.g_lt y hy)
  have h4 : chartDet (L.chart hD hΩ) (unitN ρ) b y =
      (g1Lin ((L.chart hD hΩ).φ y) (unitN ρ ((L.chart hD hΩ).φ y)) L.ν)⁻¹ * L.ν.2 := by
    rw [← h2, h1]
    field_simp
  unfold orientC
  rw [h4, sign_mul, sign_pos (inv_pos.mpr h3)]
  simp

/-- `ε det[A(a, β), ∂φ] = |ν_t| (β − dg(a))`. -/
theorem orient_detCol_A (hD : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) {y : E}
    (hy : y ∈ Metric.ball (0 : E) L.δ) (a : E) (β : ℝ) :
    orientC (L.chart hD hΩ) (unitN ρ) b y *
        detCol (fun j => fderiv ℝ (L.chart hD hΩ).φ y (b j)) (Aν b L.ν (a, β)) =
      |L.ν.2| * (β - fderiv ℝ L.g y a) := by
  rw [L.orientC_chart hD hΩ hy, chart_φ, L.detCol_A hy, ← mul_assoc, sign_mul_self]

end LocalGraph

end PansuC2
