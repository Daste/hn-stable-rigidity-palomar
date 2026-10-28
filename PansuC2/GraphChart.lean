/-
CKL-JS Corollary 2.2 (CKL-JS §2, "Graph coordinates"): vertical graph charts `t = f(z)`.

A vertical graph chart is a chart `ch : C2Chart V S` (chart space `E = V ≅ ℝ^{2n}`) with
`ch.φ z = (z, f z)`; the basis of `V` is the orthonormal basis `eV`. With `G = ∇f + Jz`, `g = |G|`:
* `cofG_graph`: the cofactor vector of the chart is `G` (CKL-JS §2: `G_ι = ±(∇f + Jz)`), and
  `cofV_graph`: `v_ι = f` (`v dx = t dz`);
* `graph_normal`: every unit normal is `N = σ(−G, 1)/√(1+g²)` in frame coordinates (`= σ(T − G)/√(1+g²)`),
  `σ = sgn N_T = ±1`, constant on connected chart domains (`graph_sign_const`);
  `cos u = |N_H| = g/√(1+g²)`, `α = σ/g`, `ν_H = −σG/g`; `σ₁ = √(1+g²) dz` (`graph_gram_det`) and
  `σ_H = g dz` (`graph_sigmaH`); the characteristic set is `{G = 0}`;
* CKL-JS Corollary 2.2: `DG − DGᵀ = 2J` (`graph_DG_antisymm`) and `rank DG ≥ n` (`graph_rank_DG`).
-/
module

public import PansuC2.ChartFunctionals

@[expose] public section

open Complex Filter Topology Set Matrix

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

/-- The (real) gradient `∇f(z) = Σ_a ∂_{e_a} f(z) e_a` of `f : V → ℝ`. -/
def gradE (f : V → ℝ) (z : V) : V := ∑ a, fderiv ℝ f z (eV a) • eV a

lemma rip_gradE (f : V → ℝ) (z v : V) : rip (gradE f z) v = fderiv ℝ f z v := by
  have hv : v = ∑ a, rip (eV a) v • eV a := by
    simp only [rip_eq_real_inner]; exact ((eV (V := V)).sum_repr' v).symm
  conv_rhs => rw [hv]
  simp only [gradE, rip_sum_left, rip_rsmul_left, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rip_comm]; ring

/-- `G = ∇f + Jz` (CKL-JS §2, graph coordinates; `J` = multiplication by `i`). -/
def graphG (f : V → ℝ) (z : V) : V := gradE f z + I • z

lemma eV_orthonormal (k j : Fin 𝔪) : rip (eV k) (eV j) = if k = j then 1 else 0 := by
  rw [rip_eq_real_inner]; exact orthonormal_iff_ite.mp (eV (V := V)).orthonormal k j

/-- The determinant in graph coordinates: with `w_j = (e_j, β e_j)`,
`det[(x, s), w_1, …, w_{2n}] = s − β x`. -/
lemma detCol_graph (β : V →ₗ[ℝ] ℝ) (x : V) (s : ℝ) :
    detCol (fun j => ((eV j : V), β (eV j))) (x, s) = s - β x := by
  set w : Fin 𝔪 → V × ℝ := fun j => ((eV j : V), β (eV j))
  have hx : x = ∑ a, rip (eV a) x • eV a := by
    simp only [rip_eq_real_inner]; exact ((eV (V := V)).sum_repr' x).symm
  have hdec : ((x, s) : V × ℝ) = ∑ a, rip (eV a) x • w a + ((0 : V), s - β x) := by
    have hβ : β x = ∑ a, rip (eV a) x * β (eV a) := by
      conv_lhs => rw [hx]
      simp [map_sum, map_smul]
    ext
    · simp only [w, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, add_zero]; exact hx
    · simp only [w, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]; rw [← hβ]; ring
  have h01 : detCol w ((0 : V), 1) = 1 := by
    rw [detCol_apply, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hz : ∀ i : Fin 𝔪, coordMat (vecCons ((0 : V), (1 : ℝ)) w) i.succ 0 = 0 := by
      intro i; simp [coordMat]
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
      one_mul, Fin.succAbove_zero]
    have h1 : coordMat (vecCons ((0 : V), (1 : ℝ)) w) 0 0 = 1 := by simp [coordMat]
    rw [h1, one_mul]
    have : (coordMat (vecCons ((0 : V), (1 : ℝ)) w)).submatrix Fin.succ Fin.succ = 1 := by
      ext k j
      simp only [Matrix.submatrix_apply, coordMat_succ, Matrix.cons_val_succ, w, eV_orthonormal,
        Matrix.one_apply]
    rw [this, Matrix.det_one]
  have hs : ((0 : V), s - β x) = (s - β x) • ((0 : V), (1 : ℝ)) := by ext <;> simp
  rw [hdec, map_add, map_sum, hs, map_smul, h01]
  simp [detCol_self]

variable {S : Set (V × ℝ)}

/-- A vertical graph chart: `ch.φ z = (z, f z)`. -/
def IsGraphChart (ch : C2Chart V S) (f : V → ℝ) : Prop := ch.φ = fun z => (z, f z)

variable {ch : C2Chart V S} {f : V → ℝ}

omit [FiniteDimensional ℂ V] in
lemma IsGraphChart.contDiffOn (hg : IsGraphChart ch f) : ContDiffOn ℝ 2 f ch.U := by
  have := ch.contDiff.snd
  rw [hg] at this; exact this

omit [FiniteDimensional ℂ V] in
lemma IsGraphChart.differentiableAt (hg : IsGraphChart ch f) {z : V} (hz : z ∈ ch.U) :
    DifferentiableAt ℝ f z :=
  (hg.contDiffOn.contDiffAt (ch.isOpen.mem_nhds hz)).differentiableAt (by norm_num)

omit [FiniteDimensional ℂ V] in
lemma IsGraphChart.fderiv_apply (hg : IsGraphChart ch f) {z : V} (hz : z ∈ ch.U) (v : V) :
    fderiv ℝ ch.φ z v = (v, fderiv ℝ f z v) := by
  rw [hg]
  have h : HasFDerivAt (fun z => (z, f z))
      ((ContinuousLinearMap.id ℝ V).prod (fderiv ℝ f z)) z :=
    (hasFDerivAt_id z).prodMk (hg.differentiableAt hz).hasFDerivAt
  rw [h.fderiv]; rfl

lemma IsGraphChart.detCol (hg : IsGraphChart ch f) {z : V} (hz : z ∈ ch.U) (x : V) (s : ℝ) :
    detCol (fun j => fderiv ℝ ch.φ z (eV.toBasis j)) (x, s) = s - fderiv ℝ f z x := by
  have : (fun j => fderiv ℝ ch.φ z (eV.toBasis j)) =
      fun j => ((eV j : V), (fderiv ℝ f z : V →ₗ[ℝ] ℝ) (eV j)) := by
    funext j; rw [OrthonormalBasis.coe_toBasis, hg.fderiv_apply hz]; rfl
  rw [this, detCol_graph]; rfl

/-- In a vertical graph chart the cofactor vector is `G = ∇f + Jz` (CKL-JS §2, after
the chart densities of perimeter and volume: `G_ι = ±(∇f + Jz)`, here with sign `+`). -/
theorem cofG_graph (hg : IsGraphChart ch f) {z : V} (hz : z ∈ ch.U) :
    cofG eV.toBasis ch.φ z = graphG f z := by
  have h : ∀ a, (coordMat (vecCons (hor (ch.φ z) (eV a))
      fun j => fderiv ℝ ch.φ z (eV.toBasis j))).det =
      -(rip (I • z) (eV a)) - fderiv ℝ f z (eV a) := by
    intro a
    rw [← detCol_apply]
    have : hor (ch.φ z) (eV a) = ((eV a : V), -rip (I • z) (eV a)) := by
      rw [hg]; simp [hor]
    rw [this, hg.detCol hz]
  simp only [cofG, h, neg_sub, sub_neg_eq_add]
  simp only [graphG, gradE, add_smul, Finset.sum_add_distrib]
  congr 1
  conv_rhs => rw [← (eV (V := V)).sum_repr' (I • z)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rip_eq_real_inner, real_inner_comm]

/-- In a vertical graph chart the volume density is `v_ι = f` (`v dx = t dz`). -/
theorem cofV_graph (hg : IsGraphChart ch f) {z : V} (hz : z ∈ ch.U) :
    cofV eV.toBasis ch.φ z = f z := by
  have : (Matrix.of fun k j => rip (eV k) (fderiv ℝ ch.φ z (eV.toBasis j)).1) = 1 := by
    ext k j
    simp [OrthonormalBasis.coe_toBasis, hg.fderiv_apply hz, eV_orthonormal, Matrix.one_apply]
  rw [cofV, this, Matrix.det_one, mul_one, hg]

/-! ### CKL-JS Corollary 2.2: normal, tilt, area densities -/

variable {N : V × ℝ → V × ℝ}

lemma rip_graphG (f : V → ℝ) (z v : V) :
    rip (graphG f z) v = fderiv ℝ f z v + rip (I • z) v := by
  rw [graphG, rip_add_left, rip_gradE]

/-- CKL-JS Corollary 2.2, the normal: `N_H = −N_T G` and `N_T² (1 + g²) = 1`. -/
theorem graph_normal (hg : IsGraphChart ch f) (hN : ChartNormal ch N) {z : V} (hz : z ∈ ch.U) :
    (N (ch.φ z)).1 = -(N (ch.φ z)).2 • graphG f z ∧
      (N (ch.φ z)).2 ^ 2 * (1 + ‖graphG f z‖ ^ 2) = 1 := by
  set M := N (ch.φ z)
  have horth : ∀ v, rip (M.1 + M.2 • graphG f z) v = 0 := by
    intro v
    have := hN.normal z hz v
    rw [g1pair_eq, hg.fderiv_apply hz] at this
    rw [rip_add_left, rip_rsmul_left, rip_graphG]
    have hφ : (ch.φ z).1 = z := by rw [hg]
    simp only [Θc, hφ] at this
    linarith
  have h0 : M.1 + M.2 • graphG f z = 0 := by
    have := horth (M.1 + M.2 • graphG f z)
    rwa [rip_self, sq_eq_zero_iff, norm_eq_zero] at this
  have h1 : M.1 = -M.2 • graphG f z := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
  refine ⟨h1, ?_⟩
  have hu := hN.unit _ (ch.mapsTo hz)
  change ‖M.1‖ ^ 2 + M.2 ^ 2 = 1 at hu
  rw [h1, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs] at hu
  linarith

/-- CKL-JS Corollary 2.2: `N = σ(T − G)/√(1+g²)`, i.e. in frame coordinates
`N = (−σ G/√(1+g²), σ/√(1+g²))`, with `σ = ±1` (`σ = sgn N_T`). -/
theorem graph_normal_eq (hg : IsGraphChart ch f) (hN : ChartNormal ch N) {z : V}
    (hz : z ∈ ch.U) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      N (ch.φ z) = (-(σ / Real.sqrt (1 + ‖graphG f z‖ ^ 2)) • graphG f z,
        σ / Real.sqrt (1 + ‖graphG f z‖ ^ 2)) := by
  obtain ⟨h1, h2⟩ := graph_normal hg hN hz
  set q := Real.sqrt (1 + ‖graphG f z‖ ^ 2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqq : q ^ 2 = 1 + ‖graphG f z‖ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨(N (ch.φ z)).2 * q, ?_, ?_⟩
  · have : ((N (ch.φ z)).2 * q) ^ 2 = 1 := by rw [mul_pow, hqq, h2]
    exact mul_self_eq_one_iff.mp (by rw [← sq]; exact this)
  · have : (N (ch.φ z)).2 * q / q = (N (ch.φ z)).2 := by field_simp
    rw [this]
    exact Prod.ext h1 rfl

/-- Conversely `(−G, 1)/√(1+g²)` is a `g₁`-unit normal of the graph chart. -/
theorem graph_normal_vec (hg : IsGraphChart ch f) {z : V} (hz : z ∈ ch.U) (v : V) :
    let q := Real.sqrt (1 + ‖graphG f z‖ ^ 2)
    g1pair (Heis.ofProd (ch.φ z)) (-(1 / q) • graphG f z, 1 / q) (fderiv ℝ ch.φ z v) = 0 ∧
      ‖(-(1 / q) • graphG f z)‖ ^ 2 + (1 / q) ^ 2 = 1 := by
  intro q
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqq : q ^ 2 = 1 + ‖graphG f z‖ ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · rw [g1pair_eq, hg.fderiv_apply hz]
    have hφ : (ch.φ z).1 = z := by rw [hg]
    simp only [Θc, hφ, rip_rsmul_left, rip_graphG]
    ring
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, div_pow, hqq]
    field_simp
    ring

/-- CKL-JS Corollary 2.2: `cos u = |N_H| = g/√(1+g²)`. -/
theorem graph_cos_tilt (hg : IsGraphChart ch f) (hN : ChartNormal ch N) {z : V}
    (hz : z ∈ ch.U) :
    ‖(N (ch.φ z)).1‖ = ‖graphG f z‖ / Real.sqrt (1 + ‖graphG f z‖ ^ 2) := by
  obtain ⟨σ, hσ, h⟩ := graph_normal_eq hg hN hz
  have hq : 0 < Real.sqrt (1 + ‖graphG f z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  rw [h, norm_smul, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos hq, hσ1]
  ring

/-- CKL-JS Corollary 2.2: the characteristic set is `{G = 0}`: `N_H(φ z) = 0 ⇔ G(z) = 0`. -/
theorem graph_char_iff (hg : IsGraphChart ch f) (hN : ChartNormal ch N) {z : V}
    (hz : z ∈ ch.U) : (N (ch.φ z)).1 = 0 ↔ graphG f z = 0 := by
  rw [← norm_eq_zero, graph_cos_tilt hg hN hz, ← norm_eq_zero (a := graphG f z)]
  have hq : 0 < Real.sqrt (1 + ‖graphG f z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right hq.ne', Or.inl⟩

/-- CKL-JS Corollary 2.2: `α = N_T/|N_H| = σ/g` and `ν_H = N_H/|N_H| = −σ G/g` at noncharacteristic
points, `σ = ±1`. -/
theorem graph_alpha_nu (hg : IsGraphChart ch f) (hN : ChartNormal ch N) {z : V} (hz : z ∈ ch.U)
    (hG : graphG f z ≠ 0) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (N (ch.φ z)).2 / ‖(N (ch.φ z)).1‖ = σ / ‖graphG f z‖ ∧
      ‖(N (ch.φ z)).1‖⁻¹ • (N (ch.φ z)).1 = -(σ / ‖graphG f z‖) • graphG f z := by
  obtain ⟨σ, hσ, h⟩ := graph_normal_eq hg hN hz
  have hc := graph_cos_tilt hg hN hz
  have hq : 0 < Real.sqrt (1 + ‖graphG f z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hg0 : 0 < ‖graphG f z‖ := norm_pos_iff.mpr hG
  refine ⟨σ, hσ, ?_, ?_⟩
  · rw [hc, h]; field_simp
  · rw [hc, h, smul_smul]; congr 1; field_simp

/-- CKL-JS Corollary 2.2: `σ₁ = √(1+g²) dz`: the `g₁`-Gram determinant of the graph chart is `1 + g²`. -/
theorem graph_gram_det (hg : IsGraphChart ch f) (hN : ChartNormal ch N) {z : V} (hz : z ∈ ch.U) :
    (gramC ch eV.toBasis z).det = 1 + ‖graphG f z‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := graph_normal hg hN hz
  rw [← chartDet_sq hN eV.toBasis hz, chartDet, ofFrameC, hg.detCol hz]
  have hφ : (ch.φ z).1 = z := by rw [hg]
  have hr : rip (I • (ch.φ z).1) (N (ch.φ z)).1 + fderiv ℝ f z (N (ch.φ z)).1 =
      rip (graphG f z) (N (ch.φ z)).1 := by
    rw [rip_graphG, hφ]; ring
  have : (N (ch.φ z)).2 - rip (I • (ch.φ z).1) (N (ch.φ z)).1 - fderiv ℝ f z (N (ch.φ z)).1 =
      (N (ch.φ z)).2 * (1 + ‖graphG f z‖ ^ 2) := by
    rw [sub_sub, hr, h1, rip_rsmul_right, rip_self]; ring
  rw [this, mul_pow, sq (1 + _), ← mul_assoc, h2, one_mul]

/-- CKL-JS Corollary 2.2: `σ_H = g dz`: the `σ_H` chart density of a graph chart is `|G|`. -/
theorem graph_sigmaH (hg : IsGraphChart ch f) (hN : ChartNormal ch N) {z : V} (hz : z ∈ ch.U) :
    sigmaHDensity ch N eV.toBasis z = ‖graphG f z‖ := by
  rw [← norm_cofG_chart hN eV.toBasis hz, cofG_graph hg hz]

lemma continuousOn_graphG (hg : IsGraphChart ch f) : ContinuousOn (graphG f) ch.U := by
  have hD : ContinuousOn (fderiv ℝ f) ch.U :=
    hg.contDiffOn.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)
  refine ContinuousOn.add ?_ (continuous_const_smul I).continuousOn
  exact continuousOn_finsetSum _ fun a _ => (hD.clm_apply continuousOn_const).smul continuousOn_const

/-- CKL-JS Corollary 2.2: `σ = sgn N_T` is constant on a connected chart domain:
`N_T = 1/√(1+g²)` throughout, or `N_T = −1/√(1+g²)` throughout. -/
theorem graph_sign_const (hg : IsGraphChart ch f) (hN : ChartNormal ch N)
    (hU : IsPreconnected ch.U) :
    (∀ z ∈ ch.U, (N (ch.φ z)).2 = 1 / Real.sqrt (1 + ‖graphG f z‖ ^ 2)) ∨
      (∀ z ∈ ch.U, (N (ch.φ z)).2 = -(1 / Real.sqrt (1 + ‖graphG f z‖ ^ 2))) := by
  have hc1 : ContinuousOn (fun z => (N (ch.φ z)).2) ch.U := hN.contDiff.continuousOn.snd
  have hc2 : ContinuousOn (fun z => 1 / Real.sqrt (1 + ‖graphG f z‖ ^ 2)) ch.U := by
    refine continuousOn_const.div ((continuousOn_const.add
      ((continuousOn_graphG hg).norm.pow 2)).sqrt) fun z _ => ?_
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : EqOn ((fun z => (N (ch.φ z)).2) ^ 2)
      ((fun z => 1 / Real.sqrt (1 + ‖graphG f z‖ ^ 2)) ^ 2) ch.U := by
    intro z hz
    have h2 := (graph_normal hg hN hz).2
    simp only [Pi.pow_apply, div_pow, one_pow]
    rw [Real.sq_sqrt (by positivity)]
    field_simp; linarith
  rcases hU.eq_or_eq_neg_of_sq_eq hc1 hc2 hsq fun _ =>
      (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne' with h | h
  · exact Or.inl fun z hz => h hz
  · exact Or.inr fun z hz => h hz

/-! ### CKL-JS Corollary 2.2: `DG − DGᵀ = 2J`, `rank DG ≥ n` -/

lemma rip_fderiv_graphG (hg : IsGraphChart ch f) {z : V} (hz : z ∈ ch.U) (v w : V) :
    rip (fderiv ℝ (graphG f) z v) w = fderiv ℝ (fderiv ℝ f) z v w + rip (I • v) w := by
  have hf : ContDiffAt ℝ 2 f z := hg.contDiffOn.contDiffAt (ch.isOpen.mem_nhds hz)
  have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsum : HasFDerivAt (gradE f)
      (∑ a, ((fderiv ℝ f z).comp (0 : V →L[ℝ] V) +
        (fderiv ℝ (fderiv ℝ f) z).flip (eV a)).smulRight (eV a)) z := by
    unfold gradE
    exact HasFDerivAt.fun_sum fun a _ =>
      (hf2.clm_apply (hasFDerivAt_const (eV a) z)).smul_const (eV a)
  have hG : HasFDerivAt (graphG f) (∑ a, ((fderiv ℝ f z).comp (0 : V →L[ℝ] V) +
        (fderiv ℝ (fderiv ℝ f) z).flip (eV a)).smulRight (eV a) +
      I • ContinuousLinearMap.id ℝ V) z :=
    hsum.add ((hasFDerivAt_id z).const_smul I)
  rw [hG.fderiv]
  simp only [_root_.add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    _root_.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq,
    rip_add_left, rip_sum_left, rip_rsmul_left]
  congr 1
  have hw : w = ∑ a, rip (eV a) w • eV a := by
    simp only [rip_eq_real_inner]; exact ((eV (V := V)).sum_repr' w).symm
  conv_rhs => rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rip_comm]; ring

/-- CKL-JS Corollary 2.2: `DG − DGᵀ = 2J`, i.e. `⟨DG v, w⟩ − ⟨DG w, v⟩ = 2⟨Jv, w⟩`. -/
theorem graph_DG_antisymm (hg : IsGraphChart ch f) {z : V} (hz : z ∈ ch.U) (v w : V) :
    rip (fderiv ℝ (graphG f) z v) w - rip (fderiv ℝ (graphG f) z w) v = 2 * rip (I • v) w := by
  have hf : ContDiffAt ℝ 2 f z := hg.contDiffOn.contDiffAt (ch.isOpen.mem_nhds hz)
  have hsym := hf.isSymmSndFDerivAt (by simp [minSmoothness])
  rw [rip_fderiv_graphG hg hz, rip_fderiv_graphG hg hz, hsym v w, rip_I_left w v, rip_comm w]
  ring

/-- CKL-JS Corollary 2.2: `rank DG ≥ n` everywhere (`2n = rank(2J) ≤ 2 rank DG`). -/
theorem graph_rank_DG (hg : IsGraphChart ch f) {z : V} (hz : z ∈ ch.U) :
    Module.finrank ℂ V ≤
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (graphG f) z : V →ₗ[ℝ] V)) := by
  set A : V →ₗ[ℝ] V := (fderiv ℝ (graphG f) z : V →ₗ[ℝ] V)
  have hAA : ∀ v, A v - LinearMap.adjoint A v = (2 : ℝ) • (I • v) := by
    intro v
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_sub_left, LinearMap.adjoint_inner_left, real_inner_smul_left, ← rip_eq_real_inner,
      ← rip_eq_real_inner, ← rip_eq_real_inner, rip_comm v]
    have := graph_DG_antisymm hg hz v w
    simp only [A, ContinuousLinearMap.coe_coe] at this ⊢
    linarith
  have htop : (⊤ : Submodule ℝ V) ≤ LinearMap.range A ⊔ LinearMap.range (LinearMap.adjoint A) := by
    intro x _
    have hx : x = A ((-(1 / 2 : ℝ)) • (I • x)) - LinearMap.adjoint A ((-(1 / 2 : ℝ)) • (I • x)) := by
      rw [hAA, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
      have : ((2 : ℝ) : ℂ) * I * ((-(1 / 2 : ℝ) : ℝ) : ℂ) * I = 1 := by
        push_cast; ring_nf; rw [I_sq]; ring
      rw [this, one_smul]
    rw [hx]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right ⟨_, rfl⟩)
  have h1 := Submodule.finrank_mono htop
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range A)
    (LinearMap.range (LinearMap.adjoint A))
  rw [LinearMap.finrank_range_adjoint, finrank_top, finrank_real_of_complex] at *
  omega

/-! ### Non-vacuity -/

omit [FiniteDimensional ℂ V] in
/-- The plane `t = 0` (`flatChart`) is a vertical graph chart (`f = 0`). -/
lemma isGraphChart_flatChart : IsGraphChart (flatChart (V := V)) fun _ => 0 := rfl

/-- On the plane `t = 0`, `G = Jz`: the only characteristic point is the origin. -/
example (z : V) : graphG (fun _ : V => (0 : ℝ)) z = I • z := by
  simp [graphG, gradE]

end PansuC2
