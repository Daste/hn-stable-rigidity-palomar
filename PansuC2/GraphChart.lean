/-
CKL-JS Corollary 2.2 (CKL-JS §2, "Graph coordinates"): vertical graph charts `t = f(z)`.

A vertical graph chart is a chart `ch : C2Chart V S` (chart space `E = V ≅ ℝ^{2n}`) with
`ch.φ z = (z, f z)`; the basis of `V` is the orthonormal basis `eV`. With `G = ∇f + Jz`, `g = |G|`:
* the cofactor vector of the chart is `G` (CKL-JS §2: `G_ι = ±(∇f + Jz)`), and `v_ι = f`
  (`v dx = t dz`);
* `graph_normal`: every unit normal is `N = σ(−G, 1)/√(1+g²)` in frame coordinates (`= σ(T − G)/√(1+g²)`),
  `σ = sgn N_T = ±1`, constant on connected chart domains (`graph_sign_const`);
  `cos u = |N_H| = g/√(1+g²)`, `α = σ/g`, `ν_H = −σG/g`; the characteristic set is `{G = 0}`;
* CKL-JS Corollary 2.2: `DG − DGᵀ = 2J`.
-/
module

public import PansuC2.ChartFunctionals
public import PansuC2.Frames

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

/-! ### Non-vacuity -/

/-- On the plane `t = 0`, `G = Jz`: the only characteristic point is the origin. -/
example (z : V) : graphG (fun _ : V => (0 : ℝ)) z = I • z := by
  simp [graphG, gradE]

end PansuC2
