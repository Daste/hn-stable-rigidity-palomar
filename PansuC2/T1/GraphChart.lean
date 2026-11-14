/-
T1, step 2b: local graph charts of the boundary of a domain with a defining function.

At a boundary point `p` of `Ω` (defining function `ρ` on `O`) choose a transversal vector `ν`
(`ν_t ≠ 0`, `dρ_p(ν) > 0`) and the linear isomorphism `A(y, s) = (Σ_j y_j e_j + s ν_z, s ν_t)` of
`E × ℝ` onto `ℂⁿ × ℝ` (`E` with basis `b`). By the implicit function theorem `ρ(p + A(y, s)) = 0` is a
`C²` graph `s = g(y)` near `0`; on a box `B_δ × (−η, η)` where `∂_s ρ(p + A(y,s)) > 0`,
`p + A(y, s) ∈ Ω ↔ s < g(y)` and `p + A(y,s) ∈ ∂Ω ↔ s = g(y)` (`LocalGraph`).
The graph chart `φ(y) = p + A(y, g(y))`, `y ∈ B_δ`, is a `C2Chart` of `∂Ω` (`LocalGraph.chart`), the
unit normal `unitN ρ` is a `ChartNormal` for it, the chart has orientation `sgn ν_t` relative to
`unitN ρ` (`orientC_chart`), and `det[A(a, β), ∂φ] = ν_t (β − dg(a))` (`detCol_chart_A`).
-/
module

public import PansuC2.GraphChart
public import PansuC2.T1.DefiningFunction
public import PansuC2.T1.Setup

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix

noncomputable section

namespace PansuC2

open Heis

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

/-- `det[ν, (e_1, 0) + d_1 ν, …, (e_{2n}, 0) + d_{2n} ν] = ν_t`. -/
lemma detCol_shear (ν : V × ℝ) (d : Fin 𝔪 → ℝ) :
    detCol (fun j => ((eV j : V), (0 : ℝ)) + d j • ν) ν = ν.2 := by
  classical
  set w0 : Fin 𝔪 → V × ℝ := fun j => ((eV j : V), (0 : ℝ))
  set B : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) ℝ := Matrix.of fun r c =>
    if r = c then 1 else if r = 0 then Fin.cases (motive := fun _ => ℝ) 0 d c else 0 with hB
  have hM : coordMat (vecCons ν fun j => w0 j + d j • ν) = coordMat (vecCons ν w0) * B := by
    ext r c
    simp only [Matrix.mul_apply, hB, Matrix.of_apply, Fin.sum_univ_succ]
    cases c using Fin.cases with
    | zero =>
      simp only [Fin.succ_ne_zero, ite_false, ite_true, mul_one, mul_zero, Finset.sum_const_zero,
        add_zero]
      cases r using Fin.cases <;> simp [coordMat]
    | succ j =>
      simp only [(Fin.succ_ne_zero j).symm, ite_false, ite_true, Fin.cases_succ, Fin.succ_inj,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      cases r using Fin.cases with
      | zero => simp [coordMat, w0]; ring
      | succ k => simp [coordMat, w0, rip_add_right, rip_rsmul_right]; ring
  have hBdet : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hB]
    · intro i j hij
      have hi : i ≠ 0 := fun h => by subst h; exact (Fin.not_lt_zero j) hij
      have hne : i ≠ j := (ne_of_lt (show j < i from hij)).symm
      simp [hB, hi, hne]
  have h0 : (coordMat (vecCons ν w0)).det = ν.2 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hz : ∀ j : Fin 𝔪, coordMat (vecCons ν w0) 0 j.succ = 0 := by
      intro j; simp [coordMat, w0]
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
      one_mul, Fin.succAbove_zero]
    have hsub : (coordMat (vecCons ν w0)).submatrix Fin.succ Fin.succ = 1 := by
      ext k j
      simp only [Matrix.submatrix_apply, coordMat_succ, Matrix.cons_val_succ, w0,
        Matrix.one_apply]
      rw [eV_orthonormal]
    rw [hsub, Matrix.det_one, mul_one]
    simp [coordMat]
  rw [detCol_apply, hM, Matrix.det_mul, hBdet, mul_one, h0]

/-- If `v = Σ_j a_j w_j + c ν`, then `det[v, w] = c det[ν, w]`. -/
lemma detCol_decomp (w : Fin 𝔪 → V × ℝ) (a : Fin 𝔪 → ℝ) (c : ℝ) (ν : V × ℝ) :
    detCol w (∑ j, a j • w j + c • ν) = c * detCol w ν := by
  rw [map_add, map_sum, map_smul]
  simp only [map_smul, detCol_self, smul_zero, Finset.sum_const_zero, zero_add, smul_eq_mul,
    mul_zero]

end General

variable {n : ℕ}

/-! ### Transversal vectors and the linear map `A` -/

lemma exists_transversal {ℓ : StableRigidity.Heis n →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ ν : StableRigidity.Heis n, ν.2 ≠ 0 ∧ 0 < ℓ ν := by
  obtain ⟨w, hw⟩ : ∃ w, 0 < ℓ w := by
    by_contra hc
    push Not at hc
    apply hℓ
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := hc v
    have h2 := hc (-v)
    simp only [map_neg] at h2
    simp only [_root_.zero_apply]
    linarith
  by_cases hw2 : w.2 = 0
  · set e : StableRigidity.Heis n := ((0 : EuclideanSpace ℂ (Fin n)), (1 : ℝ))
    set ε : ℝ := ℓ w / (2 * (|ℓ e| + 1))
    have hε : 0 < ε := div_pos hw (by positivity)
    refine ⟨w + ε • e, by simp [e, hw2, hε.ne'], ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    have h1 : ε * |ℓ e| < ℓ w := by
      have : ε * (2 * (|ℓ e| + 1)) = ℓ w := div_mul_cancel₀ _ (by positivity)
      nlinarith [abs_nonneg (ℓ e)]
    have h2 : -(ε * |ℓ e|) ≤ ε * ℓ e := by
      have := neg_abs_le (ℓ e)
      nlinarith
    linarith
  · exact ⟨w, hw2, hw⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)

/-- `A(y, s) = (Σ_j y_j e_j + s ν_z, s ν_t)`. -/
def Aν (ν : StableRigidity.Heis n) : E × ℝ →L[ℝ] StableRigidity.Heis n :=
  (((Rz b : E →L[ℝ] EuclideanSpace ℂ (Fin n)).comp (ContinuousLinearMap.fst ℝ E ℝ)) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight ν.1).prod
    ((ContinuousLinearMap.snd ℝ E ℝ).smulRight ν.2)

variable {b}

@[simp] lemma Aν_apply (ν : StableRigidity.Heis n) (q : E × ℝ) :
    Aν b ν q = (Rz b q.1 + q.2 • ν.1, q.2 * ν.2) := by
  simp [Aν]

lemma Aν_zero_one (ν : StableRigidity.Heis n) : Aν b ν (0, 1) = ν := by
  simp

/-- `A` is invertible when `ν_t ≠ 0`. -/
def AνEquiv (ν : StableRigidity.Heis n) (hν : ν.2 ≠ 0) : (E × ℝ) ≃L[ℝ] StableRigidity.Heis n :=
  ContinuousLinearEquiv.equivOfInverse (Aν b ν)
    ((((Rz b).symm : EuclideanSpace ℂ (Fin n) →L[ℝ] E).comp
        (ContinuousLinearMap.fst ℝ _ ℝ - (ν.2⁻¹ • ContinuousLinearMap.snd ℝ _ ℝ).smulRight ν.1)).prod
      (ν.2⁻¹ • ContinuousLinearMap.snd ℝ _ ℝ))
    (by
      intro q
      refine Prod.ext ?_ ?_
      · have : ν.2⁻¹ * (q.2 * ν.2) = q.2 := by field_simp
        simp [smul_smul, this]
      · simp; field_simp)
    (by
      intro x
      refine Prod.ext ?_ ?_
      · simp
      · simp; field_simp)

@[simp] lemma AνEquiv_apply (ν : StableRigidity.Heis n) (hν : ν.2 ≠ 0) (q : E × ℝ) :
    AνEquiv (b := b) ν hν q = Aν b ν q := rfl

/-! ### Local graph data at a boundary point -/

variable {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)}

variable (ρ O b) in
/-- Local graph data at the boundary point `p`: a transversal `ν`, a box `B_δ × (−η, η)` on which
`p + A(y, s) ∈ O` and `∂_s ρ(p + A(y, s)) = dρ(ν) > 0`, and the `C²` graph `g` of the zero set. -/
structure LocalGraph (p : StableRigidity.Heis n) where
  ν : StableRigidity.Heis n
  ν2 : ν.2 ≠ 0
  δ : ℝ
  η : ℝ
  δpos : 0 < δ
  ηpos : 0 < η
  g : E → ℝ
  g_cd : ContDiffOn ℝ 2 g (Metric.ball 0 δ)
  g_lt : ∀ y ∈ Metric.ball (0 : E) δ, |g y| < η
  box_O : ∀ y ∈ Metric.ball (0 : E) δ, ∀ s, |s| < η → p + Aν b ν (y, s) ∈ O
  deriv_pos : ∀ y ∈ Metric.ball (0 : E) δ, ∀ s, |s| < η → 0 < fderiv ℝ ρ (p + Aν b ν (y, s)) ν
  zero : ∀ y ∈ Metric.ball (0 : E) δ, ρ (p + Aν b ν (y, g y)) = 0

variable (b) in
/-- **Local graph charts exist** at every boundary point (implicit function theorem). -/
theorem exists_localGraph (hD : IsDefFun Ω ρ O) {p : StableRigidity.Heis n}
    (hp : p ∈ frontier Ω) : Nonempty (LocalGraph b ρ O p) := by
  obtain ⟨ν, hν2, hνpos⟩ := exists_transversal (hD.fderiv_ne p (hD.frontier_subset hp))
  set h : E × ℝ → ℝ := fun q => ρ (p + Aν b ν q) with hhdef
  have hh : ContDiff ℝ 2 h := hD.contDiff.comp (contDiff_const.add (Aν b ν).contDiff)
  have hfd : ∀ q, fderiv ℝ h q = (fderiv ℝ ρ (p + Aν b ν q)).comp (Aν b ν) := by
    intro q
    have hA : HasFDerivAt (fun q => p + Aν b ν q) (Aν b ν) q :=
      (Aν b ν).hasFDerivAt.const_add p
    exact ((hD.differentiable _).hasFDerivAt.comp q hA).fderiv
  have hρp : ρ p = 0 := hD.eq_zero_of_mem_frontier' hp
  have hinv : (fderiv ℝ h 0 ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (fderiv ℝ ρ p ν) hνpos.ne'), ?_⟩
    refine ContinuousLinearMap.ext fun s => ?_
    rw [hfd]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply,
      Units.val_mk0, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.inr_apply, map_zero, add_zero]
    have : Aν b ν (0, s) = s • ν := by
      simp only [Aν_apply, map_zero, zero_add]; ext <;> simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hcd0 : ContDiffAt ℝ 2 h 0 := hh.contDiffAt
  set ψ := hcd0.implicitFunction (by norm_num) hinv with hψdef
  have hψ0 : ψ 0 = 0 := by
    have := hcd0.implicitFunction_apply_self (by norm_num) hinv
    simpa using this
  have hψeq : ∀ᶠ y in 𝓝 (0 : E), h (y, ψ y) = 0 := by
    have := hcd0.eventually_apply_implicitFunction (by norm_num) hinv
    simp only [Prod.fst_zero] at this
    filter_upwards [this] with y hy
    rw [hy, hhdef]; simp only [map_zero, add_zero, hρp]
  have hψcd : ContDiffAt ℝ 2 ψ 0 := by
    have := hcd0.contDiffAt_implicitFunction (by norm_num) hinv
    simpa using this
  -- the box
  set S0 : Set (E × ℝ) := {q | 0 < fderiv ℝ ρ (p + Aν b ν q) ν ∧ p + Aν b ν q ∈ O}
  have hcontd : Continuous fun q : E × ℝ => fderiv ℝ ρ (p + Aν b ν q) ν :=
    ((hD.contDiff.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (Aν b ν).continuous)).clm_apply continuous_const
  have hcontA : Continuous fun q : E × ℝ => p + Aν b ν q :=
    continuous_const.add (Aν b ν).continuous
  have hS0 : S0 ∈ 𝓝 (0 : E × ℝ) := by
    refine IsOpen.mem_nhds ((isOpen_lt continuous_const hcontd).inter
      (hD.isOpen.preimage hcontA)) ⟨?_, ?_⟩
    · show 0 < fderiv ℝ ρ (p + Aν b ν 0) ν
      simpa only [map_zero, add_zero] using hνpos
    · show p + Aν b ν 0 ∈ O
      simpa only [map_zero, add_zero] using hD.frontier_subset hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hS0
  have hr2 : 0 < r / 2 := by linarith
  have hT : ∀ᶠ y in 𝓝 (0 : E), (h (y, ψ y) = 0 ∧ ContDiffAt ℝ 2 ψ y) ∧ |ψ y| < r / 2 ∧
      ‖y‖ < r / 2 := by
    refine (hψeq.and (hψcd.eventually (by simp))).and (Eventually.and ?_ ?_)
    · have := hψcd.continuousAt.eventually (Metric.ball_mem_nhds (ψ 0) hr2)
      filter_upwards [this] with y hy
      rw [hψ0, Real.dist_eq, sub_zero] at hy
      exact hy
    · filter_upwards [Metric.ball_mem_nhds (0 : E) hr2] with y hy
      simpa using hy
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.mp hT
  have hbox : ∀ y ∈ Metric.ball (0 : E) δ, ∀ s, |s| < r / 2 → (y, s) ∈ S0 := by
    intro y hy s hs
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    have := (hδball y hy).2.2
    rw [Real.norm_eq_abs]
    exact max_lt (by linarith) (by linarith)
  exact ⟨{
    ν := ν
    ν2 := hν2
    δ := δ
    η := r / 2
    δpos := hδ
    ηpos := hr2
    g := ψ
    g_cd := fun y hy => (hδball y hy).1.2.contDiffWithinAt
    g_lt := fun y hy => (hδball y hy).2.1
    box_O := fun y hy s hs => (hbox y hy s hs).2
    deriv_pos := fun y hy s hs => (hbox y hy s hs).1
    zero := fun y hy => (hδball y hy).1.1 }⟩

end PansuC2
