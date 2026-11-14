/-
T1, step 4: **the De Giorgi horizontal perimeter of a bounded `C²` domain is the chart perimeter**,
`horizontalPerimeter Ω = P_c(Id) = Σ_ℓ ∫ χ_ℓ |G_{φ_ℓ}|` for every atlas with partition of unity
(`horizontalPerimeter_eq_Pc`).

* `≤`: for an admissible field `φ`, Gauss–Green gives `∫_Ω div(hor φ) = Σ_ℓ ∫ χ_ℓ |c_ℓ| ⟨N_H, φ⟩`
  and `⟨N_H, φ⟩ ≤ |N_H|`, while `|G| = |c| |N_H|`.
* `≥`: the fields `φ_ε = θ a/√(|a|² + ε²)`, `a = (rawN ρ)_H` the unnormalized horizontal normal, `θ` a
  bump equal to `1` on `∂Ω`, are admissible, and `∫_Ω div(hor φ_ε) → P_c` by dominated convergence.
-/
module

public import PansuC2.ChartPartition
public import PansuC2.T1.GaussGreen
public import PansuC2.T1.GaussGreenAux
public import PansuC2.T1.GaussGreenThm

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix Function
open scoped ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ}

/-! ### The horizontal lift -/

lemma herm_im_eq (z w : EuclideanSpace ℂ (Fin n)) :
    (StableRigidity.herm z w).im = -rip (I • z) w := by
  have h1 : (StableRigidity.herm z w).im = PansuC2.ω z w := by rw [ω_euclidean]; rfl
  have h2 : rip (I • z) w = -PansuC2.ω z w := by
    simp only [rip, PansuC2.ω, inner_smul_left, Complex.conj_I]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im]
    rw [← inner_conj_symm z w, Complex.conj_im, Complex.conj_re]
    ring
  rw [h1, h2, neg_neg]

/-- The surface's horizontal lift is the development's `hor`. -/
lemma horLift_eq_hor (p : StableRigidity.Heis n) (w : EuclideanSpace ℂ (Fin n)) :
    StableRigidity.horLift p w = hor p w :=
  Prod.ext rfl (by simp [StableRigidity.horLift, hor, herm_im_eq])

lemma contDiff_horLift_field {φ : StableRigidity.Heis n → EuclideanSpace ℂ (Fin n)}
    (hφ : ContDiff ℝ 1 φ) : ContDiff ℝ 1 (fun q => StableRigidity.horLift q (φ q)) := by
  have : (fun q => StableRigidity.horLift q (φ q)) =
      fun q => (φ q, -(inner ℂ (I • q.1) (φ q)).re) := by
    funext q; rw [horLift_eq_hor]; rfl
  rw [this]
  refine hφ.prodMk (ContDiff.neg ?_)
  exact Complex.reCLM.contDiff.comp
    (ContDiff.inner ℂ ((contDiff_const (c := (I : ℂ))).smul contDiff_fst) hφ)

lemma hasCompactSupport_horLift_field {φ : StableRigidity.Heis n → EuclideanSpace ℂ (Fin n)}
    (hφc : HasCompactSupport φ) : HasCompactSupport (fun q => StableRigidity.horLift q (φ q)) := by
  refine HasCompactSupport.intro hφc.isCompact fun q hq => ?_
  simp [StableRigidity.horLift, StableRigidity.herm, image_eq_zero_of_notMem_tsupport hq]

/-! ### Pointwise identities in a chart -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E}

lemma ggDens_horLift {S : Set (StableRigidity.Heis n)} {ch : C2Chart E S}
    {N : StableRigidity.Heis n → StableRigidity.Heis n} (hN : ChartNormal ch N)
    (φ : StableRigidity.Heis n → EuclideanSpace ℂ (Fin n)) {y : E} (hy : y ∈ ch.U) :
    ggDens b N ch (fun q => StableRigidity.horLift q (φ q)) y =
      |chartDet ch N b y| * rip (N (ch.φ y)).1 (φ (ch.φ y)) := by
  show orientC ch N b y * detCol (fun j => fderiv ℝ ch.φ y (b j))
      (StableRigidity.horLift (ch.φ y) (φ (ch.φ y))) = _
  rw [horLift_eq_hor, detCol_chart hN b hy, g1Lin_apply, g1pair_hor, orientC,
    ← sign_mul_self (chartDet ch N b y)]
  ring

lemma norm_cofG_eq {S : Set (StableRigidity.Heis n)} {ch : C2Chart E S}
    {N : StableRigidity.Heis n → StableRigidity.Heis n} (hN : ChartNormal ch N) {y : E}
    (hy : y ∈ ch.U) : ‖cofG b ch.φ y‖ = |chartDet ch N b y| * ‖(N (ch.φ y)).1‖ := by
  rw [norm_cofG_chart hN b hy, sigmaHDensity, ← chartDet_sq hN b hy, Real.sqrt_sq_eq_abs,
    mul_comm]

lemma ggDens_horLift_le {S : Set (StableRigidity.Heis n)} {ch : C2Chart E S}
    {N : StableRigidity.Heis n → StableRigidity.Heis n} (hN : ChartNormal ch N)
    {φ : StableRigidity.Heis n → EuclideanSpace ℂ (Fin n)} (hφ : ∀ q, ‖φ q‖ ≤ 1) {y : E}
    (hy : y ∈ ch.U) :
    |ggDens b N ch (fun q => StableRigidity.horLift q (φ q)) y| ≤ ‖cofG b ch.φ y‖ := by
  rw [ggDens_horLift hN φ hy, norm_cofG_eq hN hy, abs_mul, abs_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |rip (N (ch.φ y)).1 (φ (ch.φ y))| ≤ ‖(N (ch.φ y)).1‖ * ‖φ (ch.φ y)‖ := abs_rip_le _ _
    _ ≤ ‖(N (ch.φ y)).1‖ * 1 := mul_le_mul_of_nonneg_left (hφ _) (norm_nonneg _)
    _ = ‖(N (ch.φ y)).1‖ := mul_one _

/-! ### The perimeter identity -/

variable [MeasurableSpace E] [BorelSpace E]
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)}

lemma integrableOn_cofG_term (hD : IsDefFun Ω ρ O) {ι : Type*}
    {c : ι → C2Chart E (frontier Ω)} (σ : HPerimeterData (frontier Ω) c) {i : ι} (hi : i ∈ σ.s) :
    IntegrableOn (fun y => σ.χ i ((c i).φ y) * ‖cofG b (c i).φ y‖) (c i).U b.addHaar := by
  obtain ⟨K, hK, hKU, hK0⟩ := σ.compactSupport i hi
  have hcont : ContinuousOn (fun y => ‖cofG b (c i).φ y‖) (c i).U :=
    (continuousOn_sigmaHDensity (chartNormal_unitN hD (c i)) b).congr fun y hy =>
      norm_cofG_chart (chartNormal_unitN hD (c i)) b hy
  refine integrableOn_of_zero_off (K := K) (c i).isOpen ?_ fun y hy hyK => ?_
  · exact ((((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mul hcont).mono
      hKU).integrableOn_compact hK
  · rw [hK0 y hy hyK, zero_mul]

/-- `P_c(Id)`, the chart perimeter, written without `id ∘`. -/
lemma Pc_id_eq {ι : Type*} {S : Set (StableRigidity.Heis n)} {c : ι → C2Chart E S}
    (σ : HPerimeterData S c) :
    σ.Pc b id = ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * ‖cofG b (c i).φ y‖ ∂b.addHaar := by
  simp only [HPerimeterData.Pc, Function.id_comp]

/-- The admissible fields give at most the chart perimeter. -/
theorem horizontalPerimeter_le_Pc (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDefFun Ω ρ O) {ι : Type*} {c : ι → C2Chart E (frontier Ω)}
    (σ : HPerimeterData (frontier Ω) c) :
    StableRigidity.horizontalPerimeter Ω ≤ ENNReal.ofReal (σ.Pc b id) := by
  refine iSup₂_le fun φ hφ => ENNReal.ofReal_le_ofReal ?_
  rw [gaussGreen_atlas hΩ hb hD σ (contDiff_horLift_field hφ.1)
    (hasCompactSupport_horLift_field hφ.2.1), Pc_id_eq, ggChart]
  refine Finset.sum_le_sum fun i hi => ?_
  refine setIntegral_mono_on (integrableOn_ggChart_term hD σ hi
    (contDiff_horLift_field hφ.1).continuous) (integrableOn_cofG_term hD σ hi)
    (c i).isOpen.measurableSet fun y hy => ?_
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (ggDens_horLift_le (chartNormal_unitN hD (c i)) hφ.2.2 hy))
    (σ.nonneg i _)

/-! ### The approximating test fields `θ a/√(|a|² + ε²)` -/

/-- `φ_ε = θ a/√(|a|² + ε²)`, `a = (rawN ρ)_H`. -/
def testField (ρ θ : StableRigidity.Heis n → ℝ) (ε : ℝ) (q : StableRigidity.Heis n) :
    EuclideanSpace ℂ (Fin n) :=
  (θ q / Real.sqrt (‖(rawN ρ q).1‖ ^ 2 + ε ^ 2)) • (rawN ρ q).1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sqrt_pos_of_eps {a ε : ℝ} (hε : 0 < ε) : 0 < Real.sqrt (a ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

lemma isAdmissibleField_testField {θ : StableRigidity.Heis n → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) (hθ0 : ∀ q, 0 ≤ θ q)
    (hθ1 : ∀ q, θ q ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    StableRigidity.IsAdmissibleField (testField ρ θ ε) := by
  have ha : ContDiff ℝ 1 fun q => (rawN ρ q).1 := (contDiff_rawN hρ).fst
  have hs : ContDiff ℝ 1 fun q => Real.sqrt (‖(rawN ρ q).1‖ ^ 2 + ε ^ 2) :=
    ((ContDiff.norm_sq ℂ ha).add contDiff_const).sqrt fun q => ne_of_gt (by
      have h1 := sq_nonneg ‖(rawN ρ q).1‖
      have h2 := pow_pos hε 2
      linarith)
  refine ⟨(hθ.div hs fun q => (sqrt_pos_of_eps hε).ne').smul ha, ?_, fun q => ?_⟩
  · refine HasCompactSupport.intro hθc.isCompact fun q hq => ?_
    simp [testField, image_eq_zero_of_notMem_tsupport hq]
  · have hsq := sqrt_pos_of_eps (a := ‖(rawN ρ q).1‖) hε
    have hle : ‖(rawN ρ q).1‖ ≤ Real.sqrt (‖(rawN ρ q).1‖ ^ 2 + ε ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    rw [testField, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (hθ0 q),
      abs_of_pos hsq, div_mul_eq_mul_div, div_le_one hsq]
    calc θ q * ‖(rawN ρ q).1‖ ≤ 1 * ‖(rawN ρ q).1‖ :=
          mul_le_mul_of_nonneg_right (hθ1 q) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hle

lemma rip_unitN_testField {θ : StableRigidity.Heis n → ℝ} {ε : ℝ} {x : StableRigidity.Heis n}
    (hθx : θ x = 1) :
    rip (unitN ρ x).1 (testField ρ θ ε x) = (frameNorm (rawN ρ x))⁻¹ *
      (‖(rawN ρ x).1‖ ^ 2 / Real.sqrt (‖(rawN ρ x).1‖ ^ 2 + ε ^ 2)) := by
  simp only [unitN, testField, Prod.smul_fst, rip_rsmul_left, rip_rsmul_right, rip_self, hθx]
  ring

lemma norm_unitN_fst {x : StableRigidity.Heis n} (h : fderiv ℝ ρ x ≠ 0) :
    ‖(unitN ρ x).1‖ = (frameNorm (rawN ρ x))⁻¹ * ‖(rawN ρ x).1‖ := by
  rw [unitN, Prod.smul_fst, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (frameNorm_pos (rawN_ne_zero h)))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma tendsto_sq_div_sqrt (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun k : ℕ => a ^ 2 / Real.sqrt (a ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)) atTop (𝓝 a) := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0; simp
  · have hc : ContinuousAt (fun ε : ℝ => a ^ 2 / Real.sqrt (a ^ 2 + ε ^ 2)) 0 := by
      refine continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.add (continuousAt_id.pow 2))) ?_
      simp [Real.sqrt_sq hpos.le, hpos.ne']
    have h0 : a ^ 2 / Real.sqrt (a ^ 2 + (0 : ℝ) ^ 2) = a := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos.le, sq, mul_div_assoc,
        div_self hpos.ne', mul_one]
    have := hc.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [Function.comp_def] at this
    rw [h0] at this
    exact this

/-- The chart perimeter is at most the De Giorgi perimeter. -/
theorem Pc_le_horizontalPerimeter (hb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    (hD : IsDefFun Ω ρ O) {ι : Type*} {c : ι → C2Chart E (frontier Ω)}
    (σ : HPerimeterData (frontier Ω) c) :
    ENNReal.ofReal (σ.Pc b id) ≤ StableRigidity.horizontalPerimeter Ω := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hSR : frontier Ω ⊆ Metric.closedBall 0 R :=
    frontier_subset_closure.trans (closure_minimal hR Metric.isClosed_closedBall)
  let θb : ContDiffBump (0 : StableRigidity.Heis n) :=
    ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  have hθS : ∀ x ∈ frontier Ω, θb x = 1 := by
    intro x hx
    refine θb.one_of_mem_closedBall ?_
    have := hSR hx
    rw [Metric.mem_closedBall] at this ⊢
    show dist x 0 ≤ max R 0 + 1
    linarith [le_max_left R 0]
  set F : ℕ → StableRigidity.Heis n → EuclideanSpace ℂ (Fin n) :=
    fun k => testField ρ θb (1 / ((k : ℝ) + 1))
  have hadm : ∀ k, StableRigidity.IsAdmissibleField (F k) := fun k =>
    isAdmissibleField_testField hD.contDiff θb.contDiff θb.hasCompactSupport (fun q => θb.nonneg)
      (fun q => θb.le_one) (by positivity)
  have hle : ∀ k, ENNReal.ofReal (ggChart b (unitN ρ) σ
      (fun q => StableRigidity.horLift q (F k q))) ≤ StableRigidity.horizontalPerimeter Ω := by
    intro k
    rw [← gaussGreen_atlas hΩ hb hD σ (contDiff_horLift_field (hadm k).1)
      (hasCompactSupport_horLift_field (hadm k).2.1)]
    exact le_iSup₂ (f := fun φ (_ : StableRigidity.IsAdmissibleField φ) =>
      ENNReal.ofReal (∫ p in Ω, StableRigidity.divergence
        (fun q => StableRigidity.horLift q (φ q)) p)) (F k) (hadm k)
  have htend : Tendsto (fun k => ggChart b (unitN ρ) σ
      (fun q => StableRigidity.horLift q (F k q))) atTop (𝓝 (σ.Pc b id)) := by
    rw [Pc_id_eq]
    unfold ggChart
    refine tendsto_finsetSum _ fun i hi => ?_
    have hN := chartNormal_unitN hD (c i)
    refine tendsto_integral_of_dominated_convergence
      (fun y => σ.χ i ((c i).φ y) * ‖cofG b (c i).φ y‖)
      (fun k => (integrableOn_ggChart_term hD σ hi
        (contDiff_horLift_field (hadm k).1).continuous).aestronglyMeasurable)
      (integrableOn_cofG_term hD σ hi) (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem (c i).isOpen.measurableSet] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (σ.nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (ggDens_horLift_le hN (hadm k).2.2 hy) (σ.nonneg _ _)
    · filter_upwards [ae_restrict_mem (c i).isOpen.measurableSet] with y hy
      have hφS := (c i).mapsTo hy
      have hne := hD.fderiv_ne _ (hD.frontier_subset hφS)
      simp_rw [ggDens_horLift hN _ hy]
      simp only [F, rip_unitN_testField (hθS _ hφS)]
      rw [norm_cofG_eq hN hy, norm_unitN_fst hne]
      exact ((tendsto_sq_div_sqrt _ (norm_nonneg _)).const_mul _).const_mul _ |>.const_mul _
  exact le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp htend) hle

/-- **The De Giorgi horizontal perimeter of a bounded `C²` domain is the chart perimeter**: for any
atlas of `∂Ω` with a partition of unity, `P_H(Ω) = P_c(Id) = Σ_ℓ ∫ χ_ℓ |G_{φ_ℓ}| dy`. -/
theorem horizontalPerimeter_eq_Pc (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDefFun Ω ρ O) {ι : Type*} {c : ι → C2Chart E (frontier Ω)}
    (σ : HPerimeterData (frontier Ω) c) :
    StableRigidity.horizontalPerimeter Ω = ENNReal.ofReal (σ.Pc b id) :=
  le_antisymm (horizontalPerimeter_le_Pc hΩ hb hD σ) (Pc_le_horizontalPerimeter hb hΩ hD σ)

end PansuC2
