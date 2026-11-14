/-
**the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)**: `δV[W] = ∫_Σ φ_W dσ_H` for every `C¹` field `W` (CKL-JS §2).

The source proves it by Liouville's formula and the divergence theorem on `Ω`. Here `Ω` is not part of
the data (only the chart functionals are), and the proof is Stokes on the closed hypersurface in chart
form: in a chart, with `ε` the orientation, `t = t∘φ`, `w = t·W∘φ`, `e_t = (0, 1)`,
`ε v̇_W − div(ε B) = |c| g₁(N, W)`, `B = Σ_k det[e_t, ∂φ, w (slot k)] b_k` (`orient_vdot_sub_divB`;
the vector field of `φ^*(ι_W(t dz))`, Cartan's formula), and `|c| g₁(N, W) dy = φ_W dσ_H`. The
divergence terms integrate to zero against a smooth partition of unity
(`sum_integral_fderiv_partition_eq_zero`), and the chart integrals do not depend on the partition
(`integral_partition_eq`).
-/
module

public import PansuC2.CharNull
public import PansuC2.ChartDivergence
public import PansuC2.ChartPartition
public import PansuC2.RigidityStable

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff
open Matrix (vecCons)

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-- The vertical coordinate vector `e_t = (0, 1)`. -/
def eT : V × ℝ := (0, 1)

/-- The `z`-coordinate matrix `(⟨e_k, (w_j)_z⟩)_{kj}` of `2n` coordinate vectors. -/
def zmat (w : Fin 𝔪 → V × ℝ) : Fin 𝔪 → Fin 𝔪 → ℝ := fun k j => rip (eV k) (w j).1

/-- `det D(z∘f) = det[e_t, ∂f]` (Laplace along the first column). -/
lemma detP_zmat (w : Fin 𝔪 → V × ℝ) : detP (zmat w) = detCol w eT := by
  rw [detCol_apply, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : ∀ i : Fin 𝔪, coordMat (vecCons eT w) i.succ 0 = 0 := by
    intro i; simp [coordMat, eT, rip]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  have h1 : coordMat (vecCons eT w) 0 0 = 1 := by simp [coordMat, eT]
  rw [h1, one_mul]
  rfl

lemma zmat_add_smul (w w' : Fin 𝔪 → V × ℝ) (s : ℝ) :
    zmat (fun j => w j + s • w' j) = zmat w + s • zmat w' := by
  ext k j; simp [zmat, rip_add_right, rip_rsmul_right]

/-- The derivative of the determinant in `z`-coordinates, column by column. -/
lemma fderiv_detP_zmat (w w' : Fin 𝔪 → V × ℝ) :
    fderiv ℝ detP (zmat w) (zmat w') = ∑ k, detCol (Function.update w k (w' k)) eT := by
  have hlin : HasDerivAt (fun s : ℝ => zmat w + s • zmat w') (zmat w') 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (zmat w')).const_add (zmat w)
  have h1 : HasDerivAt (fun s : ℝ => detP (zmat w + s • zmat w')) (fderiv ℝ detP (zmat w) (zmat w')) 0 := by
    have hd := ((contDiff_detP (k := 𝔪) (n := 1)).differentiable (by norm_num) (zmat w)).hasFDerivAt
    have hd' : HasFDerivAt detP (fderiv ℝ detP (zmat w)) (zmat w + (0 : ℝ) • zmat w') := by
      simpa using hd
    exact hd'.comp_hasDerivAt (0 : ℝ) hlin
  set u : ℝ → Fin (𝔪 + 1) → V × ℝ := fun s => vecCons eT fun j => w j + s • w' j
  set u' : Fin (𝔪 + 1) → ℝ →L[ℝ] V × ℝ := fun c =>
    Fin.cases (motive := fun _ => ℝ →L[ℝ] V × ℝ) 0
      (fun j => (ContinuousLinearMap.id ℝ ℝ).smulRight (w' j)) c
  have hu : ∀ c, HasFDerivAt (fun s => u s c) (u' c) 0 := by
    intro c
    cases c using Fin.cases with
    | zero => simpa [u, u'] using hasFDerivAt_const eT (0 : ℝ)
    | succ j =>
      simp only [u, u', Matrix.cons_val_succ, Fin.cases_succ]
      exact ((hasFDerivAt_id (0 : ℝ)).smul_const (w' j)).const_add (w j)
  have h2 := (hasFDerivAt_detΩ_comp (E := ℝ) hu).hasDerivAt
  rw [hasFDerivAt_detΩ_comp_apply, Fin.sum_univ_succ] at h2
  have hfun : (fun s : ℝ => detP (zmat w + s • zmat w')) = fun s => detΩ (u s) := by
    funext s; rw [← zmat_add_smul, detP_zmat, detCol_eq_detΩ]
  rw [hfun] at h1
  rw [h1.unique h2]
  simp only [u, u', Fin.cases_zero, zero_apply, Fin.cases_succ,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul, zero_smul, add_zero]
  rw [vecCons_update_zero, ← detCol_eq_detΩ, map_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← vecCons_update, ← detCol_eq_detΩ]

section Chart

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E S}

/-- `v̇_W = W_t det[e_t, ∂φ] + t Σ_k det[e_t, ∂φ, ∂_k(W∘φ) (slot k)]`. -/
lemma vdot_eq_detCol (W : V × ℝ → V × ℝ) (y : E) :
    vdot ch b W y = (W (ch.φ y)).2 * detCol (colsD b ch.φ y) eT +
      (ch.φ y).2 * ∑ k, detCol (Function.update (colsD b ch.φ y) k
        (fderiv ℝ (W ∘ ch.φ) y (b k))) eT := by
  have hA : vA ch b y = zmat (colsD b ch.φ y) := rfl
  have hB : vB ch W b y = zmat (fun j => fderiv ℝ (W ∘ ch.φ) y (b j)) := rfl
  rw [vdot, hA, hB, detP_zmat, fderiv_detP_zmat]

/-- The vector field `ε B`, `B = Σ_k det[e_t, ∂φ, (t·W∘φ) (slot k)] b_k`, of the volume flux. -/
def volVec (ch : C2Chart E S) (N W : V × ℝ → V × ℝ) (y : E) : E :=
  orientC ch N b y • colVec b (fun _ => eT) (fun z => (ch.φ z).2 • W (ch.φ z)) ch.φ y

variable [FiniteDimensional ℝ E] {N : V × ℝ → V × ℝ}

lemma orientC_eventually_eq (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    orientC ch N b =ᶠ[𝓝 y] fun _ => orientC ch N b y := by
  have hc : ContinuousAt (orientC ch N b) y :=
    (continuousOn_orientC hN b).continuousAt (ch.isOpen.mem_nhds hy)
  have h1 := hc.eventually (Metric.ball_mem_nhds (orientC ch N b y) one_pos)
  filter_upwards [h1, ch.isOpen.mem_nhds hy] with z hz hzU
  rw [Real.dist_eq] at hz
  rcases orientC_sq hN b hzU with h | h <;> rcases orientC_sq hN b hy with h' | h' <;>
    rw [h, h'] at hz ⊢ <;> (try norm_num at hz)

lemma contDiffOn_volVec (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    ContDiffOn ℝ 1 (volVec b ch N W) ch.U := by
  have hcv : ContDiffOn ℝ 1 (colVec b (fun _ => eT) (fun z => (ch.φ z).2 • W (ch.φ z)) ch.φ)
      ch.U := by
    refine contDiffOn_colVec (b := b) ch.isOpen ch.contDiff contDiffOn_const ?_
    exact ((ch.contDiff.of_le (by norm_num)).snd).smul
      (hW.comp_contDiffOn (ch.contDiff.of_le (by norm_num)))
  intro y hy
  refine (((hcv.contDiffAt (ch.isOpen.mem_nhds hy)).const_smul
    (orientC ch N b y)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [orientC_eventually_eq b hN hy] with z hz
  simp [volVec, hz]

/-- The tangent vector of `volVec`: `Dφ(εB) = |c| t (g₁(N, e_t) W − g₁(N, W) e_t)`. -/
lemma fderiv_volVec (hN : ChartNormal ch N) (W : V × ℝ → V × ℝ) {y : E} (hy : y ∈ ch.U) :
    fderiv ℝ ch.φ y (volVec b ch N W y) = |chartDet ch N b y| •
      ((ch.φ y).2 • (g1pair (ofProd (ch.φ y)) (N (ch.φ y)) eT • W (ch.φ y) -
        g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (W (ch.φ y)) • eT)) := by
  rw [volVec, map_smul, fderiv_colVec]
  have hc : colsD b ch.φ y = fun j => fderiv ℝ ch.φ y (b j) := rfl
  rw [hc, detCol_chart hN b hy, detCol_chart hN b hy, map_smul, g1Lin_apply, g1Lin_apply,
    ← sign_mul_self (chartDet ch N b y), orientC]
  module

/-- **The volume flux identity in a chart**: `ε v̇_W − div(εB) = |c| g₁(N, W)`. -/
theorem orient_vdot_sub_divB (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W)
    {y : E} (hy : y ∈ ch.U) :
    orientC ch N b y * vdot ch b W y - divB b (volVec b ch N W) y =
      |chartDet ch N b y| * g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (W (ch.φ y)) := by
  have hφ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hφd : DifferentiableAt ℝ ch.φ y := hφ.differentiableAt (by norm_num)
  have hWφ : DifferentiableAt ℝ (W ∘ ch.φ) y := (hW.differentiable one_ne_zero _).comp y hφd
  have ht : DifferentiableAt ℝ (fun z => (ch.φ z).2) y := hφd.snd
  have hw : DifferentiableAt ℝ (fun z => (ch.φ z).2 • W (ch.φ z)) y := ht.smul hWφ
  -- the divergence of `εB`
  have hdiv : divB b (volVec b ch N W) y =
      orientC ch N b y * divB b (colVec b (fun _ => eT) (fun z => (ch.φ z).2 • W (ch.φ z)) ch.φ) y := by
    have hev : volVec b ch N W =ᶠ[𝓝 y] fun z => orientC ch N b y •
        colVec b (fun _ => eT) (fun z => (ch.φ z).2 • W (ch.φ z)) ch.φ z := by
      filter_upwards [orientC_eventually_eq b hN hy] with z hz
      simp [volVec, hz]
    have hcd : DifferentiableAt ℝ (colVec b (fun _ => eT) (fun z => (ch.φ z).2 • W (ch.φ z)) ch.φ) y := by
      have := contDiffOn_colVec (b := b) ch.isOpen ch.contDiff (a := fun _ => eT) contDiffOn_const
        (((ch.contDiff.of_le (by norm_num)).snd).smul
          (hW.comp_contDiffOn (ch.contDiff.of_le (by norm_num))))
      exact (this.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
    simp only [divB, hev.fderiv_eq]
    rw [fderiv_fun_const_smul hcd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_apply, map_smul, smul_eq_mul]
  rw [hdiv, divB_colVec hφ (differentiableAt_const _) hw]
  simp only [fderiv_const_apply, zero_apply, map_zero,
    Finset.sum_const_zero, zero_add]
  -- the derivative of `t · W∘φ`
  have hdw : ∀ k, fderiv ℝ (fun z => (ch.φ z).2 • W (ch.φ z)) y (b k) =
      (colsD b ch.φ y k).2 • W (ch.φ y) + (ch.φ y).2 • fderiv ℝ (W ∘ ch.φ) y (b k) := by
    intro k
    have h1 : HasFDerivAt (fun z => (ch.φ z).2)
        ((ContinuousLinearMap.snd ℝ V ℝ).comp (fderiv ℝ ch.φ y)) y := hφd.hasFDerivAt.snd
    have h2 : HasFDerivAt (fun z => (ch.φ z).2 • W (ch.φ z)) _ y := h1.smul hWφ.hasFDerivAt
    rw [h2.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd']
    rw [add_comm]
    rfl
  simp only [hdw, detCol_update_add, detCol_update_smul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [vdot_eq_detCol]
  -- Cramer's identity, `t`-component
  have hcr := congrArg Prod.snd (sum_detCol_update_smul (colsD b ch.φ y) eT (W (ch.φ y)))
  simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Prod.snd_sub] at hcr
  have heT : (eT : V × ℝ).2 = 1 := rfl
  rw [heT, mul_one] at hcr
  have hsum : ∑ x, (colsD b ch.φ y x).2 * detCol (Function.update (colsD b ch.φ y) x
      (W (ch.φ y))) eT = detCol (colsD b ch.φ y) eT * (W (ch.φ y)).2 -
        detCol (colsD b ch.φ y) (W (ch.φ y)) := by
    rw [← hcr]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdet : detCol (colsD b ch.φ y) (W (ch.φ y)) =
      g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (W (ch.φ y)) * chartDet ch N b y :=
    detCol_chart hN b hy _
  rw [hsum, hdet, ← sign_mul_self (chartDet ch N b y), orientC]
  ring

lemma continuousOn_divB_volVec (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    ContinuousOn (divB b (volVec b ch N W)) ch.U := by
  have hD : ContinuousOn (fderiv ℝ (volVec b ch N W)) ch.U :=
    (contDiffOn_volVec b hN hW).continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  unfold divB
  exact continuousOn_finsetSum _ fun k _ =>
    (b.coord k).toContinuousLinearMap.continuous.comp_continuousOn
      (hD.clm_apply continuousOn_const)

/-- The density `|c| g₁(N, W)` (`= φ_W` times the `σ_H` density off the characteristic set). -/
def fluxDens (ch : C2Chart E S) (N W : V × ℝ → V × ℝ) (y : E) : ℝ :=
  |chartDet ch N b y| * g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (W (ch.φ y))

lemma continuousOn_fluxDens (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    ContinuousOn (fluxDens b ch N W) ch.U := by
  refine (((continuousOn_orientC hN b).mul (continuousOn_vdot b hW)).sub
    (continuousOn_divB_volVec b hN hW)).congr fun y hy => ?_
  exact (orient_vdot_sub_divB b hN hW hy).symm

/-- Off the characteristic set, `|c| g₁(N, W) = σ_H-density · φ_W`. -/
lemma fluxDens_eq (hN : ChartNormal ch N) (W : V × ℝ → V × ℝ) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    fluxDens b ch N W y = ‖cofG b ch.φ y‖ * speedC ch N W y := by
  rw [fluxDens, speedC, cofG_chart hN b hy, norm_smul, norm_neg, Real.norm_eq_abs]
  have : ‖(N (ch.φ y)).1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  field_simp

end Chart

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- The `σ_H`-integral of a chart density `f` equals `Σ_i ∫ χ_i |G_i| f_i` in the basis `σ.cbasis`. -/
lemma integral_eq_cbasis (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) (f : ι → E → ℝ) :
    σ.integral N f = ∑ i ∈ σ.s, ∫ y in (c i).U,
      σ.χ i ((c i).φ y) * (‖cofG (σ.cbasis h) (c i).φ y‖ * f i y) ∂(σ.cbasis h).addHaar := by
  have hμ : σ.basis.addHaar = (σ.cbasis h).addHaar := by
    rw [cbasis, Module.Basis.addHaar_reindex]
  simp only [HPerimeterData.integral, weight, hμ]
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  rw [norm_cofG_chart (hN.chart i) _ hy, cbasis, sigmaHDensity_reindex]
  ring

/-- **the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)**: `δV[W] = ∫_Σ φ_W dσ_H` for every `C¹` field `W` (`n ≥ 1`; the chart functional
`V_c` and the forms in the basis `σ.cbasis`). -/
theorem deltaV_eq_integral_speed (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    σ.deltaV (σ.cbasis h) N W = σ.integral N fun i y => speedC (c i) N W y := by
  classical
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  set μ := b.addHaar
  obtain ⟨ρ, hρ⟩ := σ.exists_smoothChartPartition
  have hinj : ∀ i ∈ σ.s, InjOn (c i).φ (c i).U := σ.injOn
  have hWd : ∀ i, ∀ y ∈ (c i).U, DifferentiableAt ℝ (W ∘ (c i).φ) y := fun i y hy =>
    (hW.differentiable one_ne_zero _).comp y
      (((c i).contDiff.contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt (by norm_num))
  set F : ι → E → ℝ := fun i y => orientC (c i) N b y * vdot (c i) b W y
  set G : ι → E → ℝ := fun i y => fluxDens b (c i) N W y
  have hFtrans : ∀ i ∈ σ.s, ∀ k ∈ σ.s, ∀ y ∈ overlap (c i) (c k),
      F i y = |LinearMap.det (fderiv ℝ (trans (c i) (c k)) y : E →ₗ[ℝ] E)| *
        F k (trans (c i) (c k) y) := fun i _ k hk y hy =>
    orient_vdot_trans b N hE (hinj k hk) hy (hWd i y hy.1) (hWd k _ (trans_mem hy))
  have hGtrans : ∀ i ∈ σ.s, ∀ k ∈ σ.s, ∀ y ∈ overlap (c i) (c k),
      G i y = |LinearMap.det (fderiv ℝ (trans (c i) (c k)) y : E →ₗ[ℝ] E)| *
        G k (trans (c i) (c k) y) := by
    intro i _ k hk y hy
    simp only [G, fluxDens, abs_chartDet_trans b N hE (hinj k hk) hy, φ_trans hy]
    ring
  have hFloc : ∀ i ∈ σ.s, ∀ K, IsCompact K → K ⊆ (c i).U → IntegrableOn (F i) K μ :=
    fun i _ K hK hKU => (((continuousOn_orientC (hN.chart i) b).mul
      (continuousOn_vdot b hW)).mono hKU).integrableOn_compact hK
  have hGloc : ∀ i ∈ σ.s, ∀ K, IsCompact K → K ⊆ (c i).U → IntegrableOn (G i) K μ :=
    fun i _ K hK hKU => ((continuousOn_fluxDens b (hN.chart i) hW).mono hKU).integrableOn_compact hK
  have hDloc : ∀ i ∈ σ.s, ∀ K, IsCompact K → K ⊆ (c i).U →
      IntegrableOn (divB b (volVec b (c i) N W)) K μ :=
    fun i _ K hK hKU =>
      ((continuousOn_divB_volVec b (hN.chart i) hW).mono hKU).integrableOn_compact hK
  -- the divergence terms vanish
  have hdiv : ∑ k ∈ σ.s, ∫ y in (c k).U, ρ k ((c k).φ y) * divB b (volVec b (c k) N W) y ∂μ = 0 := by
    have h1 : ∀ k ∈ σ.s, ∫ y in (c k).U, ρ k ((c k).φ y) * divB b (volVec b (c k) N W) y ∂μ =
        -∫ y in (c k).U, fderiv ℝ (fun y => ρ k ((c k).φ y)) y (volVec b (c k) N W y) ∂μ := by
      intro k hk
      obtain ⟨K, hK, hKU, hK0⟩ := hρ.compact k hk
      exact integral_mul_divB b μ (c k).isOpen hK hKU
        ((hρ.smooth k).comp_contDiffOn ((c k).contDiff.of_le (by norm_num))) hK0
        (contDiffOn_volVec b (hN.chart k) hW)
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, neg_eq_zero]
    refine sum_integral_fderiv_partition_eq_zero hE μ b N hρ hinj
      (fun i _ => (contDiffOn_volVec b (hN.chart i) hW).continuousOn)
      (fun p => p.2 • (g1pair (ofProd p) (N p) eT • W p - g1pair (ofProd p) (N p) (W p) • eT))
      fun i _ y hy => ?_
    exact fderiv_volVec b (hN.chart i) W hy
  rw [σ.deltaV_eq' hN hW, σ.integral_eq_cbasis hV h hN]
  calc ∑ i ∈ σ.s, ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vdot (c i) b W y ∂μ
      = ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * F i y ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y _ => ?_
        simp only [F]; ring
    _ = ∑ k ∈ σ.s, ∫ y in (c k).U, ρ k ((c k).φ y) * F k y ∂μ :=
        integral_partition_eq hE μ σ.isChartPartition hρ.toIsChartPartition hinj hFtrans hFloc
    _ = ∑ k ∈ σ.s, ∫ y in (c k).U, ρ k ((c k).φ y) * G k y ∂μ := by
        have hsplit : ∀ k ∈ σ.s, ∫ y in (c k).U, ρ k ((c k).φ y) * F k y ∂μ =
            ∫ y in (c k).U, ρ k ((c k).φ y) * G k y ∂μ +
              ∫ y in (c k).U, ρ k ((c k).φ y) * divB b (volVec b (c k) N W) y ∂μ := by
          intro k hk
          have i1 := hρ.integrableOn hk (hGloc k hk) (fun _ => 1) continuous_const
          have i2 := hρ.integrableOn hk (hDloc k hk) (fun _ => 1) continuous_const
          simp only [one_mul] at i1 i2
          rw [← integral_add i1 i2]
          refine setIntegral_congr_fun (c k).isOpen.measurableSet fun y hy => ?_
          have := orient_vdot_sub_divB b (hN.chart k) hW hy
          simp only [F, G, fluxDens] at this ⊢
          rw [← mul_add, ← this]; ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hdiv, add_zero]
    _ = ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * G i y ∂μ :=
        (integral_partition_eq hE μ σ.isChartPartition hρ.toIsChartPartition hinj hGtrans
          hGloc).symm
    _ = ∑ i ∈ σ.s, ∫ y in (c i).U,
          σ.χ i ((c i).φ y) * (‖cofG b (c i).φ y‖ * speedC (c i) N W y) ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnull := addHaar_charSet_eq_zero hV hE (hN.chart i) μ
        refine setIntegral_congr_ae (c i).isOpen.measurableSet ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy hyU
        have hreg : (N ((c i).φ y)).1 ≠ 0 := fun h0 => hy ⟨hyU, h0⟩
        simp only [G]
        rw [fluxDens_eq b (hN.chart i) W hyU hreg]

end HPerimeterData

end PansuC2
