/-
CKL-RIG Proposition 3.3, first step: **`Hess_h(T, W) = 0`** for the vertical translation field `T = e_t = (0, 1)`
and every `C¹` field `W`.

The source: `Id + rT` is the left translation by `(0, r)`, which preserves `P₀` and `V`, so
`𝓕_h((Id + rT + sW)Ω)` does not depend on `r`; this is first shown for smooth `W` and extended by
continuity. Here it is shown directly on the densities, for every `C¹` field:
* `G_{f + r e_t} = G_f` (the coefficients of `D_a` depend only on `z`), so `Ġ_T = 0`, `G_{TW} = 0` and the
  perimeter density `b(T, W)` vanishes identically (`hdensP_eT`);
* `v_{UW}` for `U = T` is `∂_s|₀ det D(z∘(φ + sW∘φ)) = div B`, `B = Σ_k det[e_t, ∂φ, W∘φ (slot k)] b_k`
  (the vector field of `φ^*(ι_W dz)`), and `Dφ(εB) = |c| (g₁(N,e_t) W − g₁(N,W) e_t)` is one tangent density,
  so its integral against the partition vanishes (Stokes in chart form,
  `sum_integral_fderiv_partition_eq_zero`); this is the source's "`V` changes by `r ∫ det D(z∘φ) = 0`".
-/
module

public import PansuC2.ChartPartition
public import PansuC2.ChartTransform
public import PansuC2.ChartTransition
public import PansuC2.Frames
public import PansuC2.VolumeVariation

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff
open Matrix (vecCons)

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-- The vertical translation field `T ≡ e_t`. -/
def fieldT : V × ℝ → V × ℝ := fun _ => eT

section Densities

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E S}

lemma gB_fieldT (a : Fin 𝔪) (y : E) : gB ch fieldT b a y = 0 := by
  have h0 : fderiv ℝ (fieldT ∘ ch.φ) y = 0 := by
    have : (fieldT ∘ ch.φ : E → V × ℝ) = fun _ => eT := rfl
    rw [this]; simp
  have hv : (vecCons ((0 : V), -rip (I • (fieldT (ch.φ y)).1) (eV a))
      fun j => fderiv ℝ (fieldT ∘ ch.φ) y (b j)) = 0 := by
    funext c
    cases c using Fin.cases with
    | zero => simp [fieldT, eT]
    | succ l => simp [h0]
  funext r c
  simp only [gB, hv]
  cases r using Fin.cases <;> simp [coordMat]

lemma vB_fieldT (y : E) : vB ch fieldT b y = 0 := by
  have h0 : fderiv ℝ (fieldT ∘ ch.φ) y = 0 := by
    have : (fieldT ∘ ch.φ : E → V × ℝ) = fun _ => eT := rfl
    rw [this]; simp
  funext k j
  simp [vB, h0]

/-- `Ġ_T = 0`. -/
lemma gdot_fieldT (y : E) : gdot ch b fieldT y = 0 := by
  simp [gdot, gB_fieldT]

/-- `G_{TW} = 0`. -/
lemma gmix_fieldT (W : V × ℝ → V × ℝ) (y : E) : gmix ch b fieldT W y = 0 := by
  simp [gmix, gB_fieldT]

/-- **The perimeter Hessian density of `T` vanishes**: `b(T, W) = 0`. -/
lemma hdensP_fieldT (W : V × ℝ → V × ℝ) (y : E) : hdensP ch b fieldT W y = 0 := by
  simp [hdensP, gdot_fieldT, gmix_fieldT]

/-- `v_{TW} = ∂_s|₀ det D(z∘(φ + sW∘φ))`. -/
lemma vmix_fieldT (W : V × ℝ → V × ℝ) (y : E) :
    vmix ch b fieldT W y = fderiv ℝ detP (vA ch b y) (vB ch W b y) := by
  simp [vmix, vB_fieldT, fieldT, eT]

/-- `det D(z ∘ f)` in the bases `b` of `E` and `e` of `V`. -/
def zdet (f : E → V × ℝ) (x : E) : ℝ :=
  (Matrix.of fun k j => rip (eV k) (fderiv ℝ f x (b j)).1).det

lemma zdet_comp {f : E → V × ℝ} {χ : E → E} {x : E}
    (hf : DifferentiableAt ℝ f (χ x)) (hχ : DifferentiableAt ℝ χ x) :
    zdet b (f ∘ χ) x = LinearMap.det (fderiv ℝ χ x : E →ₗ[ℝ] E) * zdet b f (χ x) := by
  set A : Matrix (Fin 𝔪) (Fin 𝔪) ℝ := Matrix.of fun k j => rip (eV k) (fderiv ℝ f (χ x) (b j)).1
  set M := LinearMap.toMatrix b b (fderiv ℝ χ x : E →ₗ[ℝ] E)
  have hmat : (Matrix.of fun k j => rip (eV k) (fderiv ℝ (f ∘ χ) x (b j)).1) = A * M := by
    ext k j
    simp only [Matrix.of_apply, fderiv_comp_basis b hf hχ, Prod.fst_sum, Prod.smul_fst,
      rip_sum_right, rip_rsmul_right, Matrix.mul_apply, A]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [zdet, zdet, hmat, Matrix.det_mul, LinearMap.det_toMatrix]
  ring

lemma zdet_congr {f g : E → V × ℝ} {y : E} (h : f =ᶠ[𝓝 y] g) : zdet b f y = zdet b g y := by
  simp only [zdet, h.fderiv_eq]

lemma zdet_affFam' {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hWφ : DifferentiableAt ℝ (W ∘ ch.φ) y) (s : ℝ) :
    zdet b (fun z => ch.φ z + s • W (ch.φ z)) y = detP (vA ch b y + s • vB ch W b y) := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hd : fderiv ℝ (fun z => ch.φ z + s • W (ch.φ z)) y =
      fderiv ℝ ch.φ y + s • fderiv ℝ (W ∘ ch.φ) y :=
    (hφ.hasFDerivAt.add (hWφ.hasFDerivAt.const_smul s)).fderiv
  have e2 : (Matrix.of fun k j => rip (eV k) ((fderiv ℝ ch.φ y + s • fderiv ℝ (W ∘ ch.φ) y)
      (b j)).1) = Matrix.of (vA ch b y + s • vB ch W b y) := by
    ext k j; simp [vA, vB, rip_add_right, rip_rsmul_right]
  rw [zdet, detP, hd, e2]

lemma hasDerivAt_detP_line (A B : Fin 𝔪 → Fin 𝔪 → ℝ) :
    HasDerivAt (fun s : ℝ => detP (A + s • B)) (fderiv ℝ detP A B) 0 := by
  have hlin : HasDerivAt (fun s : ℝ => A + s • B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A
  have hd := ((contDiff_detP (k := 𝔪) (n := 1)).differentiable (by norm_num) A).hasFDerivAt
  have hd' : HasFDerivAt detP (fderiv ℝ detP A) (A + (0 : ℝ) • B) := by simpa using hd
  exact hd'.comp_hasDerivAt (0 : ℝ) hlin

variable [FiniteDimensional ℝ E] {ch' : C2Chart E S}

/-- Transformation law of `∂_s|₀ det D(z∘(φ + sW∘φ))`, with the orientation:
`ε X = |det Dτ| ε' X' ∘ τ`. -/
lemma orient_vmixT_trans (N : V × ℝ → V × ℝ) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hinj' : InjOn ch'.φ ch'.U) {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ overlap ch ch')
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (hW' : DifferentiableAt ℝ (W ∘ ch'.φ) (trans ch ch' y)) :
    orientC ch N b y * fderiv ℝ detP (vA ch b y) (vB ch W b y) =
      |LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)| *
        (orientC ch' N b (trans ch ch' y) *
          fderiv ℝ detP (vA ch' b (trans ch ch' y)) (vB ch' W b (trans ch ch' y))) := by
  set d := LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)
  set x := trans ch ch' y
  have hφ' : DifferentiableAt ℝ ch'.φ x :=
    (ch'.contDiff.contDiffAt (ch'.isOpen.mem_nhds (trans_mem hy))).differentiableAt (by norm_num)
  have hfun : (fun s : ℝ => detP (vA ch b y + s • vB ch W b y)) =
      fun s => d * detP (vA ch' b x + s • vB ch' W b x) := by
    funext s
    rw [← zdet_affFam' b hy.1 hW s, ← zdet_affFam' b (trans_mem hy) hW' s]
    have hev : (fun z => ch.φ z + s • W (ch.φ z)) =ᶠ[𝓝 y]
        (fun z => ch'.φ z + s • W (ch'.φ z)) ∘ trans ch ch' := by
      filter_upwards [eventually_φ_trans hy] with z hz
      simp [hz]
    have hd : DifferentiableAt ℝ (fun z => ch'.φ z + s • W (ch'.φ z)) (trans ch ch' y) :=
      hφ'.add (hW'.const_smul s)
    rw [zdet_congr b hev, zdet_comp b hd (differentiableAt_trans hE hinj' hy)]
  have h1 := hasDerivAt_detP_line (vA ch b y) (vB ch W b y)
  have h2 := (hasDerivAt_detP_line (vA ch' b x) (vB ch' W b x)).const_mul d
  rw [hfun] at h1
  have hv := h1.unique h2
  rw [orientC_trans b N hE hinj' hy, hv, ← sign_mul_self d]
  ring

end Densities

/-! ### The flux field of `v_{TW}` -/

section Flux

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) [FiniteDimensional ℝ E]
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- `ε B`, `B = Σ_k det[e_t, ∂φ, W∘φ (slot k)] b_k`. -/
def volVecT (ch : C2Chart E S) (N W : V × ℝ → V × ℝ) (y : E) : E :=
  orientC ch N b y • colVec b (fun _ => eT) (fun z => W (ch.φ z)) ch.φ y

lemma contDiffOn_volVecT (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    ContDiffOn ℝ 1 (volVecT b ch N W) ch.U := by
  have hcv : ContDiffOn ℝ 1 (colVec b (fun _ => eT) (fun z => W (ch.φ z)) ch.φ) ch.U :=
    contDiffOn_colVec (b := b) ch.isOpen ch.contDiff contDiffOn_const
      (hW.comp_contDiffOn (ch.contDiff.of_le (by norm_num)))
  intro y hy
  refine (((hcv.contDiffAt (ch.isOpen.mem_nhds hy)).const_smul
    (orientC ch N b y)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [orientC_eventually_eq b hN hy] with z hz
  simp [volVecT, hz]

/-- `Dφ(εB) = |c| (g₁(N, e_t) W − g₁(N, W) e_t)`. -/
lemma fderiv_volVecT (hN : ChartNormal ch N) (W : V × ℝ → V × ℝ) {y : E} (hy : y ∈ ch.U) :
    fderiv ℝ ch.φ y (volVecT b ch N W y) = |chartDet ch N b y| •
      (g1pair (ofProd (ch.φ y)) (N (ch.φ y)) eT • W (ch.φ y) -
        g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (W (ch.φ y)) • eT) := by
  rw [volVecT, map_smul, fderiv_colVec]
  have hc : colsD b ch.φ y = fun j => fderiv ℝ ch.φ y (b j) := rfl
  rw [hc, detCol_chart hN b hy, detCol_chart hN b hy, g1Lin_apply, g1Lin_apply,
    ← sign_mul_self (chartDet ch N b y), orientC]
  module

/-- `div(εB) = ε v_{TW}`. -/
theorem divB_volVecT (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W)
    {y : E} (hy : y ∈ ch.U) :
    divB b (volVecT b ch N W) y = orientC ch N b y * fderiv ℝ detP (vA ch b y) (vB ch W b y) := by
  have hφ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hφd : DifferentiableAt ℝ ch.φ y := hφ.differentiableAt (by norm_num)
  have hWφ : DifferentiableAt ℝ (fun z => W (ch.φ z)) y :=
    (hW.differentiable one_ne_zero _).comp y hφd
  have hdiv : divB b (volVecT b ch N W) y =
      orientC ch N b y * divB b (colVec b (fun _ => eT) (fun z => W (ch.φ z)) ch.φ) y := by
    have hev : volVecT b ch N W =ᶠ[𝓝 y] fun z => orientC ch N b y •
        colVec b (fun _ => eT) (fun z => W (ch.φ z)) ch.φ z := by
      filter_upwards [orientC_eventually_eq b hN hy] with z hz
      simp [volVecT, hz]
    have hcd : DifferentiableAt ℝ (colVec b (fun _ => eT) (fun z => W (ch.φ z)) ch.φ) y := by
      have := contDiffOn_colVec (b := b) ch.isOpen ch.contDiff (a := fun _ => eT) contDiffOn_const
        (hW.comp_contDiffOn (ch.contDiff.of_le (by norm_num)))
      exact (this.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
    simp only [divB, hev.fderiv_eq]
    rw [fderiv_fun_const_smul hcd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_apply, map_smul, smul_eq_mul]
  rw [hdiv, divB_colVec hφ (differentiableAt_const _) hWφ]
  simp only [fderiv_const_apply, zero_apply, map_zero,
    Finset.sum_const_zero, zero_add]
  have hA : vA ch b y = zmat (colsD b ch.φ y) := rfl
  have hB : vB ch W b y = zmat (fun j => fderiv ℝ (W ∘ ch.φ) y (b j)) := rfl
  rw [hA, hB, fderiv_detP_zmat]
  rfl

lemma continuousOn_vmixT (hN : ChartNormal ch N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    ContinuousOn (fun y => orientC ch N b y * fderiv ℝ detP (vA ch b y) (vB ch W b y)) ch.U := by
  have hD : ContinuousOn (fderiv ℝ (volVecT b ch N W)) ch.U :=
    (contDiffOn_volVecT b hN hW).continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  have h : ContinuousOn (divB b (volVecT b ch N W)) ch.U := by
    unfold divB
    exact continuousOn_finsetSum _ fun k _ =>
      (b.coord k).toContinuousLinearMap.continuous.comp_continuousOn
        (hD.clm_apply continuousOn_const)
  exact h.congr fun y hy => (divB_volVecT b hN hW hy).symm

end Flux

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {N : V × ℝ → V × ℝ}

/-- `Hess_P(T, W) = 0`. -/
theorem hessP_fieldT (W : V × ℝ → V × ℝ) : σ.hessP b fieldT W = 0 := by
  simp [hessP, hdensP_fieldT]

/-- `Hess_V(T, W) = 0` for every `C¹` field `W` (`∫_Σ ι_W dz`-type flux integrates to zero). -/
theorem hessV_fieldT (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    σ.hessV b N fieldT W = 0 := by
  classical
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  set μ := b.addHaar
  obtain ⟨ρ, hρ⟩ := σ.exists_smoothChartPartition
  have hinj : ∀ i ∈ σ.s, InjOn (c i).φ (c i).U := σ.injOn
  have hWd : ∀ i, ∀ y ∈ (c i).U, DifferentiableAt ℝ (W ∘ (c i).φ) y := fun i y hy =>
    (hW.differentiable one_ne_zero _).comp y
      (((c i).contDiff.contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt (by norm_num))
  set F : ι → E → ℝ := fun i y => orientC (c i) N b y *
    fderiv ℝ detP (vA (c i) b y) (vB (c i) W b y)
  have hFtrans : ∀ i ∈ σ.s, ∀ k ∈ σ.s, ∀ y ∈ overlap (c i) (c k),
      F i y = |LinearMap.det (fderiv ℝ (trans (c i) (c k)) y : E →ₗ[ℝ] E)| *
        F k (trans (c i) (c k) y) := fun i _ k hk y hy =>
    orient_vmixT_trans b N hE (hinj k hk) hy (hWd i y hy.1) (hWd k _ (trans_mem hy))
  have hFloc : ∀ i ∈ σ.s, ∀ K, IsCompact K → K ⊆ (c i).U → IntegrableOn (F i) K μ :=
    fun i _ K hK hKU => ((continuousOn_vmixT b (hN.chart i) hW).mono hKU).integrableOn_compact hK
  have h1 : σ.hessV b N fieldT W = ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * F i y ∂μ := by
    refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
      fun y _ => ?_
    simp only [F, vmix_fieldT]; ring
  rw [h1, integral_partition_eq hE μ σ.isChartPartition hρ.toIsChartPartition hinj hFtrans hFloc]
  have h2 : ∀ k ∈ σ.s, ∫ y in (c k).U, ρ k ((c k).φ y) * F k y ∂μ =
      -∫ y in (c k).U, fderiv ℝ (fun y => ρ k ((c k).φ y)) y (volVecT b (c k) N W y) ∂μ := by
    intro k hk
    obtain ⟨K, hK, hKU, hK0⟩ := hρ.compact k hk
    have e : ∫ y in (c k).U, ρ k ((c k).φ y) * F k y ∂μ =
        ∫ y in (c k).U, ρ k ((c k).φ y) * divB b (volVecT b (c k) N W) y ∂μ :=
      setIntegral_congr_fun (c k).isOpen.measurableSet fun y hy => by
        simp only [F, divB_volVecT b (hN.chart k) hW hy]
    rw [e]
    exact integral_mul_divB b μ (c k).isOpen hK hKU
      ((hρ.smooth k).comp_contDiffOn ((c k).contDiff.of_le (by norm_num))) hK0
      (contDiffOn_volVecT b (hN.chart k) hW)
  rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib, neg_eq_zero]
  exact sum_integral_fderiv_partition_eq_zero hE μ b N hρ hinj
    (fun i _ => (contDiffOn_volVecT b (hN.chart i) hW).continuousOn)
    (fun p => g1pair (ofProd p) (N p) eT • W p - g1pair (ofProd p) (N p) (W p) • eT)
    fun i _ y hy => fderiv_volVecT b (hN.chart i) W hy

/-- **`Hess_h(T, W) = 0`** for the vertical translation field `T` and every `C¹` field `W` (proof of
CKL-RIG Proposition 3.3: the left translations by `(0, r)` preserve `P₀` and `V`). -/
theorem hessF_fieldT (hN : IsUnitNormal S c N) (h : ℝ) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    σ.hessF b N h fieldT W = 0 := by
  rw [hessF, σ.hessP_fieldT, σ.hessV_fieldT b hN hW, mul_zero, sub_zero]

end HPerimeterData

end PansuC2
