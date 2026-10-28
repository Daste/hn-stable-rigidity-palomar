/-
Chart independence of the densities and of the chart integrals (CKL-JS §2: the forms "do not depend on
the chart, because `G_{(ι+rU+sW)∘χ} = (det Dχ) G_{ι+rU+sW}∘χ`"; integrals on `Σ` are computed with a
partition of unity).

* Transformation laws under the transition map `τ` of two charts (`ChartTransition.lean`):
  `c_φ = det Dτ · c_{φ'}∘τ` for the chart determinant (`chartDet_trans`), `δp = |det Dτ| δp'∘τ`
  (`pdot_trans`), `ε v̇ = |det Dτ| ε' v̇'∘τ` (`orient_vdot_trans`), `H₀` (`H0C_trans`).
* `IsChartPartition`: a partition of unity on `S` subordinate to the charts with compact chart supports;
  the partition of `HPerimeterData` is one (`HPerimeterData.isChartPartition`), and there is one by
  `C^∞` functions (`exists_smooth_chartPartition`).
* `integral_partition_eq`: chart integrals of densities obeying the transformation law do not depend on
  the partition.
* `sum_integral_fderiv_partition_eq_zero` (Stokes for a closed hypersurface, the core step):
  `Σ_k ∫_{U_k} D(ρ_k∘φ_k)[A_k] = 0` for a `C¹` partition `ρ` and chart vector fields `A_k` with
  `Dφ_k(A_k) = |c_k| Z∘φ_k` for one ambient `Z` (since `Σ_k ρ_k = 1` on `S`).
-/
module

public import PansuC2.ChartForms
public import PansuC2.ChartTransition
public import PansuC2.ChartDivergence

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### Transformation laws -/

section Laws

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

lemma cofG_congr {f g : E → V × ℝ} {y : E} (h : f =ᶠ[𝓝 y] g) : cofG b f y = cofG b g y := by
  simp only [cofG, h.eq_of_nhds, h.fderiv_eq]

lemma cofV_congr {f g : E → V × ℝ} {y : E} (h : f =ᶠ[𝓝 y] g) : cofV b f y = cofV b g y := by
  simp only [cofV, h.eq_of_nhds, h.fderiv_eq]

variable {ch : C2Chart E S}

/-- Chart-level form of `cofG_affFam`: only `W ∘ φ` needs to be differentiable. -/
lemma cofG_affFam' {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hWφ : DifferentiableAt ℝ (W ∘ ch.φ) y) (s : ℝ) :
    cofG b (fun z => ch.φ z + s • W (ch.φ z)) y = gdens ch W b s y := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hd : fderiv ℝ (fun z => ch.φ z + s • W (ch.φ z)) y =
      fderiv ℝ ch.φ y + s • fderiv ℝ (W ∘ ch.φ) y :=
    (hφ.hasFDerivAt.add (hWφ.hasFDerivAt.const_smul s)).fderiv
  simp only [cofG, gdens, detP, hd]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 3
  ext r col
  simp only [Matrix.of_apply, gA, gB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases r using Fin.cases <;> cases col using Fin.cases <;>
    simp [coordMat, hor, smul_add, rip_add_left, rip_add_right, rip_rsmul_right,
      rip_rsmul_left, smul_comm (I : ℂ) s] <;> ring

/-- Chart-level form of `cofV_affFam`. -/
lemma cofV_affFam' {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hWφ : DifferentiableAt ℝ (W ∘ ch.φ) y) (s : ℝ) :
    cofV b (fun z => ch.φ z + s • W (ch.φ z)) y = vdens ch W b s y := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hd : fderiv ℝ (fun z => ch.φ z + s • W (ch.φ z)) y =
      fderiv ℝ ch.φ y + s • fderiv ℝ (W ∘ ch.φ) y :=
    (hφ.hasFDerivAt.add (hWφ.hasFDerivAt.const_smul s)).fderiv
  have e2 : (Matrix.of fun k j => rip (eV k) ((fderiv ℝ ch.φ y + s • fderiv ℝ (W ∘ ch.φ) y)
      (b j)).1) = Matrix.of (vA ch b y + s • vB ch W b y) := by
    ext k j; simp [vA, vB, rip_add_right, rip_rsmul_right]
  rw [cofV, vdens, detP, hd, e2]
  simp

variable [FiniteDimensional ℝ E] {ch' : C2Chart E S}

lemma cols_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hinj' : InjOn ch'.φ ch'.U)
    {y : E} (hy : y ∈ overlap ch ch') (j : Fin 𝔪) :
    fderiv ℝ ch.φ y (b j) = ∑ k, LinearMap.toMatrix b b (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) k j •
      fderiv ℝ ch'.φ (trans ch ch' y) (b k) := by
  rw [fderiv_eq_comp_trans hE hinj' hy, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← b.sum_repr (fderiv ℝ (trans ch ch') y (b j))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]

/-- `c_φ = det Dτ · c_{φ'} ∘ τ` for the chart determinant `c = det[n₀, ∂φ]`. -/
lemma chartDet_trans (N : V × ℝ → V × ℝ) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch') :
    chartDet ch N b y = LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) *
      chartDet ch' N b (trans ch ch' y) := by
  unfold chartDet
  rw [← φ_trans hy]
  simp only [cols_trans b hE hinj' hy, detCol_apply]
  rw [det_coordMat_vecCons_comb, LinearMap.det_toMatrix]

lemma abs_chartDet_trans (N : V × ℝ → V × ℝ) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch') :
    |chartDet ch N b y| = |LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)| *
      |chartDet ch' N b (trans ch ch' y)| := by
  rw [chartDet_trans b N hE hinj' hy, abs_mul]

lemma orientC_trans (N : V × ℝ → V × ℝ) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch') :
    orientC ch N b y = (SignType.sign (LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)) : ℝ) *
      orientC ch' N b (trans ch ch' y) := by
  simp only [orientC, chartDet_trans b N hE hinj' hy, sign_mul, SignType.coe_mul]

lemma gdens_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hinj' : InjOn ch'.φ ch'.U)
    {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ overlap ch ch')
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (hW' : DifferentiableAt ℝ (W ∘ ch'.φ) (trans ch ch' y))
    (s : ℝ) :
    gdens ch W b s y = LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) •
      gdens ch' W b s (trans ch ch' y) := by
  rw [← cofG_affFam' b hy.1 hW s, ← cofG_affFam' b (trans_mem hy) hW' s]
  have hev : (fun z => ch.φ z + s • W (ch.φ z)) =ᶠ[𝓝 y]
      (fun z => ch'.φ z + s • W (ch'.φ z)) ∘ trans ch ch' := by
    filter_upwards [eventually_φ_trans hy] with z hz
    simp [hz]
  have hφ' : DifferentiableAt ℝ ch'.φ (trans ch ch' y) :=
    (ch'.contDiff.contDiffAt (ch'.isOpen.mem_nhds (trans_mem hy))).differentiableAt (by norm_num)
  rw [cofG_congr b hev, cofG_comp b (f := fun z => ch'.φ z + s • W (ch'.φ z))
    (hφ'.add (hW'.const_smul s)) (differentiableAt_trans hE hinj' hy)]

lemma gdot_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hinj' : InjOn ch'.φ ch'.U)
    {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ overlap ch ch')
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (hW' : DifferentiableAt ℝ (W ∘ ch'.φ) (trans ch ch' y)) :
    gdens0 ch b y = LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) •
        gdens0 ch' b (trans ch ch' y) ∧
      gdot ch b W y = LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) •
        gdot ch' b W (trans ch ch' y) := by
  constructor
  · have := gdens_trans b hE hinj' hy hW hW' 0
    rwa [gdens_zero_eq, gdens_zero_eq] at this
  · have h1 := hasDerivAt_gdens (ch := ch) (W := W) b 0 y
    have h2 := (hasDerivAt_gdens (ch := ch') (W := W) b 0 (trans ch ch' y)).const_smul
      (LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E))
    have hfun : (fun s => gdens ch W b s y) = fun s =>
        LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) • gdens ch' W b s (trans ch ch' y) := by
      funext s; exact gdens_trans b hE hinj' hy hW hW' s
    rw [hfun] at h1
    have := h1.unique h2
    rwa [gdensDeriv_zero_eq, gdensDeriv_zero_eq] at this

/-- `δp = |det Dτ| δp' ∘ τ`. -/
lemma pdot_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hinj' : InjOn ch'.φ ch'.U)
    {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ overlap ch ch')
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (hW' : DifferentiableAt ℝ (W ∘ ch'.φ) (trans ch ch' y)) :
    pdot ch b W y = |LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)| *
      pdot ch' b W (trans ch ch' y) := by
  obtain ⟨h0, h1⟩ := gdot_trans b hE hinj' hy hW hW'
  set d := LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)
  have hd : d ≠ 0 := det_fderiv_trans_ne_zero hE hinj' hy
  simp only [pdot, h0, h1, rip_rsmul_left, rip_rsmul_right, norm_smul, Real.norm_eq_abs]
  have : |d| ≠ 0 := abs_ne_zero.mpr hd
  by_cases hG : ‖gdens0 ch' b (trans ch ch' y)‖ = 0
  · simp [hG]
  · rw [show d * (d * rip (gdens0 ch' b (trans ch ch' y)) (gdot ch' b W (trans ch ch' y))) =
        (|d| * |d|) * rip (gdens0 ch' b (trans ch ch' y)) (gdot ch' b W (trans ch ch' y)) by
      rw [abs_mul_abs_self]; ring]
    field_simp

lemma vdens_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hinj' : InjOn ch'.φ ch'.U)
    {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ overlap ch ch')
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (hW' : DifferentiableAt ℝ (W ∘ ch'.φ) (trans ch ch' y))
    (s : ℝ) :
    vdens ch W b s y = LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E) *
      vdens ch' W b s (trans ch ch' y) := by
  rw [← cofV_affFam' b hy.1 hW s, ← cofV_affFam' b (trans_mem hy) hW' s]
  have hev : (fun z => ch.φ z + s • W (ch.φ z)) =ᶠ[𝓝 y]
      (fun z => ch'.φ z + s • W (ch'.φ z)) ∘ trans ch ch' := by
    filter_upwards [eventually_φ_trans hy] with z hz
    simp [hz]
  have hφ' : DifferentiableAt ℝ ch'.φ (trans ch ch' y) :=
    (ch'.contDiff.contDiffAt (ch'.isOpen.mem_nhds (trans_mem hy))).differentiableAt (by norm_num)
  rw [cofV_congr b hev, cofV_comp b (f := fun z => ch'.φ z + s • W (ch'.φ z))
    (hφ'.add (hW'.const_smul s)) (differentiableAt_trans hE hinj' hy)]

/-- `ε v̇ = |det Dτ| ε' v̇' ∘ τ` for the oriented volume density. -/
lemma orient_vdot_trans (N : V × ℝ → V × ℝ) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hinj' : InjOn ch'.φ ch'.U) {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ overlap ch ch')
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (hW' : DifferentiableAt ℝ (W ∘ ch'.φ) (trans ch ch' y)) :
    orientC ch N b y * vdot ch b W y = |LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)| *
      (orientC ch' N b (trans ch ch' y) * vdot ch' b W (trans ch ch' y)) := by
  set d := LinearMap.det (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E)
  have hv : vdot ch b W y = d * vdot ch' b W (trans ch ch' y) := by
    have h1 := hasDerivAt_vdens (ch := ch) (U := W) b 0 y
    have h2 := (hasDerivAt_vdens (ch := ch') (U := W) b 0 (trans ch ch' y)).const_mul d
    have hfun : (fun s => vdens ch W b s y) = fun s => d * vdens ch' W b s (trans ch ch' y) := by
      funext s; exact vdens_trans b hE hinj' hy hW hW' s
    rw [hfun] at h1
    have := h1.unique h2
    rwa [vdensDeriv_zero_eq, vdensDeriv_zero_eq] at this
  rw [orientC_trans b N hE hinj' hy, hv, ← sign_mul_self d]
  ring

end Laws

/-! ### Chart independence of `H₀` -/

section H0

variable [FiniteDimensional ℝ E] {ch ch' : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma nuOf_eq_smul (M : V × ℝ) : nuOf M = ‖M.1‖⁻¹ • M.1 := by
  rw [nuOf, Complex.coe_smul]

lemma contDiffAt_nuC (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ContDiffAt ℝ 1 (nuC ch N) y := by
  have hNφ : ContDiffAt ℝ 1 (fun z => (N (ch.φ z)).1) y :=
    (hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).fst
  have hn : ContDiffAt ℝ 1 (fun z => ‖(N (ch.φ z)).1‖) y :=
    (contDiffAt_norm ℝ hreg).comp y hNφ
  have : nuC ch N = fun z => ‖(N (ch.φ z)).1‖⁻¹ • (N (ch.φ z)).1 := by
    funext z; rw [nuC, nuOf_eq_smul]
  rw [this]
  exact (hn.inv (norm_ne_zero_iff.mpr hreg)).smul hNφ

/-- `H₀` does not depend on the chart (at noncharacteristic points). -/
lemma H0C_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch')
    (hreg : (N (ch.φ y)).1 ≠ 0) : H0C ch N y = H0C ch' N (trans ch ch' y) := by
  set x := trans ch ch' y
  have hx : x ∈ ch'.U := trans_mem hy
  have hφx : ch'.φ x = ch.φ y := φ_trans hy
  have hreg' : (N (ch'.φ x)).1 ≠ 0 := by rwa [hφx]
  have hτ := differentiableAt_trans hE hinj' hy
  have hν' : DifferentiableAt ℝ (nuC ch' N) x :=
    (contDiffAt_nuC hN' hx hreg').differentiableAt (by norm_num)
  have hev : nuC ch N =ᶠ[𝓝 y] nuC ch' N ∘ trans ch ch' := by
    filter_upwards [eventually_φ_trans hy] with z hz
    simp [nuC, hz]
  have hD : fderiv ℝ (nuC ch N) y = (fderiv ℝ (nuC ch' N) x).comp (fderiv ℝ (trans ch ch') y) := by
    rw [hev.fderiv_eq, fderiv_comp y hν' hτ]
  have hsurj : Function.Surjective (fderiv ℝ (trans ch ch') y) := by
    have hi := injective_fderiv_trans hE hinj' hy
    exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E))).mp hi
  have hlift : ∀ X ∈ horSpace (N (ch.φ y)),
      fderiv ℝ (nuC ch N) y (lift ch y X) = fderiv ℝ (nuC ch' N) x (lift ch' x X) := by
    intro X hX
    obtain ⟨u, hu⟩ := hsurj (lift ch' x X)
    have hX' : X ∈ horSpace (N (ch'.φ x)) := by rwa [hφx]
    have hlu : lift ch y X = u := by
      apply lift_eq_of_fderiv hy.1
      rw [fderiv_eq_comp_trans hE hinj' hy, ContinuousLinearMap.comp_apply, hu,
        fderiv_lift hE hN' hx hX', hφx]
    rw [hlu, hD, ContinuousLinearMap.comp_apply, hu]
  simp only [H0C, frameSum]
  rw [← hφx]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hlift _ (by rw [← hφx]; exact (hframe (N (ch'.φ x)) k).2)]

end H0

/-! ### Partitions of unity subordinate to the charts -/

section Partition

variable {ι : Type*}

/-- A partition of unity on `S` by continuous ambient functions `w_i`, `i ∈ s`, subordinate to the
charts `c i` with compact chart supports (the data of `HPerimeterData`). -/
structure IsChartPartition (c : ι → C2Chart E S) (s : Finset ι) (w : ι → V × ℝ → ℝ) : Prop where
  cont : ∀ i, Continuous (w i)
  sum_eq_one : ∀ p ∈ S, ∑ i ∈ s, w i p = 1
  support : ∀ i ∈ s, ∀ p ∈ S, w i p ≠ 0 → p ∈ (c i).φ '' (c i).U
  compact : ∀ i ∈ s, ∃ K, IsCompact K ∧ K ⊆ (c i).U ∧ ∀ y ∈ (c i).U, y ∉ K → w i ((c i).φ y) = 0

lemma HPerimeterData.isChartPartition {c : ι → C2Chart E S} (σ : HPerimeterData S c) :
    IsChartPartition c σ.s σ.χ :=
  ⟨σ.continuous, σ.sum_eq_one, σ.support, σ.compactSupport⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℂ V] in
lemma integrableOn_of_zero_off {μ : Measure E} {U K : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : IntegrableOn f K μ) (h0 : ∀ y ∈ U, y ∉ K → f y = 0) : IntegrableOn f U μ :=
  hf.of_forall_sdiff_eq_zero hU.measurableSet fun y hy => h0 y hy.1 hy.2

variable {c : ι → C2Chart E S} {s : Finset ι}

/-- Weighted chart densities are integrable on the chart. -/
lemma IsChartPartition.integrableOn {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {w : ι → V × ℝ → ℝ}
    (hw : IsChartPartition c s w) {i : ι} (hi : i ∈ s) {F : E → ℝ}
    (hF : ∀ K, IsCompact K → K ⊆ (c i).U → IntegrableOn F K μ) (g : V × ℝ → ℝ) (hg : Continuous g) :
    IntegrableOn (fun y => g ((c i).φ y) * w i ((c i).φ y) * F y) (c i).U μ := by
  obtain ⟨K, hK, hKU, hK0⟩ := hw.compact i hi
  refine integrableOn_of_zero_off (K := K) (c i).isOpen ?_ ?_
  · have hc : ContinuousOn (fun y => g ((c i).φ y) * w i ((c i).φ y)) K :=
      ((hg.comp_continuousOn (c i).contDiff.continuousOn).mul
        ((hw.cont i).comp_continuousOn (c i).contDiff.continuousOn)).mono hKU
    exact IntegrableOn.continuousOn_mul hc (hF K hK hKU) hK
  · intro y hy hyK
    simp [hK0 y hy hyK]

/-- **Independence of the partition.** For chart densities `F_i` obeying the transformation law
`F_i = |det Dτ| F_k ∘ τ` on overlaps (and locally integrable), `Σ_i ∫ w_i F_i` is the same for any two
partitions `w`, `w'` subordinate to the charts. -/
theorem integral_partition_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (μ : Measure E)
    [μ.IsAddHaarMeasure] {w w' : ι → V × ℝ → ℝ} (hw : IsChartPartition c s w)
    (hw' : IsChartPartition c s w') (hinj : ∀ i ∈ s, InjOn (c i).φ (c i).U) {F : ι → E → ℝ}
    (hF : ∀ i ∈ s, ∀ k ∈ s, ∀ y ∈ overlap (c i) (c k),
      F i y = |LinearMap.det (fderiv ℝ (trans (c i) (c k)) y : E →ₗ[ℝ] E)| *
        F k (trans (c i) (c k) y))
    (hloc : ∀ i ∈ s, ∀ K, IsCompact K → K ⊆ (c i).U → IntegrableOn (F i) K μ) :
    ∑ i ∈ s, ∫ y in (c i).U, w i ((c i).φ y) * F i y ∂μ =
      ∑ k ∈ s, ∫ x in (c k).U, w' k ((c k).φ x) * F k x ∂μ := by
  have step1 : ∀ i ∈ s, ∫ y in (c i).U, w i ((c i).φ y) * F i y ∂μ =
      ∑ k ∈ s, ∫ y in (c i).U, w' k ((c i).φ y) * w i ((c i).φ y) * F i y ∂μ := by
    intro i hi
    rw [← integral_finsetSum _ fun k _ => hw.integrableOn hi (hloc i hi) (w' k) (hw'.cont k)]
    refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hw'.sum_eq_one _ ((c i).mapsTo hy), one_mul]
  have step2 : ∀ i ∈ s, ∀ k ∈ s, ∫ y in (c i).U, w' k ((c i).φ y) * w i ((c i).φ y) * F i y ∂μ =
      ∫ x in (c k).U, w i ((c k).φ x) * w' k ((c k).φ x) * F k x ∂μ := by
    intro i hi k hk
    refine integral_eq_of_transition hE μ (hinj i hi) (hinj k hk) ?_ ?_ ?_
    · intro y hy h
      have h1 : w' k ((c i).φ y) ≠ 0 := fun h' => h (by simp [h'])
      exact ⟨hy, hw'.support k hk _ ((c i).mapsTo hy) h1⟩
    · intro x hx h
      have h1 : w i ((c k).φ x) ≠ 0 := fun h' => h (by simp [h'])
      exact ⟨hx, hw.support i hi _ ((c k).mapsTo hx) h1⟩
    · intro y hy
      rw [hF i hi k hk y hy, ← φ_trans hy]
      ring
  have step3 : ∀ k ∈ s, ∑ i ∈ s, ∫ x in (c k).U, w i ((c k).φ x) * w' k ((c k).φ x) * F k x ∂μ =
      ∫ x in (c k).U, w' k ((c k).φ x) * F k x ∂μ := by
    intro k hk
    rw [← integral_finsetSum _ fun i _ => hw'.integrableOn hk (hloc k hk) (w i) (hw.cont i)]
    refine setIntegral_congr_fun (c k).isOpen.measurableSet fun x hx => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hw.sum_eq_one _ ((c k).mapsTo hx), one_mul]
  calc ∑ i ∈ s, ∫ y in (c i).U, w i ((c i).φ y) * F i y ∂μ
      = ∑ i ∈ s, ∑ k ∈ s, ∫ x in (c k).U, w i ((c k).φ x) * w' k ((c k).φ x) * F k x ∂μ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [step1 i hi]
        exact Finset.sum_congr rfl fun k hk => step2 i hi k hk
    _ = ∑ k ∈ s, ∑ i ∈ s, ∫ x in (c k).U, w i ((c k).φ x) * w' k ((c k).φ x) * F k x ∂μ :=
        Finset.sum_comm
    _ = ∑ k ∈ s, ∫ x in (c k).U, w' k ((c k).φ x) * F k x ∂μ :=
        Finset.sum_congr rfl fun k hk => step3 k hk

/-- A `C¹` partition of unity subordinate to the charts, whose closed supports meet `S` inside compact
parts `φ_i(K_i)` of the charts. -/
structure IsSmoothChartPartition (c : ι → C2Chart E S) (s : Finset ι) (ρ : ι → V × ℝ → ℝ) : Prop
    extends IsChartPartition c s ρ where
  smooth : ∀ i, ContDiff ℝ 1 (ρ i)
  smooth2 : ∀ i, ContDiff ℝ 2 (ρ i)
  tsupp : ∀ i ∈ s, ∃ K, IsCompact K ∧ K ⊆ (c i).U ∧ ∀ p ∈ tsupport (ρ i), p ∈ S → p ∈ (c i).φ '' K

omit [MeasurableSpace E] [BorelSpace E] in
/-- The atlas of `HPerimeterData` carries a smooth partition of unity subordinate to its charts. -/
theorem HPerimeterData.exists_smoothChartPartition (σ : HPerimeterData S c) :
    ∃ ρ, IsSmoothChartPartition c σ.s ρ := by
  classical
  -- compact supports `K_i` and compact neighbourhoods `L_i`
  have hK : ∀ i, ∃ K L : Set E, (i ∈ σ.s → IsCompact K ∧ K ⊆ (c i).U ∧
      (∀ y ∈ (c i).U, y ∉ K → σ.χ i ((c i).φ y) = 0) ∧ IsCompact L ∧ K ⊆ interior L ∧
      L ⊆ (c i).U) := by
    intro i
    by_cases hi : i ∈ σ.s
    · obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
      obtain ⟨L, hLc, hKL, hLU⟩ := exists_compact_between hKc (c i).isOpen hKU
      exact ⟨K, L, fun _ => ⟨hKc, hKU, hK0, hLc, hKL, hLU⟩⟩
    · exact ⟨∅, ∅, fun h => absurd h hi⟩
  choose K L hKL using hK
  -- ambient open sets `O_i` with `O_i ∩ S = φ_i(int L_i)`
  have hO : ∀ i, ∃ O : Set (V × ℝ), IsOpen O ∧ O ∩ S ⊆ (c i).φ '' interior (L i) ∧
      (i ∈ σ.s → (c i).φ '' interior (L i) ⊆ O) ∧ (i ∉ σ.s → O = ∅) := by
    intro i
    by_cases hi : i ∈ σ.s
    · obtain ⟨-, -, -, -, -, hLU⟩ := hKL i hi
      have hnhds : ∀ p ∈ (c i).φ '' interior (L i), ∃ u : Set (V × ℝ), IsOpen u ∧ p ∈ u ∧
          u ∩ S ⊆ (c i).φ '' interior (L i) := by
        rintro p ⟨y, hy, rfl⟩
        have hyU : y ∈ (c i).U := hLU (interior_subset hy)
        exact mem_nhdsWithin.mp ((c i).nhds_image y hyU _ (isOpen_interior.mem_nhds hy))
      choose! u hu using hnhds
      refine ⟨⋃ p ∈ (c i).φ '' interior (L i), u p, isOpen_biUnion fun p hp => (hu p hp).1, ?_,
        fun _ p hp => mem_biUnion hp (hu p hp).2.1, fun h => absurd hi h⟩
      rintro q ⟨hq, hqS⟩
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp hq
      exact (hu p hp).2.2 ⟨hqp, hqS⟩
    · exact ⟨∅, isOpen_empty, by simp, fun h => absurd h hi, fun _ => rfl⟩
  choose O hOo hOS hOsub hOe using hO
  -- `S` is covered by the `O_i` and compact
  have hcov : ∀ p ∈ S, ∃ i ∈ σ.s, ∃ y ∈ K i, (c i).φ y = p := by
    intro p hp
    have h1 := σ.sum_eq_one p hp
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; exact one_ne_zero)
    obtain ⟨y, hyU, rfl⟩ := σ.support i hi p hp hne
    obtain ⟨-, -, hK0, -, -, -⟩ := hKL i hi
    exact ⟨i, hi, y, by_contra fun h => hne (hK0 y hyU h), rfl⟩
  have hScov : S ⊆ ⋃ i, O i := by
    intro p hp
    obtain ⟨i, hi, y, hy, rfl⟩ := hcov p hp
    obtain ⟨-, -, -, -, hKL', -⟩ := hKL i hi
    exact mem_iUnion.mpr ⟨i, hOsub i hi ⟨y, hKL' hy, rfl⟩⟩
  have hScpt : IsCompact S := by
    have : S = ⋃ i ∈ σ.s, (c i).φ '' K i := by
      apply subset_antisymm
      · intro p hp
        obtain ⟨i, hi, y, hy, rfl⟩ := hcov p hp
        exact mem_biUnion hi ⟨y, hy, rfl⟩
      · refine iUnion₂_subset fun i hi => ?_
        obtain ⟨-, hKU, -, -, -, -⟩ := hKL i hi
        rintro _ ⟨y, hy, rfl⟩
        exact (c i).mapsTo (hKU hy)
    rw [this]
    refine σ.s.isCompact_biUnion fun i hi => ?_
    obtain ⟨hKc, hKU, -, -, -, -⟩ := hKL i hi
    exact hKc.image_of_continuousOn ((c i).contDiff.continuousOn.mono hKU)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V × ℝ) hScpt.isClosed O hOo
    hScov
  have hsmooth : ∀ i, ContDiff ℝ 1 (fun p => f i p) := fun i =>
    (contMDiff_iff_contDiff.mp (f i).contMDiff).of_le (by norm_cast)
  have hsmooth2 : ∀ i, ContDiff ℝ 2 (fun p => f i p) := fun i =>
    (contMDiff_iff_contDiff.mp (f i).contMDiff).of_le (by norm_cast)
  have htS : ∀ i, ∀ p ∈ tsupport (fun p => f i p), p ∈ S → p ∈ (c i).φ '' interior (L i) :=
    fun i p hp hpS => hOS i ⟨hf i hp, hpS⟩
  have hzero : ∀ i ∉ σ.s, ∀ p, f i p = 0 := by
    intro i hi p
    by_contra h
    have : p ∈ O i := hf i (subset_tsupport _ h)
    rw [hOe i hi] at this
    exact this
  refine ⟨fun i p => f i p, ⟨⟨fun i => (hsmooth i).continuous, ?_, ?_, ?_⟩, hsmooth, hsmooth2, ?_⟩⟩
  · intro p hp
    have h1 := f.sum_eq_one hp
    rw [finsum_eq_sum_of_support_subset (fun i => f i p) (s := σ.s)] at h1
    · exact h1
    · intro i hi
      by_contra h
      exact hi (hzero i h p)
  · intro i hi p hp hne
    obtain ⟨y, hy, rfl⟩ := htS i p (subset_tsupport _ hne) hp
    obtain ⟨-, -, -, -, -, hLU⟩ := hKL i hi
    exact ⟨y, hLU (interior_subset hy), rfl⟩
  · intro i hi
    obtain ⟨-, -, -, hLc, -, hLU⟩ := hKL i hi
    refine ⟨L i, hLc, hLU, fun y hy hyL => ?_⟩
    by_contra hne
    obtain ⟨y', hy', hyy'⟩ := htS i _ (subset_tsupport _ hne) ((c i).mapsTo hy)
    have := σ.injOn i hi (hLU (interior_subset hy')) hy hyy'
    exact hyL (this ▸ interior_subset hy')
  · intro i hi
    obtain ⟨-, -, -, hLc, -, hLU⟩ := hKL i hi
    refine ⟨L i, hLc, hLU, fun p hp hpS => ?_⟩
    obtain ⟨y, hy, rfl⟩ := htS i p hp hpS
    exact ⟨y, interior_subset hy, rfl⟩

/-- **Stokes on the closed hypersurface `S`, chart form.** Let `ρ` be a `C¹` partition of unity
subordinate to the charts and `A_k` continuous chart vector fields with `Dφ_k(A_k) = |c_k| Z ∘ φ_k` for
one ambient `Z` (i.e. the `A_k` are the chart expressions of one tangent vector density). Then
`Σ_k ∫_{U_k} D(ρ_k ∘ φ_k)[A_k] = 0`, because `Σ_k ρ_k ≡ 1` on `S`. -/
theorem sum_integral_fderiv_partition_eq_zero (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    (N : V × ℝ → V × ℝ) {ρ : ι → V × ℝ → ℝ} (hρ : IsSmoothChartPartition c s ρ)
    (hinj : ∀ i ∈ s, InjOn (c i).φ (c i).U) {A : ι → E → E}
    (hA : ∀ i ∈ s, ContinuousOn (A i) (c i).U) (Z : V × ℝ → V × ℝ)
    (hZ : ∀ i ∈ s, ∀ y ∈ (c i).U,
      fderiv ℝ (c i).φ y (A i y) = |chartDet (c i) N b y| • Z ((c i).φ y)) :
    ∑ k ∈ s, ∫ y in (c k).U, fderiv ℝ (fun y => ρ k ((c k).φ y)) y (A k y) ∂μ = 0 := by
  set F : ι → ι → E → ℝ := fun l m x => fderiv ℝ (ρ l) ((c m).φ x) (fderiv ℝ (c m).φ x (A m x))
    with hFdef
  have hρd : ∀ l p, DifferentiableAt ℝ (ρ l) p := fun l p =>
    (hρ.smooth l).differentiable one_ne_zero p
  have hφd : ∀ m, ∀ x ∈ (c m).U, DifferentiableAt ℝ (c m).φ x := fun m x hx =>
    ((c m).contDiff.contDiffAt ((c m).isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have hchain : ∀ k, ∀ y ∈ (c k).U,
      fderiv ℝ (fun y => ρ k ((c k).φ y)) y (A k y) = F k k y := by
    intro k y hy
    have := fderiv_comp (𝕜 := ℝ) (g := ρ k) (f := (c k).φ) y (hρd k _) (hφd k y hy)
    simp only [Function.comp_def] at this
    rw [this]; rfl
  have hFc : ∀ l, ∀ m ∈ s, ContinuousOn (F l m) (c m).U := by
    intro l m hm
    have h1 : ContinuousOn (fun x => fderiv ℝ (ρ l) ((c m).φ x)) (c m).U :=
      ((hρ.smooth l).continuous_fderiv one_ne_zero).comp_continuousOn (c m).contDiff.continuousOn
    have h2 : ContinuousOn (fderiv ℝ (c m).φ) (c m).U :=
      (c m).contDiff.continuousOn_fderiv_of_isOpen (c m).isOpen (by norm_num)
    exact h1.clm_apply (h2.clm_apply (hA m hm))
  have hFsupp : ∀ k ∈ s, ∃ L, IsCompact L ∧ L ⊆ (c k).U ∧ ∀ y ∈ (c k).U, y ∉ L → F k k y = 0 := by
    intro k hk
    obtain ⟨L, hLc, hLU, hL⟩ := hρ.tsupp k hk
    refine ⟨L, hLc, hLU, fun y hy hyL => ?_⟩
    have : fderiv ℝ (ρ k) ((c k).φ y) = 0 := by
      by_contra h
      obtain ⟨y', hy', hyy'⟩ := hL _ (support_fderiv_subset ℝ h) ((c k).mapsTo hy)
      exact hyL ((hinj k hk (hLU hy') hy hyy') ▸ hy')
    simp [F, this]
  -- integrability
  have hint1 : ∀ k ∈ s, ∀ m, IntegrableOn (fun y => ρ m ((c k).φ y) * F k k y) (c k).U μ := by
    intro k hk m
    obtain ⟨L, hLc, hLU, hL0⟩ := hFsupp k hk
    refine integrableOn_of_zero_off (K := L) (c k).isOpen ?_ ?_
    · exact ((((hρ.cont m).comp_continuousOn (c k).contDiff.continuousOn).mul
        (hFc k k hk)).mono hLU).integrableOn_compact hLc
    · intro y hy hyL; simp [hL0 y hy hyL]
  have hint2 : ∀ m ∈ s, ∀ k, IntegrableOn (fun x => ρ m ((c m).φ x) * F k m x) (c m).U μ := by
    intro m hm k
    obtain ⟨L, hLc, hLU, hL0⟩ := hρ.compact m hm
    refine integrableOn_of_zero_off (K := L) (c m).isOpen ?_ ?_
    · exact ((((hρ.cont m).comp_continuousOn (c m).contDiff.continuousOn).mul
        (hFc k m hm)).mono hLU).integrableOn_compact hLc
    · intro y hy hyL; simp [hL0 y hy hyL]
  -- (ii) move each `∫ F_k^k` to the partition `ρ`
  have step : ∀ k ∈ s, ∫ y in (c k).U, F k k y ∂μ =
      ∑ m ∈ s, ∫ x in (c m).U, ρ m ((c m).φ x) * F k m x ∂μ := by
    intro k hk
    have h1 : ∫ y in (c k).U, F k k y ∂μ =
        ∑ m ∈ s, ∫ y in (c k).U, ρ m ((c k).φ y) * F k k y ∂μ := by
      rw [← integral_finsetSum _ fun m _ => hint1 k hk m]
      refine setIntegral_congr_fun (c k).isOpen.measurableSet fun y hy => ?_
      rw [← Finset.sum_mul, hρ.sum_eq_one _ ((c k).mapsTo hy), one_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun m hm => ?_
    refine integral_eq_of_transition hE μ (hinj k hk) (hinj m hm) ?_ ?_ ?_
    · intro y hy h
      have h1 : ρ m ((c k).φ y) ≠ 0 := fun h' => h (by simp [h'])
      exact ⟨hy, hρ.support m hm _ ((c k).mapsTo hy) h1⟩
    · intro x hx h
      have h1 : fderiv ℝ (ρ k) ((c m).φ x) ≠ 0 := fun h' => h (by simp [F, h'])
      obtain ⟨L, -, hLU, hL⟩ := hρ.tsupp k hk
      obtain ⟨y, hy, hyx⟩ := hL _ (support_fderiv_subset ℝ h1) ((c m).mapsTo hx)
      exact ⟨hx, y, hLU hy, hyx⟩
    · intro y hy
      have hx := trans_mem hy
      simp only [F]
      rw [hZ k hk y hy.1, hZ m hm _ hx, φ_trans hy, abs_chartDet_trans b N hE (hinj m hm) hy,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  -- (iii) the sum over `k` vanishes pointwise
  have hsum0 : ∀ m ∈ s, ∀ x ∈ (c m).U, ∑ k ∈ s, F k m x = 0 := by
    intro m hm x hx
    have hd : fderiv ℝ (fun p => ∑ k ∈ s, ρ k p) ((c m).φ x) =
        ∑ k ∈ s, fderiv ℝ (ρ k) ((c m).φ x) := by
      have := fderiv_sum (u := s) (A := ρ) (x := (c m).φ x) fun k _ => hρd k _
      simpa [Finset.sum_fn] using this
    have hev : (fun z => ∑ k ∈ s, ρ k ((c m).φ z)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [(c m).isOpen.mem_nhds hx] with z hz
      exact hρ.sum_eq_one _ ((c m).mapsTo hz)
    have h0 : fderiv ℝ (fun z => ∑ k ∈ s, ρ k ((c m).φ z)) x = 0 := by
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hcomp := fderiv_comp (𝕜 := ℝ) (g := fun p => ∑ k ∈ s, ρ k p) (f := (c m).φ) x
      (DifferentiableAt.fun_sum fun k _ => hρd k _) (hφd m x hx)
    simp only [Function.comp_def] at hcomp
    rw [h0, hd] at hcomp
    have := congrArg (fun L => L (A m x)) hcomp
    simp only [zero_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_sum, Finset.sum_apply] at this
    simp only [F]
    rw [this]
  calc ∑ k ∈ s, ∫ y in (c k).U, fderiv ℝ (fun y => ρ k ((c k).φ y)) y (A k y) ∂μ
      = ∑ k ∈ s, ∑ m ∈ s, ∫ x in (c m).U, ρ m ((c m).φ x) * F k m x ∂μ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← step k hk]
        exact setIntegral_congr_fun (c k).isOpen.measurableSet fun y hy => hchain k y hy
    _ = ∑ m ∈ s, ∑ k ∈ s, ∫ x in (c m).U, ρ m ((c m).φ x) * F k m x ∂μ := Finset.sum_comm
    _ = ∑ m ∈ s, ∫ x in (c m).U, ρ m ((c m).φ x) * ∑ k ∈ s, F k m x ∂μ := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← integral_finsetSum _ fun k _ => hint2 m hm k]
        refine setIntegral_congr_fun (c m).isOpen.measurableSet fun x _ => ?_
        rw [Finset.mul_sum]
    _ = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [setIntegral_congr_fun (c m).isOpen.measurableSet fun x hx => by
          rw [hsum0 m hm x hx, mul_zero]]
        simp

end Partition

end PansuC2
