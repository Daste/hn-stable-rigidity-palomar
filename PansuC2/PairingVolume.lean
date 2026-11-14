/-
The volume part of the Hessian of normal fields (CKL-JS Proposition 2.9, the `C³` route).

* `exists_bump_of_compact`, `integral_divB_eq_zero`: `∫_U div A = 0` for a `C¹` chart vector field `A`
  vanishing off a compact subset of `U`.
* `vdotJ_sub_divB` (**Cartan's formula for an arbitrary `C²` map `f`**):
  `v̇_f[w] − div(Σ_k det[e_t, ∂f, (t∘f) w (slot k)] b_k) = det[w, ∂f]`.
* `integral_orient_vmix_eq`: for chart-level fields `V₁ ∈ C²`, `V₂ ∈ C¹` with compact support in the chart,
  `∫ ε v_{V₁V₂} = ∫ ε Σ_k det[V₂, ∂φ with ∂_kφ ← ∂_kV₁]` (Cartan for the maps `φ + rV₁`, differentiated in `r`
  at `0`; the divergence terms integrate to `0` for every `r`).
-/
module

public import PansuC2.ChartMixed
public import PansuC2.ChartPartition
public import PansuC2.PairingAlgebra
public import PansuC2.VolumeVariation

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff Manifold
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

/-! ### `∫ div A = 0` -/

section DivZero

variable [FiniteDimensional ℝ E]

/-- A smooth bump `ψ ∈ [0,1]` equal to `1` near the compact `K ⊆ U`, vanishing off a compact `L ⊆ U`. -/
lemma exists_bump_of_compact {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ψ : E → ℝ, ContDiff ℝ 2 ψ ∧ (∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ y, y ∉ L → ψ y = 0) ∧
      (∀ y ∈ K, ψ =ᶠ[𝓝 y] fun _ => 1) := by
  obtain ⟨L, hLc, hKL, hLU⟩ := exists_compact_between hK hU hKU
  have hd : Disjoint (interior L)ᶜ K := by
    rw [disjoint_compl_left_iff_subset]; exact hKL
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E)
    isOpen_interior.isClosed_compl hK.isClosed hd (n := 2)
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ⟨L, hLc, hLU, fun y hy => ?_⟩, fun y hy => ?_⟩
  · have hy' : y ∈ (interior L)ᶜ := fun h => hy (interior_subset h)
    exact (hf0.filter_mono (nhds_le_nhdsSet hy')).self_of_nhds
  · exact hf1.filter_mono (nhds_le_nhdsSet hy)

variable [MeasurableSpace E] [BorelSpace E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- `∫_U div A = 0` for a `C¹` field `A` on the open `U` vanishing on `U ∖ K`, `K ⊆ U` compact. -/
theorem integral_divB_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {A : E → E} (hA : ContDiffOn ℝ 1 A U)
    (hA0 : ∀ y ∈ U, y ∉ K → A y = 0) : ∫ y in U, divB b A y ∂μ = 0 := by
  obtain ⟨ψ, hψ, ⟨L, hLc, hLU, hL0⟩, hψ1⟩ := exists_bump_of_compact hK hU hKU
  have hAev : ∀ y ∈ U, y ∉ K → A =ᶠ[𝓝 y] fun _ => 0 := by
    intro y hy hyK
    filter_upwards [(hU.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
    exact hA0 z hz.1 hz.2
  have h1 : ∫ y in U, divB b A y ∂μ = ∫ y in U, ψ y * divB b A y ∂μ := by
    refine setIntegral_congr_fun hU.measurableSet fun y hy => ?_
    by_cases hyK : y ∈ K
    · rw [(hψ1 y hyK).eq_of_nhds, one_mul]
    · simp only [divB, (hAev y hy hyK).fderiv_eq, fderiv_const_apply,
        zero_apply, map_zero, Finset.sum_const_zero, mul_zero]
  rw [h1, integral_mul_divB b μ hU hLc hLU (hψ.of_le (by norm_num)).contDiffOn
    (fun y _ hyL => hL0 y hyL) hA, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  by_cases hyK : y ∈ K
  · simp only [(hψ1 y hyK).fderiv_eq, fderiv_const_apply, zero_apply]
  · simp [hA0 y hy hyK]

end DivZero

/-! ### Cartan's formula for an arbitrary `C²` map -/

section Cartan

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- `v̇_f[w] = w_t det[e_t, ∂f] + t(f) Σ_k det[e_t, ∂f with ∂_kf ← ∂_kw]`, the derivative of the volume
density `t det D(z∘·)` at `f` in the direction `w`. -/
def vdotJ (f w : E → V × ℝ) (y : E) : ℝ :=
  (w y).2 * detCol (colsD b f y) eT +
    (f y).2 * ∑ k, detCol (Function.update (colsD b f y) k (fderiv ℝ w y (b k))) eT

/-- **Cartan's formula** for a `C²` map `f`: `v̇_f[w] − div(Σ_k det[e_t, ∂f, (t∘f) w (slot k)] b_k) =
det[w, ∂f]`. -/
theorem vdotJ_sub_divB {f w : E → V × ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hw : DifferentiableAt ℝ w y) :
    vdotJ b f w y - divB b (colVec b (fun _ => eT) (fun z => (f z).2 • w z) f) y =
      detCol (colsD b f y) (w y) := by
  have hfd : DifferentiableAt ℝ f y := hf.differentiableAt (by norm_num)
  have ht : DifferentiableAt ℝ (fun z => (f z).2) y := hfd.snd
  have hwt : DifferentiableAt ℝ (fun z => (f z).2 • w z) y := ht.smul hw
  rw [divB_colVec hf (differentiableAt_const _) hwt]
  simp only [fderiv_const_apply, zero_apply, map_zero,
    Finset.sum_const_zero, zero_add]
  have hdw : ∀ k, fderiv ℝ (fun z => (f z).2 • w z) y (b k) =
      (colsD b f y k).2 • w y + (f y).2 • fderiv ℝ w y (b k) := by
    intro k
    have h1 : HasFDerivAt (fun z => (f z).2)
        ((ContinuousLinearMap.snd ℝ V ℝ).comp (fderiv ℝ f y)) y := hfd.hasFDerivAt.snd
    have h2 : HasFDerivAt (fun z => (f z).2 • w z) _ y := h1.smul hw.hasFDerivAt
    rw [h2.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd']
    rw [add_comm]
    rfl
  simp only [hdw, detCol_update_add, detCol_update_smul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [vdotJ]
  have hcr := congrArg Prod.snd (sum_detCol_update_smul (colsD b f y) eT (w y))
  simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Prod.snd_sub] at hcr
  have heT : (eT : V × ℝ).2 = 1 := rfl
  rw [heT, mul_one] at hcr
  have hsum : ∑ x, (colsD b f y x).2 * detCol (Function.update (colsD b f y) x (w y)) eT =
      detCol (colsD b f y) eT * (w y).2 - detCol (colsD b f y) (w y) := by
    rw [← hcr]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsum]
  ring

end Cartan

/-! ### Continuity for fields given along the chart -/

section ContChart

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E S}

lemma contDiffOn_Wof_comp (hinj : InjOn ch.φ ch.U) {g : E → V × ℝ} {k : ℕ∞}
    (hg : ContDiffOn ℝ k g ch.U) : ContDiffOn ℝ k (Wof ch g ∘ ch.φ) ch.U :=
  hg.congr fun y hy => Wof_apply hinj g hy

lemma continuousOn_vB' {U : V × ℝ → V × ℝ} (hU : ContDiffOn ℝ 1 (U ∘ ch.φ) ch.U) :
    ContinuousOn (vB ch U b) ch.U := by
  have hD : ContinuousOn (fderiv ℝ (U ∘ ch.φ)) ch.U :=
    hU.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  refine continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun j => ?_
  exact ContinuousOn.rip_const (hD.clm_apply continuousOn_const).fst (eV k)

lemma continuousOn_vdens2s_zero' {U W : V × ℝ → V × ℝ} (hU : ContDiffOn ℝ 1 (U ∘ ch.φ) ch.U)
    (hW : ContDiffOn ℝ 1 (W ∘ ch.φ) ch.U) :
    ContinuousOn (fun q : ℝ × E => vdens2s ch U W b q.1 0 q.2) (univ ×ˢ ch.U) := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  have hφ2 := hφ.comp h2 hmap
  have hU2 := hU.continuousOn.comp h2 hmap
  have hW2 := hW.continuousOn.comp h2 hmap
  have hM : ContinuousOn (fun q : ℝ × E => vA ch b q.2 + q.1 • vB ch U b q.2 +
      (0 : ℝ) • vB ch W b q.2) (univ ×ˢ ch.U) :=
    (((continuousOn_vA b).comp h2 hmap).add
      (continuousOn_fst.smul ((continuousOn_vB' b hU).comp h2 hmap))).add
      ((continuousOn_const (c := (0 : ℝ))).smul ((continuousOn_vB' b hW).comp h2 hmap))
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  exact (hW2.snd.mul ((contDiff_detP (n := 0)).continuous.comp_continuousOn hM)).add
    (((hφ2.snd.add (continuousOn_fst.mul hU2.snd)).add (continuousOn_const.mul hW2.snd)).mul
      ((hD.comp_continuousOn hM).clm_apply ((continuousOn_vB' b hW).comp h2 hmap)))

lemma continuousOn_vmixr' {U W : V × ℝ → V × ℝ} (hU : ContDiffOn ℝ 1 (U ∘ ch.φ) ch.U)
    (hW : ContDiffOn ℝ 1 (W ∘ ch.φ) ch.U) :
    ContinuousOn (fun q : ℝ × E => vmixr ch U W b q.1 q.2) (univ ×ˢ ch.U) := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  have hφ2 := hφ.comp h2 hmap
  have hU2 := hU.continuousOn.comp h2 hmap
  have hW2 := hW.continuousOn.comp h2 hmap
  have hM : ContinuousOn (fun q : ℝ × E => vA ch b q.2 + q.1 • vB ch U b q.2) (univ ×ˢ ch.U) :=
    ((continuousOn_vA b).comp h2 hmap).add
      (continuousOn_fst.smul ((continuousOn_vB' b hU).comp h2 hmap))
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (detP (k := 𝔪)))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hBU := (continuousOn_vB' b hU).comp h2 hmap
  have hBW := (continuousOn_vB' b hW).comp h2 hmap
  exact ((hU2.snd.mul ((hD.comp_continuousOn hM).clm_apply hBW)).add
    (hW2.snd.mul ((hD.comp_continuousOn hM).clm_apply hBU))).add
    ((hφ2.snd.add (continuousOn_fst.mul hU2.snd)).mul
      (((hDD.comp_continuousOn hM).clm_apply hBU).clm_apply hBW))

end ContChart

/-! ### The integrated volume Hessian -/

lemma continuousOn_detCol {X : Type*} [TopologicalSpace X] {U : Set X} {w : X → Fin 𝔪 → V × ℝ}
    {a : X → V × ℝ} (hw : ∀ j, ContinuousOn (fun y => w y j) U) (ha : ContinuousOn a U) :
    ContinuousOn (fun y => detCol (w y) (a y)) U := by
  simp only [detCol_eq_detΩ]
  refine continuous_detΩ.comp_continuousOn (continuousOn_pi.mpr fun c => ?_)
  cases c using Fin.cases with
  | zero => simpa using ha
  | succ j => simpa using hw j

section VolHess

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

omit [FiniteDimensional ℂ V] in
lemma integrableOn_of_continuousOn_zero_off (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {f : E → ℝ}
    (hf : ContinuousOn f U) (h0 : ∀ y ∈ U, y ∉ K → f y = 0) : IntegrableOn f U μ :=
  integrableOn_of_zero_off hU ((hf.mono hKU).integrableOn_compact hK) h0

/-- The volume density of `φ + rV₁` in the direction `V₂` is `vdotJ` of the map `φ + rV₁`. -/
lemma vdens2s_Wof (hinj : InjOn ch.φ ch.U) {V₁ V₂ : E → V × ℝ} (h₁ : ContDiffOn ℝ 1 V₁ ch.U)
    (h₂ : ContDiffOn ℝ 1 V₂ ch.U) (r : ℝ) {x : E} (hx : x ∈ ch.U) :
    vdens2s ch (Wof ch V₁) (Wof ch V₂) b r 0 x =
      vdotJ b (fun z => ch.φ z + r • V₁ z) V₂ x := by
  have hφd : DifferentiableAt ℝ ch.φ x :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have h1d : DifferentiableAt ℝ V₁ x :=
    (h₁.contDiffAt (ch.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hcols : colsD b (fun z => ch.φ z + r • V₁ z) x =
      fun j => fderiv ℝ ch.φ x (b j) + r • fderiv ℝ V₁ x (b j) := by
    funext j
    simp only [colsD]
    have h : HasFDerivAt (fun z => ch.φ z + r • V₁ z) (fderiv ℝ ch.φ x + r • fderiv ℝ V₁ x) x :=
      hφd.hasFDerivAt.add (h1d.hasFDerivAt.const_smul r)
    rw [h.fderiv]
    simp
  have hA : vA ch b x + r • vB ch (Wof ch V₁) b x =
      zmat (colsD b (fun z => ch.φ z + r • V₁ z) x) := by
    rw [hcols]
    ext k j
    simp [vA, vB, zmat, fderiv_Wof_comp hinj V₁ hx, rip_add_right, rip_rsmul_right]
  have hB : vB ch (Wof ch V₂) b x = zmat (fun j => fderiv ℝ V₂ x (b j)) := by
    ext k j; simp [vB, zmat, fderiv_Wof_comp hinj V₂ hx]
  simp only [vdens2s, zero_smul, add_zero, zero_mul]
  rw [hA, hB, detP_zmat, fderiv_detP_zmat, vdotJ, Wof_apply hinj _ hx, Wof_apply hinj _ hx]
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]

/-- **The volume Hessian, integrated**: for chart-level `V₁ ∈ C²`, `V₂ ∈ C¹` with `V₂ = 0` off a compact
`K ⊆ U`, `∫ ε v_{V₁V₂} = ∫ ε Σ_k det[V₂, ∂φ with ∂_kφ ← ∂_kV₁]`. -/
theorem integral_orient_vmix_eq (μ : Measure E) [μ.IsAddHaarMeasure] (hN : ChartNormal ch N)
    (hinj : InjOn ch.φ ch.U) {V₁ V₂ : E → V × ℝ} (h₁ : ContDiffOn ℝ 2 V₁ ch.U)
    (h₂ : ContDiffOn ℝ 1 V₂ ch.U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U)
    (h₂0 : ∀ y ∈ ch.U, y ∉ K → V₂ y = 0) :
    ∫ y in ch.U, orientC ch N b y * vmix ch b (Wof ch V₁) (Wof ch V₂) y ∂μ =
      ∫ y in ch.U, orientC ch N b y *
        ∑ k, detCol (Function.update (colsD b ch.φ y) k (fderiv ℝ V₁ y (b k))) (V₂ y) ∂μ := by
  classical
  have hUm : MeasurableSet ch.U := ch.isOpen.measurableSet
  set f : ℝ → E → V × ℝ := fun r z => ch.φ z + r • V₁ z
  set ε := orientC ch N b
  have hε : ContinuousOn ε ch.U := continuousOn_orientC hN b
  have h₁' : ContDiffOn ℝ 1 V₁ ch.U := h₁.of_le (by norm_num)
  have hf2 : ∀ r, ContDiffOn ℝ 2 (f r) ch.U := fun r => ch.contDiff.add (h₁.const_smul r)
  have hV2ev : ∀ y ∈ ch.U, y ∉ K → V₂ =ᶠ[𝓝 y] fun _ => 0 := by
    intro y hy hyK
    filter_upwards [(ch.isOpen.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
    exact h₂0 z hz.1 hz.2
  -- the columns of `f r`
  set cols : ℝ → E → Fin 𝔪 → V × ℝ := fun r z j => fderiv ℝ ch.φ z (b j) + r • fderiv ℝ V₁ z (b j)
  have hcols : ∀ r, ∀ z ∈ ch.U, colsD b (f r) z = cols r z := by
    intro r z hz
    have hφd : DifferentiableAt ℝ ch.φ z :=
      (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hz)).differentiableAt (by norm_num)
    have h1d : DifferentiableAt ℝ V₁ z :=
      (h₁'.contDiffAt (ch.isOpen.mem_nhds hz)).differentiableAt one_ne_zero
    have h : HasFDerivAt (f r) (fderiv ℝ ch.φ z + r • fderiv ℝ V₁ z) z :=
      hφd.hasFDerivAt.add (h1d.hasFDerivAt.const_smul r)
    funext j
    simp only [colsD, h.fderiv, cols, add_apply,
      smul_apply]
  -- step 2: for every `r`, the two integrals agree
  have hstep : ∀ r, ∫ y in ch.U, ε y * vdens2s ch (Wof ch V₁) (Wof ch V₂) b r 0 y ∂μ =
      ∫ y in ch.U, ε y * detCol (cols r y) (V₂ y) ∂μ := by
    intro r
    set A : E → E := colVec b (fun _ => eT) (fun z => (f r z).2 • V₂ z) (f r)
    have hA : ContDiffOn ℝ 1 A ch.U := contDiffOn_colVec (b := b) ch.isOpen (hf2 r)
      contDiffOn_const (((hf2 r).of_le (by norm_num)).snd.smul h₂)
    have hA0 : ∀ y ∈ ch.U, y ∉ K → A y = 0 := by
      intro y hy hyK
      simp only [A, colVec, h₂0 y hy hyK, smul_zero, detCol_update_zero, zero_smul,
        Finset.sum_const_zero]
    -- `ε A` is `C¹` and its divergence is `ε div A`
    have hεA : ContDiffOn ℝ 1 (fun z => ε z • A z) ch.U := by
      intro y hy
      refine (((hA.contDiffAt (ch.isOpen.mem_nhds hy)).const_smul (ε y)).congr_of_eventuallyEq
        ?_).contDiffWithinAt
      filter_upwards [orientC_eventually_eq b hN hy] with z hz
      simp [ε, hz]
    have hdivεA : ∀ y ∈ ch.U, divB b (fun z => ε z • A z) y = ε y * divB b A y := by
      intro y hy
      have hev : (fun z => ε z • A z) =ᶠ[𝓝 y] fun z => ε y • A z := by
        filter_upwards [orientC_eventually_eq b hN hy] with z hz
        simp [ε, hz]
      have hAd : DifferentiableAt ℝ A y :=
        (hA.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
      simp only [divB, hev.fderiv_eq]
      rw [fderiv_fun_const_smul hAd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_apply, map_smul, smul_eq_mul]
    have hzero : ∫ y in ch.U, divB b (fun z => ε z • A z) y ∂μ = 0 :=
      integral_divB_eq_zero b μ ch.isOpen hK hKU hεA fun y hy hyK => by
        simp [hA0 y hy hyK]
    have hpt : ∀ y ∈ ch.U, ε y * vdens2s ch (Wof ch V₁) (Wof ch V₂) b r 0 y =
        ε y * detCol (cols r y) (V₂ y) + divB b (fun z => ε z • A z) y := by
      intro y hy
      have h := vdotJ_sub_divB b ((hf2 r).contDiffAt (ch.isOpen.mem_nhds hy))
        ((h₂.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero)
      rw [vdens2s_Wof b hinj h₁' h₂ r hy, hdivεA y hy, ← hcols r y hy]
      linear_combination ε y * h
    have hcolc : ∀ j, ContinuousOn (fun y => cols r y j) ch.U := by
      intro j
      exact ((ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)).clm_apply
        continuousOn_const).add ((continuousOn_const (c := r)).smul
          ((h₁'.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl).clm_apply continuousOn_const))
    have hint1 : IntegrableOn (fun y => ε y * detCol (cols r y) (V₂ y)) ch.U μ := by
      refine integrableOn_of_continuousOn_zero_off μ ch.isOpen hK hKU
        (hε.mul (continuousOn_detCol hcolc h₂.continuousOn)) fun y hy hyK => ?_
      simp [h₂0 y hy hyK]
    have hint2 : IntegrableOn (fun y => divB b (fun z => ε z • A z) y) ch.U μ := by
      refine integrableOn_of_continuousOn_zero_off μ ch.isOpen hK hKU ?_ fun y hy hyK => ?_
      · have hD := hεA.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
        exact continuousOn_finsetSum _ fun k _ =>
          (LinearMap.continuous_of_finiteDimensional (b.coord k)).comp_continuousOn (hD.clm_apply continuousOn_const)
      · have hev : (fun z => ε z • A z) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [(ch.isOpen.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
          simp [hA0 z hz.1 hz.2]
        simp only [divB, hev.fderiv_eq, fderiv_const_apply, zero_apply,
          map_zero, Finset.sum_const_zero]
    rw [setIntegral_congr_fun hUm hpt, integral_add hint1 hint2, hzero, add_zero]
  -- step 3: the derivative of the left side
  have hw0 : ∀ y ∈ ch.U, y ∉ K → (if y ∈ K then ε y else 0) = 0 := fun y _ hyK => ite_eq_right hyK
  have hwK : ContinuousOn (fun y => if y ∈ K then ε y else 0) K :=
    (hε.mono hKU).congr fun y hy => ite_eq_left hy
  have hU1 : ContDiffOn ℝ 1 (Wof ch V₁ ∘ ch.φ) ch.U := contDiffOn_Wof_comp hinj h₁'
  have hU2 : ContDiffOn ℝ 1 (Wof ch V₂ ∘ ch.φ) ch.U := contDiffOn_Wof_comp hinj h₂
  have hslice : ∀ {F : ℝ × E → ℝ}, ContinuousOn F (univ ×ˢ ch.U) → ∀ t,
      ContinuousOn (fun y => F (t, y)) K := fun hF t => by
    have h1 : ContinuousOn (fun y : E => ((t, y) : ℝ × E)) ch.U :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (hF.comp h1 fun y hy => (⟨mem_univ _, hy⟩ : (t, y) ∈ univ ×ˢ ch.U)).mono hKU
  have hsub : Metric.closedBall (0 : ℝ) 1 ×ˢ K ⊆ univ ×ˢ ch.U := prod_mono (subset_univ _) hKU
  have hvd0 : ∀ r, ∀ y ∈ ch.U, y ∉ K → vdens2s ch (Wof ch V₁) (Wof ch V₂) b r 0 y = 0 := by
    intro r y hy hyK
    rw [vdens2s_Wof b hinj h₁' h₂ r hy, vdotJ, h₂0 y hy hyK, (hV2ev y hy hyK).fderiv_eq]
    simp [detCol_update_zero]
  have hL := hasDerivAt_setIntegral_of_compact (μ := μ) hUm hK hKU hwK hw0 one_pos (s₀ := 0)
    (fun s _ => hslice (continuousOn_vdens2s_zero' b hU1 hU2) s)
    (fun s _ y _ => hasDerivAt_vdens2s_zero b s y)
    ((continuousOn_vmixr' b hU1 hU2).mono hsub)
  have hwe : ∀ {F : E → ℝ}, (∀ y ∈ ch.U, y ∉ K → F y = 0) →
      ∫ y in ch.U, (if y ∈ K then ε y else 0) * F y ∂μ = ∫ y in ch.U, ε y * F y ∂μ := by
    intro F hF
    refine setIntegral_congr_fun hUm fun y hy => ?_
    by_cases hyK : y ∈ K
    · simp [hyK]
    · simp [hyK, hF y hy hyK]
  have hvm0 : ∀ y ∈ ch.U, y ∉ K → vmixr ch (Wof ch V₁) (Wof ch V₂) b 0 y = 0 := by
    intro y hy hyK
    have hB : vB ch (Wof ch V₂) b y = 0 := by
      ext k j
      simp [vB, fderiv_Wof_comp hinj V₂ hy, (hV2ev y hy hyK).fderiv_eq]
    simp [vmixr, Wof_apply hinj _ hy, h₂0 y hy hyK, hB]
  have hL' : HasDerivAt (fun r => ∫ y in ch.U, ε y * vdens2s ch (Wof ch V₁) (Wof ch V₂) b r 0 y ∂μ)
      (∫ y in ch.U, ε y * vmix ch b (Wof ch V₁) (Wof ch V₂) y ∂μ) 0 := by
    have e1 : (fun r => ∫ y in ch.U, (if y ∈ K then ε y else 0) *
        vdens2s ch (Wof ch V₁) (Wof ch V₂) b r 0 y ∂μ) =
        fun r => ∫ y in ch.U, ε y * vdens2s ch (Wof ch V₁) (Wof ch V₂) b r 0 y ∂μ := by
      funext r; exact hwe (hvd0 r)
    rw [e1, hwe (hvm0)] at hL
    refine hL.congr_deriv ?_
    refine setIntegral_congr_fun hUm fun y _ => ?_
    simp [vmixr, vmix]
  -- step 4: the derivative of the right side
  set g' : ℝ → E → ℝ := fun r y =>
    ∑ k, detCol (Function.update (cols r y) k (fderiv ℝ V₁ y (b k))) (V₂ y)
  have hDφ : ContinuousOn (fderiv ℝ ch.φ) ch.U :=
    ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)
  have hDV : ContinuousOn (fderiv ℝ V₁) ch.U := h₁'.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  have hg'c : ContinuousOn (fun q : ℝ × E => g' q.1 q.2) (Metric.closedBall (0 : ℝ) 1 ×ˢ K) := by
    have h2 : ContinuousOn (fun q : ℝ × E => q.2) (Metric.closedBall (0 : ℝ) 1 ×ˢ K) :=
      continuousOn_snd
    have hmap : MapsTo (fun q : ℝ × E => q.2) (Metric.closedBall (0 : ℝ) 1 ×ˢ K) ch.U :=
      fun q hq => hKU hq.2
    have hcol : ∀ k j, ContinuousOn (fun q : ℝ × E =>
        Function.update (cols q.1 q.2) k (fderiv ℝ V₁ q.2 (b k)) j)
        (Metric.closedBall (0 : ℝ) 1 ×ˢ K) := by
      intro k j
      by_cases hjk : j = k
      · rw [hjk]
        simp only [Function.update_self]
        exact (hDV.comp h2 hmap).clm_apply continuousOn_const
      · simp only [Function.update_of_ne hjk, cols]
        exact ((hDφ.comp h2 hmap).clm_apply continuousOn_const).add
          (continuousOn_fst.smul ((hDV.comp h2 hmap).clm_apply continuousOn_const))
    exact continuousOn_finsetSum _ fun k _ => continuousOn_detCol (hcol k)
      (h₂.continuousOn.comp h2 hmap)
  have hR := hasDerivAt_setIntegral_of_compact (μ := μ) hUm hK hKU hwK hw0 one_pos (s₀ := 0)
    (g := fun r y => detCol (cols r y) (V₂ y)) (g' := g') (fun r _ => ?_) (fun r _ y _ => ?_) hg'c
  · have e1 : (fun r => ∫ y in ch.U, (if y ∈ K then ε y else 0) * detCol (cols r y) (V₂ y) ∂μ) =
        fun r => ∫ y in ch.U, ε y * detCol (cols r y) (V₂ y) ∂μ := by
      funext r; exact hwe fun y hy hyK => by simp [h₂0 y hy hyK]
    rw [e1, hwe fun y hy hyK => by simp [g', h₂0 y hy hyK]] at hR
    have e2 : (fun r => ∫ y in ch.U, ε y * vdens2s ch (Wof ch V₁) (Wof ch V₂) b r 0 y ∂μ) =
        fun r => ∫ y in ch.U, ε y * detCol (cols r y) (V₂ y) ∂μ := funext hstep
    rw [e2] at hL'
    rw [hL'.unique hR]
    refine setIntegral_congr_fun hUm fun y _ => ?_
    simp only [g', cols, zero_smul, add_zero]
    rfl
  · exact continuousOn_detCol (fun j => ((hDφ.mono hKU).clm_apply continuousOn_const).add
      ((continuousOn_const (c := r)).smul ((hDV.mono hKU).clm_apply continuousOn_const)))
      (h₂.continuousOn.mono hKU)
  · set u : ℝ → Fin (𝔪 + 1) → V × ℝ := fun r => vecCons (V₂ y) (cols r y)
    set u' : Fin (𝔪 + 1) → ℝ →L[ℝ] V × ℝ := fun c =>
      Fin.cases (motive := fun _ => ℝ →L[ℝ] V × ℝ) 0
        (fun j => (ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ V₁ y (b j))) c
    have hu : ∀ c, HasFDerivAt (fun r => u r c) (u' c) r := by
      intro c
      cases c using Fin.cases with
      | zero => simpa [u, u'] using hasFDerivAt_const (V₂ y) r
      | succ j =>
        simp only [u, u', Matrix.cons_val_succ, Fin.cases_succ, cols]
        exact ((hasFDerivAt_id r).smul_const (fderiv ℝ V₁ y (b j))).const_add _
    have h := (hasFDerivAt_detΩ_comp (E := ℝ) hu).hasDerivAt
    rw [hasFDerivAt_detΩ_comp_apply, Fin.sum_univ_succ] at h
    simp only [detCol_eq_detΩ]
    refine h.congr_deriv ?_
    simp only [g', u, u', Fin.cases_zero, zero_apply, Fin.cases_succ,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
      vecCons_update_zero, ← vecCons_update, detCol_eq_detΩ]
    rw [← detCol_eq_detΩ, map_zero, zero_add]

end VolHess

end PansuC2
