/-
T1, step 1/4: **transport by a `C²` diffeomorphism.** For `Ψ : ℍⁿ ≃ₜ ℍⁿ` with `Ψ, Ψ⁻¹ ∈ C²` and
`det DΨ > 0` (`IsPosDiffeo`), `Ψ(Ω)` is a bounded `C²` domain with defining function `ρ ∘ Ψ⁻¹`, the
charts `Ψ ∘ φ_ℓ` with the partition `χ_ℓ ∘ Ψ⁻¹` form an atlas of `∂(ΨΩ) = Ψ(∂Ω)`, the orientations are
preserved, and therefore (`perimeter_eq`, `volume_eq`)
`P_c(Ψ) = P_H(Ψ Ω)` and `V_c(Ψ) = |Ψ Ω|` for the chart functionals.
-/
module

public import PansuC2.T1.DefiningFunction
public import PansuC2.T1.GaussGreenAux
public import PansuC2.T1.Perimeter
public import PansuC2.T1.Setup
public import PansuC2.T1.Volume

@[expose] public section

open Complex Filter Topology Set MeasureTheory

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ}

lemma g1pair_ofFrameC (p N : StableRigidity.Heis n) (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) :
    g1pair (ofProd p) N (ofFrameC p N) = 1 := by
  rw [g1pair_eq]
  simp only [Θc, ofFrameC, sub_add_cancel, rip_self]
  rw [← hN]; ring

/-- A `C²` diffeomorphism of `ℍⁿ` with positive Jacobian. -/
structure IsPosDiffeo (Ψ : StableRigidity.Heis n ≃ₜ StableRigidity.Heis n) : Prop where
  contDiff : ContDiff ℝ 2 Ψ
  contDiff_symm : ContDiff ℝ 2 Ψ.symm
  det_pos : ∀ x, 0 < LinearMap.det
    (fderiv ℝ Ψ x : StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n)

namespace IsPosDiffeo

variable {Ψ : StableRigidity.Heis n ≃ₜ StableRigidity.Heis n} (hΨ : IsPosDiffeo Ψ)

include hΨ

lemma differentiable : Differentiable ℝ Ψ := hΨ.contDiff.differentiable (by norm_num)

lemma differentiable_symm : Differentiable ℝ Ψ.symm := hΨ.contDiff_symm.differentiable (by norm_num)

lemma fderiv_symm_comp (x : StableRigidity.Heis n) :
    (fderiv ℝ Ψ.symm (Ψ x)).comp (fderiv ℝ Ψ x) = ContinuousLinearMap.id ℝ _ := by
  have h := fderiv_comp x (hΨ.differentiable_symm (Ψ x)) (hΨ.differentiable x)
  rw [Ψ.symm_comp_self, fderiv_id] at h
  exact h.symm

lemma fderiv_comp_symm (x : StableRigidity.Heis n) :
    (fderiv ℝ Ψ x).comp (fderiv ℝ Ψ.symm (Ψ x)) = ContinuousLinearMap.id ℝ _ := by
  have h := fderiv_comp (Ψ x) (hΨ.differentiable (Ψ.symm (Ψ x))) (hΨ.differentiable_symm (Ψ x))
  rw [Ψ.self_comp_symm, fderiv_id, Ψ.symm_apply_apply] at h
  exact h.symm

lemma injective_fderiv (x : StableRigidity.Heis n) : Function.Injective (fderiv ℝ Ψ x) := by
  intro v w h
  have := congrArg (fderiv ℝ Ψ.symm (Ψ x)) h
  have h1 := congrArg (fun T : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n => T v)
    (hΨ.fderiv_symm_comp x)
  have h2 := congrArg (fun T : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n => T w)
    (hΨ.fderiv_symm_comp x)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id] at h1 h2
  rw [← h1, ← h2, this]

variable {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)}

lemma isOpen_image (hΩ : IsOpen Ω) : IsOpen (Ψ '' Ω) := Ψ.isOpenMap Ω hΩ

lemma isBounded_image (hb : Bornology.IsBounded Ω) : Bornology.IsBounded (Ψ '' Ω) :=
  ((hb.isCompact_closure.image Ψ.continuous).isBounded).subset
    (image_mono subset_closure)

lemma fderiv_comp_symm_apply (hD : IsDefFun Ω ρ O) (x : StableRigidity.Heis n) :
    fderiv ℝ (ρ ∘ Ψ.symm) (Ψ x) = (fderiv ℝ ρ x).comp (fderiv ℝ Ψ.symm (Ψ x)) := by
  rw [fderiv_comp (Ψ x) (by rw [Ψ.symm_apply_apply]; exact hD.differentiable x)
    (hΨ.differentiable_symm (Ψ x)), Ψ.symm_apply_apply]

/-- `ρ ∘ Ψ⁻¹` is a defining function of `Ψ Ω`. -/
theorem isDefFun (hD : IsDefFun Ω ρ O) : IsDefFun (Ψ '' Ω) (ρ ∘ Ψ.symm) (Ψ '' O) where
  contDiff := hD.contDiff.comp hΨ.contDiff_symm
  isOpen := Ψ.isOpenMap O hD.isOpen
  frontier_subset := by
    rw [← Ψ.image_frontier]
    exact image_mono hD.frontier_subset
  fderiv_ne := by
    rintro _ ⟨x, hx, rfl⟩ h0
    apply hD.fderiv_ne x hx
    rw [hΨ.fderiv_comp_symm_apply hD] at h0
    have := congrArg (fun T : StableRigidity.Heis n →L[ℝ] ℝ => T.comp (fderiv ℝ Ψ x)) h0
    simp only [ContinuousLinearMap.comp_assoc, hΨ.fderiv_symm_comp,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.zero_comp] at this
    exact this
  inter_eq := by
    ext x'
    constructor
    · rintro ⟨⟨x, hxΩ, rfl⟩, ⟨y, hyO, hy⟩⟩
      have hyx : y = x := Ψ.injective hy
      subst hyx
      have : y ∈ Ω ∩ O := ⟨hxΩ, hyO⟩
      rw [hD.inter_eq] at this
      exact ⟨⟨y, hyO, rfl⟩, by simpa using this.2⟩
    · rintro ⟨⟨y, hyO, rfl⟩, hρ⟩
      have hρ' : ρ y < 0 := by simpa using hρ
      have : y ∈ {x ∈ O | ρ x < 0} := ⟨hyO, hρ'⟩
      rw [← hD.inter_eq] at this
      exact ⟨⟨y, this.1, rfl⟩, ⟨y, hyO, rfl⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The transported chart `Ψ ∘ φ`. -/
def chart (ch : C2Chart E (frontier Ω)) : C2Chart E (frontier (Ψ '' Ω)) where
  U := ch.U
  φ := Ψ ∘ ch.φ
  isOpen := ch.isOpen
  contDiff := hΨ.contDiff.comp_contDiffOn ch.contDiff
  immersion := by
    intro y hy
    have hφd : DifferentiableAt ℝ ch.φ y :=
      (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
    rw [fderiv_comp y (hΨ.differentiable _) hφd]
    exact (hΨ.injective_fderiv _).comp (ch.immersion y hy)
  mapsTo := by
    intro y hy
    rw [← Ψ.image_frontier]
    exact ⟨_, ch.mapsTo hy, rfl⟩
  nhds_image := by
    intro y hy W hW
    obtain ⟨A, hAo, hyA, hAS⟩ := mem_nhdsWithin.mp (ch.nhds_image y hy W hW)
    rw [← Ψ.image_frontier]
    refine mem_nhdsWithin.mpr ⟨Ψ '' A, Ψ.isOpenMap A hAo, ⟨_, hyA, rfl⟩, ?_⟩
    rintro _ ⟨⟨a, haA, rfl⟩, ⟨s, hs, hsa⟩⟩
    have : s = a := Ψ.injective hsa
    subst this
    obtain ⟨w, hw, hwe⟩ := hAS ⟨haA, hs⟩
    exact ⟨w, hw, by simp [hwe]⟩

@[simp] lemma chart_U (ch : C2Chart E (frontier Ω)) : (hΨ.chart ch).U = ch.U := rfl

@[simp] lemma chart_φ (ch : C2Chart E (frontier Ω)) : (hΨ.chart ch).φ = Ψ ∘ ch.φ := rfl

/-- The transported partition of unity `χ_ℓ ∘ Ψ⁻¹`. -/
def data {ι : Type*} {c : ι → C2Chart E (frontier Ω)} (σ : HPerimeterData (frontier Ω) c) :
    HPerimeterData (frontier (Ψ '' Ω)) (fun i => hΨ.chart (c i)) where
  s := σ.s
  χ i := fun p => σ.χ i (Ψ.symm p)
  continuous i := (σ.continuous i).comp Ψ.symm.continuous
  nonneg i p := σ.nonneg i _
  sum_eq_one := by
    intro p hp
    rw [← Ψ.image_frontier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [Homeomorph.symm_apply_apply]
    exact σ.sum_eq_one q hq
  support := by
    intro i hi p hp hne
    rw [← Ψ.image_frontier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [Homeomorph.symm_apply_apply] at hne
    obtain ⟨y, hy, hyq⟩ := σ.support i hi q hq hne
    exact ⟨y, hy, by simp [hyq]⟩
  injOn := fun i hi => Ψ.injective.comp_injOn (σ.injOn i hi)
  compactSupport := by
    intro i hi
    obtain ⟨K, hK, hKU, hK0⟩ := σ.compactSupport i hi
    exact ⟨K, hK, hKU, fun y hy hyK => by simp [hK0 y hy hyK]⟩
  basis := σ.basis

variable [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)

lemma Pc_eq {ι : Type*} {c : ι → C2Chart E (frontier Ω)} (σ : HPerimeterData (frontier Ω) c) :
    σ.Pc b Ψ = (hΨ.data σ).Pc b id := by
  simp only [HPerimeterData.Pc, data, chart_U, chart_φ, Function.comp_apply,
    Homeomorph.symm_apply_apply, Function.id_comp]

lemma Pc_nonneg {ι : Type*} {S : Set (StableRigidity.Heis n)} {c : ι → C2Chart E S}
    (σ : HPerimeterData S c) (Φ : StableRigidity.Heis n → StableRigidity.Heis n) :
    0 ≤ σ.Pc b Φ :=
  Finset.sum_nonneg fun i _ => setIntegral_nonneg (c i).isOpen.measurableSet fun y _ =>
    mul_nonneg (σ.nonneg _ _) (norm_nonneg _)

/-- **`P_c(Ψ) = P_H(Ψ Ω)`.** -/
theorem perimeter_eq (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hD : IsDefFun Ω ρ O)
    {ι : Type*} {c : ι → C2Chart E (frontier Ω)} (σ : HPerimeterData (frontier Ω) c) :
    σ.Pc b Ψ = (StableRigidity.horizontalPerimeter (Ψ '' Ω)).toReal := by
  rw [horizontalPerimeter_eq_Pc (b := b) (hΨ.isOpen_image hΩ) (hΨ.isBounded_image hb)
    (hΨ.isDefFun hD) (hΨ.data σ), ENNReal.toReal_ofReal (hΨ.Pc_nonneg b _ _), hΨ.Pc_eq]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The transported charts have the same orientation (`det DΨ > 0`). -/
lemma orientC_chart (hD : IsDefFun Ω ρ O) (ch : C2Chart E (frontier Ω)) {y : E}
    (hy : y ∈ ch.U) :
    orientC (hΨ.chart ch) (unitN (ρ ∘ Ψ.symm)) b y = orientC ch (unitN ρ) b y := by
  set x := ch.φ y
  set T := fderiv ℝ Ψ x
  set Tinv := fderiv ℝ Ψ.symm (Ψ x)
  have hN := chartNormal_unitN hD ch
  have hD' := hΨ.isDefFun hD
  have hxS : x ∈ frontier Ω := ch.mapsTo hy
  have hΨxS : Ψ x ∈ frontier (Ψ '' Ω) := by rw [← Ψ.image_frontier]; exact ⟨x, hxS, rfl⟩
  set N' := unitN (ρ ∘ Ψ.symm) (Ψ x)
  set n0' := ofFrameC (Ψ x) N'
  have hφd : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hcols : (fun j => fderiv ℝ (hΨ.chart ch).φ y (b j)) =
      fun j => T (fderiv ℝ ch.φ y (b j)) := by
    funext j
    rw [chart_φ, fderiv_comp y (hΨ.differentiable _) hφd]
    rfl
  have hTT : T (Tinv n0') = n0' := by
    have := congrArg (fun L : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n => L n0')
      (hΨ.fderiv_comp_symm x)
    simpa using this
  have h1 : chartDet (hΨ.chart ch) (unitN (ρ ∘ Ψ.symm)) b y =
      LinearMap.det (T : StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) *
        detCol (fun j => fderiv ℝ ch.φ y (b j)) (Tinv n0') := by
    have hm := detCol_map (T : StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n)
      (fun j => fderiv ℝ ch.φ y (b j)) (Tinv n0')
    have hTT' : (T : StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) (Tinv n0') = n0' := hTT
    rw [hTT'] at hm
    unfold chartDet
    rw [hcols]
    exact hm
  have h2 := detCol_chart hN b hy (Tinv n0')
  have h3 : 0 < g1Lin x (unitN ρ x) (Tinv n0') := by
    rw [g1Lin_apply, g1pair_unitN]
    refine mul_pos (inv_pos.mpr (frameNorm_pos (rawN_ne_zero
      (hD.fderiv_ne _ (hD.frontier_subset hxS))))) ?_
    have hchain : fderiv ℝ ρ x (Tinv n0') = fderiv ℝ (ρ ∘ Ψ.symm) (Ψ x) n0' := by
      rw [hΨ.fderiv_comp_symm_apply hD]; rfl
    rw [hchain]
    have hne' := hD'.fderiv_ne _ (hD'.frontier_subset hΨxS)
    have hg := g1pair_unitN (ρ ∘ Ψ.symm) (Ψ x) n0'
    rw [g1pair_ofFrameC _ _ (unitN_unit hne')] at hg
    have hκ := inv_pos.mpr (frameNorm_pos (rawN_ne_zero hne'))
    by_contra hle
    push Not at hle
    have : (frameNorm (rawN (ρ ∘ Ψ.symm) (Ψ x)))⁻¹ * fderiv ℝ (ρ ∘ Ψ.symm) (Ψ x) n0' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hκ.le hle
    linarith
  unfold orientC
  rw [h1, h2, sign_mul, sign_mul, sign_pos (hΨ.det_pos x), sign_pos h3]
  simp

/-- **`V_c(Ψ) = |Ψ Ω|`** (for `det DΨ > 0`). -/
theorem volume_eq (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hD : IsDefFun Ω ρ O)
    {ι : Type*} {c : ι → C2Chart E (frontier Ω)} (σ : HPerimeterData (frontier Ω) c) :
    σ.Vc b (unitN ρ) Ψ = (volume (Ψ '' Ω)).toReal := by
  rw [volume_eq_Vc (b := b) (hΨ.isOpen_image hΩ) (hΨ.isBounded_image hb) (hΨ.isDefFun hD)
    (hΨ.data σ)]
  simp only [HPerimeterData.Vc]
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  simp only [data, chart_φ, Function.comp_apply, Homeomorph.symm_apply_apply, Function.id_comp]
  rw [hΨ.orientC_chart b hD (c i) hy]

end IsPosDiffeo

end PansuC2
