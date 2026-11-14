/-
T2, step R6: **invariance under left translations and dilations.**

The De Giorgi horizontal perimeter `P_H` is invariant under left translations and scales by
`r^{2n+1}` under the Heisenberg dilation `δ_r` (`r > 0`); Lebesgue volume is invariant under left
translations and scales by `r^{2n+2}`. Consequently `HasC2Boundary` and `IsVolumePreservingStable`
are invariant under left translations and dilations (conjugate the variations), so the converse
direction of CKL-RIG Theorem 1.1 ((i) ⇒ (ii)) reduces to the unit Pansu ball.

All maps used here are affine, `T p = A p + b`, with `A (horLift q w) = c • horLift (T q) w`; for
such maps `P_H(T E) = (κ / c) P_H(E)` where `κ = |det A|` (`horizontalPerimeter_image_affine`).
-/
module

public import PansuC2.SurfaceBridge
public import PansuC2.PansuBallBoundary
public import PansuC2.T1.Diffeo
public import PansuC2.T1.Perimeter
public import PansuC2.T1.Stability

@[expose] public section

open Complex Filter Topology Set MeasureTheory Function
open scoped NNReal ContDiff ENNReal

noncomputable section

namespace PansuC2

namespace Inv

open StableRigidity

variable {n : ℕ}


/-! ### Affine homeomorphisms -/

/-- The affine homeomorphism `p ↦ A p + b`. -/
def affH (A : StableRigidity.Heis n ≃L[ℝ] StableRigidity.Heis n) (b : StableRigidity.Heis n) : StableRigidity.Heis n ≃ₜ StableRigidity.Heis n :=
  A.toHomeomorph.trans (Homeomorph.addRight b)

@[simp] lemma affH_apply (A : StableRigidity.Heis n ≃L[ℝ] StableRigidity.Heis n) (b p : StableRigidity.Heis n) : affH A b p = A p + b := rfl

@[simp] lemma affH_symm_apply (A : StableRigidity.Heis n ≃L[ℝ] StableRigidity.Heis n) (b p : StableRigidity.Heis n) :
    (affH A b).symm p = A.symm (p - b) := by
  rw [sub_eq_add_neg]; rfl

lemma contDiff_affH (A : StableRigidity.Heis n ≃L[ℝ] StableRigidity.Heis n) (b : StableRigidity.Heis n) {k : ℕ∞} :
    ContDiff ℝ k (affH A b) := by
  have : ⇑(affH A b) = fun p => A p + b := rfl
  rw [this]; exact A.contDiff.add contDiff_const

lemma contDiff_affH_symm (A : StableRigidity.Heis n ≃L[ℝ] StableRigidity.Heis n) (b : StableRigidity.Heis n) {k : ℕ∞} :
    ContDiff ℝ k (affH A b).symm := by
  have : ⇑(affH A b).symm = fun p => A.symm (p - b) := funext (affH_symm_apply A b)
  rw [this]; exact A.symm.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The divergence of the conjugated field `q ↦ c • A (F (A⁻¹ (q − b)))`. -/
lemma divergence_conj (A : StableRigidity.Heis n ≃L[ℝ] StableRigidity.Heis n) (b : StableRigidity.Heis n) (c : ℝ) {F : StableRigidity.Heis n → StableRigidity.Heis n}
    (hF : Differentiable ℝ F) (p : StableRigidity.Heis n) :
    divergence (fun q => c • A (F (A.symm (q - b)))) p =
      c * divergence F (A.symm (p - b)) := by
  have hd : HasFDerivAt (fun q => c • A (F (A.symm (q - b))))
      (c • ((A : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n).comp
        ((fderiv ℝ F (A.symm (p - b))).comp (A.symm : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n)))) p := by
    have h1 : HasFDerivAt (fun q => A.symm (q - b)) (A.symm : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n) p := by
      have := (A.symm : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n).hasFDerivAt.comp p
        ((hasFDerivAt_id p).sub_const b)
      exact this.congr_fderiv (by ext v <;> simp)
    have h2 := (hF (A.symm (p - b))).hasFDerivAt.comp p h1
    exact ((A : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n).hasFDerivAt.comp p h2).const_smul c
  unfold divergence
  rw [hd.fderiv, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  congr 1
  have : ((((A : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n).comp ((fderiv ℝ F (A.symm (p - b))).comp
      (A.symm : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n))) : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n) : StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) =
      (A.toLinearEquiv).conj (fderiv ℝ F (A.symm (p - b)) : StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) := by
    refine LinearMap.ext fun v => ?_
    simp [LinearEquiv.conj_apply]
  rw [this, LinearMap.trace_conj']


/-! ### Change of variables, perimeter and volume of affine images -/

section Affine

variable (A : StableRigidity.Heis n ≃L[ℝ] StableRigidity.Heis n) (b : StableRigidity.Heis n) {κ : ℝ}

/-- Change of variables for `p ↦ A p + b`, `|det A| = κ` (stated through the image measure). -/
lemma setIntegral_affH (hκ : 0 < κ)
    (hμ : Measure.map (affH A b) volume = ENNReal.ofReal κ⁻¹ • volume) (g : StableRigidity.Heis n → ℝ) (E : Set (StableRigidity.Heis n)) :
    ∫ p in affH A b '' E, g p = κ * ∫ p in E, g (affH A b p) := by
  have hmp : MeasurePreserving (affH A b) volume (ENNReal.ofReal κ⁻¹ • volume) :=
    ⟨(affH A b).continuous.measurable, hμ⟩
  have := hmp.setIntegral_image_emb (affH A b).measurableEmbedding g E
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    at this
  rw [← this, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]

lemma volume_affH_image (hκ : 0 < κ)
    (hμ : Measure.map (affH A b) volume = ENNReal.ofReal κ⁻¹ • volume) (E : Set (StableRigidity.Heis n)) :
    volume (affH A b '' E) = ENNReal.ofReal κ * volume E := by
  have h1 : Measure.map (affH A b) volume (affH A b '' E) = volume E := by
    rw [(affH A b).measurableEmbedding.map_apply,
      preimage_image_eq E (affH A b).injective]
  rw [hμ, Measure.smul_apply, smul_eq_mul] at h1
  rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul hκ.le, mul_inv_cancel₀ hκ.ne',
    ENNReal.ofReal_one, one_mul]

lemma isAdmissibleField_comp {φ : StableRigidity.Heis n → EuclideanSpace ℂ (Fin n)} (hφ : IsAdmissibleField φ)
    (G : StableRigidity.Heis n ≃ₜ StableRigidity.Heis n) (hG : ContDiff ℝ 1 G) : IsAdmissibleField (φ ∘ G) :=
  ⟨hφ.1.comp hG, hφ.2.1.comp_homeomorph G, fun _ => hφ.2.2 _⟩

variable {A b} {c : ℝ}

/-- The horizontal field of `φ ∘ T⁻¹` is the push-forward of the horizontal field of `φ`, up to
the factor `c⁻¹`. -/
lemma horLift_field_conj (hc : c ≠ 0)
    (hA : ∀ q w, A (horLift q w) = c • horLift (affH A b q) w) (φ : StableRigidity.Heis n → EuclideanSpace ℂ (Fin n)) :
    (fun q => horLift q ((φ ∘ (affH A b).symm) q)) =
      fun q => c⁻¹ • A ((fun q => horLift q (φ q)) (A.symm (q - b))) := by
  funext q
  have h := hA (A.symm (q - b)) (φ (A.symm (q - b)))
  have hq : affH A b (A.symm (q - b)) = q := by simp
  rw [hq] at h
  simp only [comp_apply, affH_symm_apply, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

lemma integral_divergence_conj (hc : 0 < c) (hκ : 0 < κ)
    (hA : ∀ q w, A (horLift q w) = c • horLift (affH A b q) w)
    (hμ : Measure.map (affH A b) volume = ENNReal.ofReal κ⁻¹ • volume)
    {φ : StableRigidity.Heis n → EuclideanSpace ℂ (Fin n)} (hφ : IsAdmissibleField φ) (E : Set (StableRigidity.Heis n)) :
    ∫ p in affH A b '' E, divergence (fun q => horLift q ((φ ∘ (affH A b).symm) q)) p =
      (κ / c) * ∫ p in E, divergence (fun q => horLift q (φ q)) p := by
  have hF : Differentiable ℝ (fun q => horLift q (φ q)) :=
    (contDiff_horLift_field hφ.1).differentiable (by norm_num)
  rw [horLift_field_conj hc.ne' hA φ]
  simp_rw [divergence_conj A b c⁻¹ hF]
  rw [setIntegral_affH A b hκ hμ]
  simp only [affH_apply, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  rw [integral_const_mul]
  ring

/-- **Perimeter of an affine image.** If `A (horLift q w) = c • horLift (A q + b) w` and
`|det A| = κ`, then `P_H(A E + b) = (κ / c) P_H(E)`. -/
theorem horizontalPerimeter_affH (hc : 0 < c) (hκ : 0 < κ)
    (hA : ∀ q w, A (horLift q w) = c • horLift (affH A b q) w)
    (hμ : Measure.map (affH A b) volume = ENNReal.ofReal κ⁻¹ • volume) (E : Set (StableRigidity.Heis n)) :
    horizontalPerimeter (affH A b '' E) = ENNReal.ofReal (κ / c) * horizontalPerimeter E := by
  unfold horizontalPerimeter
  simp_rw [ENNReal.mul_iSup]
  apply le_antisymm
  · refine iSup₂_le fun ψ hψ => ?_
    have hφ := isAdmissibleField_comp hψ (affH A b) (contDiff_affH A b)
    have h := integral_divergence_conj hc hκ hA hμ hφ E
    rw [Function.comp_assoc, Homeomorph.self_comp_symm, Function.comp_id] at h
    refine le_iSup₂_of_le (ψ ∘ affH A b) hφ (le_of_eq ?_)
    rw [h, ENNReal.ofReal_mul (by positivity)]
  · refine iSup₂_le fun φ hφ => ?_
    refine le_iSup₂_of_le (φ ∘ (affH A b).symm)
      (isAdmissibleField_comp hφ _ (contDiff_affH_symm A b)) (le_of_eq ?_)
    rw [integral_divergence_conj hc hκ hA hμ hφ E, ENNReal.ofReal_mul (by positivity)]

end Affine

/-! ### Left translations -/

section Translation

/-- `w ↦ Im⟨z₀, w⟩` as a real-linear map. -/
def imL (z₀ : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
  -(Complex.reCLM.comp ((innerSL ℂ (I • z₀)).restrictScalars ℝ))

@[simp] lemma imL_apply (z₀ w : EuclideanSpace ℂ (Fin n)) : imL z₀ w = (herm z₀ w).im := by
  simp [imL, herm_im_eq, rip]

lemma herm_im_add_left (z z' w : EuclideanSpace ℂ (Fin n)) :
    (herm (z + z') w).im = (herm z w).im + (herm z' w).im := by
  simp only [herm_im_eq, rip, smul_add, inner_add_left, Complex.add_re]; ring

lemma herm_im_neg_left (z w : EuclideanSpace ℂ (Fin n)) :
    (herm (-z) w).im = -(herm z w).im := by
  simp only [herm_im_eq, rip, smul_neg, inner_neg_left, Complex.neg_re]

/-- The linear part `(z, t) ↦ (z, t + Im⟨a₁, z⟩)` of the left translation by `a`. -/
def shearL (a : StableRigidity.Heis n) : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n :=
  ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℂ (Fin n)) ℝ).comp
      ((imL a.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ))

@[simp] lemma shearL_apply (a p : StableRigidity.Heis n) :
    shearL a p = (p.1, p.2 + (herm a.1 p.1).im) := by
  ext <;> simp [shearL]

def shearEquiv (a : StableRigidity.Heis n) : StableRigidity.Heis n ≃L[ℝ] StableRigidity.Heis n :=
  ContinuousLinearEquiv.equivOfInverse (shearL a) (shearL (-a))
    (fun p => by ext <;> simp [herm_im_neg_left])
    (fun p => by ext <;> simp [herm_im_neg_left])

@[simp] lemma shearEquiv_apply (a p : StableRigidity.Heis n) : shearEquiv a p = shearL a p := rfl

lemma heisMul_eq_affH (a : StableRigidity.Heis n) : heisMul a = affH (shearEquiv a) a := by
  funext q
  ext
  · simp [heisMul, add_comm]
  · simp [heisMul]; ring

lemma shear_horLift (a q : StableRigidity.Heis n) (w : EuclideanSpace ℂ (Fin n)) :
    shearEquiv a (horLift q w) = (1 : ℝ) • horLift (affH (shearEquiv a) a q) w := by
  ext
  · simp [horLift]
  · simp [horLift, herm_im_add_left]

lemma map_affH_shear (a : StableRigidity.Heis n) :
    Measure.map (affH (shearEquiv a) a) volume =
      ENNReal.ofReal (1 : ℝ)⁻¹ • (volume : Measure (StableRigidity.Heis n)) := by
  rw [inv_one, ENNReal.ofReal_one, one_smul, Measure.volume_eq_prod]
  have h : MeasurePreserving
      (fun p : StableRigidity.Heis n => (p.1 + a.1, p.2 + ((herm a.1 p.1).im + a.2)))
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ))
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ)) := by
    refine MeasurePreserving.skew_product (g := fun z t => t + ((herm a.1 z).im + a.2))
      (measurePreserving_add_right _ a.1) ?_ (Eventually.of_forall fun z => ?_)
    · have : Continuous (uncurry fun (z : EuclideanSpace ℂ (Fin n)) (t : ℝ) =>
          t + ((herm a.1 z).im + a.2)) := by
        simp_rw [← imL_apply]
        fun_prop
      exact this.measurable
    · exact (measurePreserving_add_right _ _).map_eq
  have he : ⇑(affH (shearEquiv a) a) =
      fun p : StableRigidity.Heis n => (p.1 + a.1, p.2 + ((herm a.1 p.1).im + a.2)) := by
    funext p; ext
    · simp
    · simp; ring
  rw [he]; exact h.map_eq

/-- **Left translations preserve the horizontal perimeter**: `P_H(a · E) = P_H(E)`. -/
theorem horizontalPerimeter_heisMul_image (a : StableRigidity.Heis n)
    (E : Set (StableRigidity.Heis n)) :
    horizontalPerimeter (heisMul a '' E) = horizontalPerimeter E := by
  rw [heisMul_eq_affH, horizontalPerimeter_affH one_pos one_pos (shear_horLift a)
    (map_affH_shear a), div_one, ENNReal.ofReal_one, one_mul]

/-- **Left translations preserve volume**: `|a · E| = |E|`. -/
theorem volume_heisMul_image (a : StableRigidity.Heis n) (E : Set (StableRigidity.Heis n)) :
    volume (heisMul a '' E) = volume E := by
  rw [heisMul_eq_affH, volume_affH_image _ _ one_pos (map_affH_shear a), ENNReal.ofReal_one,
    one_mul]

end Translation

/-! ### Dilations -/

section Dilation

variable {r : ℝ}

lemma finrank_real_euclidean_complex :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin]

lemma heisDil_eq_affH (hr : r ≠ 0) : heisDil (n := n) r = affH (dilEquiv hr) 0 := by
  funext q
  simp only [affH_apply, dilEquiv_apply, dilL_apply, add_zero, heisDil]
  ext
  · simp [Complex.coe_smul]
  · simp

lemma dil_horLift (hr : r ≠ 0) (q : StableRigidity.Heis n) (w : EuclideanSpace ℂ (Fin n)) :
    dilEquiv hr (horLift q w) = r • horLift (affH (dilEquiv hr) 0 q) w := by
  ext
  · simp [horLift]
  · simp only [horLift, dilEquiv_apply, dilL_apply, affH_apply, add_zero, Prod.smul_snd,
      smul_eq_mul, herm_im_eq, rip]
    rw [smul_comm, inner_smul_left]
    simp; ring

lemma map_affH_dil (hr : 0 < r) :
    Measure.map (affH (dilEquiv hr.ne') 0) volume =
      ENNReal.ofReal (r ^ (2 * n + 2))⁻¹ • (volume : Measure (StableRigidity.Heis n)) := by
  have : (volume : Measure (StableRigidity.Heis n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have he : ⇑(affH (dilEquiv (n := n) hr.ne') 0) =
      ⇑((dilL r : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n) :
        StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) := by
    funext p; simp
  have hdet := det_dilL (n := n) r
  rw [finrank_real_euclidean_complex] at hdet
  rw [he, Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hdet]; positivity), hdet,
    abs_inv, abs_of_pos (by positivity)]

/-- **Dilations scale the horizontal perimeter**: `P_H(δ_r E) = r^{2n+1} P_H(E)` (`r > 0`). -/
theorem horizontalPerimeter_heisDil_image (hr : 0 < r) (E : Set (StableRigidity.Heis n)) :
    horizontalPerimeter (heisDil r '' E) = ENNReal.ofReal (r ^ (2 * n + 1)) * horizontalPerimeter E := by
  rw [heisDil_eq_affH hr.ne', horizontalPerimeter_affH hr (by positivity) (dil_horLift hr.ne')
    (map_affH_dil hr)]
  congr 2
  field_simp
  ring

/-- **Dilations scale volume**: `|δ_r E| = r^{2n+2} |E|` (`r > 0`). -/
theorem volume_heisDil_image (hr : 0 < r) (E : Set (StableRigidity.Heis n)) :
    volume (heisDil r '' E) = ENNReal.ofReal (r ^ (2 * n + 2)) * volume E := by
  rw [heisDil_eq_affH hr.ne', volume_affH_image _ _ (by positivity) (map_affH_dil hr)]

end Dilation

/-! ### Invariance of `HasC2Boundary` and of stability under diffeomorphisms -/

section Conj

variable (G : StableRigidity.Heis n ≃ₜ StableRigidity.Heis n)

/-- `C²` boundaries are preserved by `C²` diffeomorphisms. -/
theorem hasC2Boundary_image (hG : ContDiff ℝ 2 G) (hGs : ContDiff ℝ 2 G.symm)
    {Ω : Set (StableRigidity.Heis n)} (h : HasC2Boundary Ω) : HasC2Boundary (G '' Ω) := by
  intro p hp
  rw [← G.image_frontier] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨W, hW, hqW, f, hf, hdf, hΩW⟩ := h q hq
  refine ⟨G '' W, G.isOpenMap W hW, mem_image_of_mem G hqW, f ∘ G.symm, ?_, ?_, ?_⟩
  · refine hf.comp hGs.contDiffOn fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  · rintro x ⟨y, hy, rfl⟩ h0
    have hfy : DifferentiableAt ℝ f y :=
      (hf.differentiableOn (by norm_num)).differentiableAt (hW.mem_nhds hy)
    have hsy : DifferentiableAt ℝ G.symm (G y) := hGs.differentiable (by norm_num) _
    have hc : fderiv ℝ (f ∘ G.symm) (G y) = (fderiv ℝ f y).comp (fderiv ℝ G.symm (G y)) := by
      rw [fderiv_comp _ (by rwa [G.symm_apply_apply]) hsy, G.symm_apply_apply]
    have hid : (fderiv ℝ G.symm (G y)).comp (fderiv ℝ G y) = ContinuousLinearMap.id ℝ _ := by
      have := fderiv_comp y hsy (hG.differentiable (by norm_num) y)
      rw [G.symm_comp_self, fderiv_id] at this
      exact this.symm
    apply hdf y hy
    calc fderiv ℝ f y = (fderiv ℝ f y).comp ((fderiv ℝ G.symm (G y)).comp (fderiv ℝ G y)) := by
          rw [hid]; rfl
      _ = (fderiv ℝ (f ∘ G.symm) (G y)).comp (fderiv ℝ G y) := by rw [hc]; rfl
      _ = 0 := by rw [h0]; rfl
  · rw [← image_inter G.injective, hΩW]
    ext x
    simp only [mem_image, mem_ofPred_eq, comp_apply]
    constructor
    · rintro ⟨y, ⟨hy, hfy⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by simpa using hfy⟩
    · rintro ⟨⟨y, hy, rfl⟩, hfy⟩
      exact ⟨y, ⟨hy, by simpa using hfy⟩, rfl⟩

/-- **Volume-preserving stability is preserved by smooth diffeomorphisms that scale perimeter and
volume by constants**: conjugate each variation of `G Ω` by `G`. -/
theorem isVolumePreservingStable_image (hG : ContDiff ℝ ∞ G) (hGs : ContDiff ℝ ∞ G.symm)
    {k κ : ℝ} (hk : 0 < k) (hκ : 0 < κ)
    (hP : ∀ E, horizontalPerimeter (G '' E) = ENNReal.ofReal k * horizontalPerimeter E)
    (hV : ∀ E, volume (G '' E) = ENNReal.ofReal κ * volume E)
    {Ω : Set (StableRigidity.Heis n)} (h : IsVolumePreservingStable Ω) :
    IsVolumePreservingStable (G '' Ω) := by
  intro Ψ hΨ
  set Ψ' : ℝ → StableRigidity.Heis n → StableRigidity.Heis n := fun τ p => G.symm (Ψ τ (G p))
    with hΨ'def
  have himg : ∀ τ, G '' (Ψ' τ '' Ω) = Ψ τ '' (G '' Ω) := fun τ => by
    rw [image_image, image_image]; simp [Ψ']
  have hΨ' : IsVolumePreservingVariation Ω Ψ' := by
    obtain ⟨hs, h0, hv⟩ := hΨ
    refine ⟨?_, ?_, ?_⟩
    · exact hGs.comp (hs.comp (contDiff_fst.prodMk (hG.comp contDiff_snd)))
    · funext p; simp [Ψ', h0]
    · filter_upwards [hv] with τ hτ
      have := hV (Ψ' τ '' Ω)
      rw [himg, hτ, hV Ω] at this
      exact ((ENNReal.mul_right_inj (by simpa using hκ) ENNReal.ofReal_ne_top).1 this).symm
  have hper : perimeterAlong (G '' Ω) Ψ = fun τ => k * perimeterAlong Ω Ψ' τ := by
    funext τ
    simp only [perimeterAlong]
    rw [← himg τ, hP, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le]
  obtain ⟨hd, hd2, h1, h2⟩ := h Ψ' hΨ'
  have hderiv : deriv (perimeterAlong (G '' Ω) Ψ) =
      fun τ => k * deriv (perimeterAlong Ω Ψ') τ := by
    rw [hper]; exact deriv_const_mul_field' k
  refine ⟨hd.mono fun τ hτ => ?_, ?_, ?_, ?_⟩
  · rw [hper]; exact hτ.const_mul k
  · rw [hderiv]; exact hd2.const_mul k
  · rw [hderiv]; simp only [h1, mul_zero]
  · rw [hderiv, deriv_const_mul_field']
    exact mul_nonneg hk.le h2

lemma scaling_symm {k : ℝ} (hk : 0 < k) {μ : Set (StableRigidity.Heis n) → ℝ≥0∞}
    (hP : ∀ E, μ (G '' E) = ENNReal.ofReal k * μ E) (E : Set (StableRigidity.Heis n)) :
    μ (G.symm '' E) = ENNReal.ofReal k⁻¹ * μ E := by
  have h := hP (G.symm '' E)
  rw [image_image] at h
  simp only [Homeomorph.apply_symm_apply, image_id'] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hk.ne',
    ENNReal.ofReal_one, one_mul]

theorem isVolumePreservingStable_image_iff (hG : ContDiff ℝ ∞ G) (hGs : ContDiff ℝ ∞ G.symm)
    {k κ : ℝ} (hk : 0 < k) (hκ : 0 < κ)
    (hP : ∀ E, horizontalPerimeter (G '' E) = ENNReal.ofReal k * horizontalPerimeter E)
    (hV : ∀ E, volume (G '' E) = ENNReal.ofReal κ * volume E) (Ω : Set (StableRigidity.Heis n)) :
    IsVolumePreservingStable (G '' Ω) ↔ IsVolumePreservingStable Ω := by
  refine ⟨fun h => ?_, isVolumePreservingStable_image G hG hGs hk hκ hP hV⟩
  have := isVolumePreservingStable_image G.symm hGs (by simpa using hG) (inv_pos.2 hk)
    (inv_pos.2 hκ) (scaling_symm G hk hP) (scaling_symm G hκ hV) h
  rwa [image_image, show (fun x => G.symm (G x)) = id from funext G.symm_apply_apply,
    image_id] at this

theorem hasC2Boundary_image_iff (hG : ContDiff ℝ 2 G) (hGs : ContDiff ℝ 2 G.symm)
    (Ω : Set (StableRigidity.Heis n)) : HasC2Boundary (G '' Ω) ↔ HasC2Boundary Ω := by
  refine ⟨fun h => ?_, hasC2Boundary_image G hG hGs⟩
  have := hasC2Boundary_image G.symm hGs (by simpa using hG) h
  rwa [image_image, show (fun x => G.symm (G x)) = id from funext G.symm_apply_apply,
    image_id] at this

end Conj

/-! ### Translations and dilations -/

section Main

variable {r : ℝ}

theorem hasC2Boundary_heisMul_image_iff (a : StableRigidity.Heis n)
    (Ω : Set (StableRigidity.Heis n)) : HasC2Boundary (heisMul a '' Ω) ↔ HasC2Boundary Ω := by
  rw [heisMul_eq_affH]
  exact hasC2Boundary_image_iff _ (contDiff_affH _ _) (contDiff_affH_symm _ _) Ω

theorem hasC2Boundary_heisDil_image_iff (hr : 0 < r) (Ω : Set (StableRigidity.Heis n)) :
    HasC2Boundary (heisDil r '' Ω) ↔ HasC2Boundary Ω := by
  rw [heisDil_eq_affH hr.ne']
  exact hasC2Boundary_image_iff _ (contDiff_affH _ _) (contDiff_affH_symm _ _) Ω

theorem isVolumePreservingStable_heisMul_image_iff (a : StableRigidity.Heis n)
    (Ω : Set (StableRigidity.Heis n)) :
    IsVolumePreservingStable (heisMul a '' Ω) ↔ IsVolumePreservingStable Ω := by
  have hP := horizontalPerimeter_heisMul_image a
  have hV := volume_heisMul_image a
  rw [heisMul_eq_affH] at hP hV ⊢
  refine isVolumePreservingStable_image_iff _ (contDiff_affH _ _) (contDiff_affH_symm _ _)
    one_pos one_pos (fun E => ?_) (fun E => ?_) Ω
  · rw [hP, ENNReal.ofReal_one, one_mul]
  · rw [hV, ENNReal.ofReal_one, one_mul]

theorem isVolumePreservingStable_heisDil_image_iff (hr : 0 < r) (Ω : Set (StableRigidity.Heis n)) :
    IsVolumePreservingStable (heisDil r '' Ω) ↔ IsVolumePreservingStable Ω := by
  have hP := horizontalPerimeter_heisDil_image (n := n) hr
  have hV := volume_heisDil_image (n := n) hr
  rw [heisDil_eq_affH hr.ne'] at hP hV ⊢
  exact isVolumePreservingStable_image_iff _ (contDiff_affH _ _) (contDiff_affH_symm _ _)
    (by positivity) (by positivity) hP hV Ω

lemma image_transDil (a : StableRigidity.Heis n) (r : ℝ) (Ω : Set (StableRigidity.Heis n)) :
    (fun q => heisMul a (heisDil r q)) '' Ω = heisMul a '' (heisDil r '' Ω) := by
  rw [image_image]

/-- **R6.** For `r > 0`, `a · δ_r(Ω)` has `C²` boundary iff `Ω` has. -/
theorem hasC2Boundary_transDil_iff (a : StableRigidity.Heis n) (hr : 0 < r)
    (Ω : Set (StableRigidity.Heis n)) :
    HasC2Boundary ((fun q => heisMul a (heisDil r q)) '' Ω) ↔ HasC2Boundary Ω := by
  rw [image_transDil, hasC2Boundary_heisMul_image_iff, hasC2Boundary_heisDil_image_iff hr]

/-- **R6.** For `r > 0`, `a · δ_r(Ω)` is volume-preserving stable iff `Ω` is. In particular the
direction (i) ⇒ (ii) of CKL-RIG Theorem 1.1 reduces to the unit Pansu ball. -/
theorem isVolumePreservingStable_transDil_iff (a : StableRigidity.Heis n) (hr : 0 < r)
    (Ω : Set (StableRigidity.Heis n)) :
    IsVolumePreservingStable ((fun q => heisMul a (heisDil r q)) '' Ω) ↔
      IsVolumePreservingStable Ω := by
  rw [image_transDil, isVolumePreservingStable_heisMul_image_iff,
    isVolumePreservingStable_heisDil_image_iff hr]

/-- **R6.** `P_H(a · δ_r Ω) = r^{2n+1} P_H(Ω)`. -/
theorem horizontalPerimeter_transDil_image (a : StableRigidity.Heis n) (hr : 0 < r)
    (Ω : Set (StableRigidity.Heis n)) :
    horizontalPerimeter ((fun q => heisMul a (heisDil r q)) '' Ω) =
      ENNReal.ofReal (r ^ (2 * n + 1)) * horizontalPerimeter Ω := by
  rw [image_transDil, horizontalPerimeter_heisMul_image, horizontalPerimeter_heisDil_image hr]

/-- **R6.** `|a · δ_r Ω| = r^{2n+2} |Ω|`. -/
theorem volume_transDil_image (a : StableRigidity.Heis n) (hr : 0 < r)
    (Ω : Set (StableRigidity.Heis n)) :
    volume ((fun q => heisMul a (heisDil r q)) '' Ω) =
      ENNReal.ofReal (r ^ (2 * n + 2)) * volume Ω := by
  rw [image_transDil, volume_heisMul_image, volume_heisDil_image hr]

end Main

/-! ### Sanity checks -/

section Sanity

/-- Every translate-dilate `a · δ_r(𝔅)` of the unit Pansu ball has `C²` boundary. -/
theorem hasC2Boundary_transDil_pansuBall (a : StableRigidity.Heis n) {r : ℝ} (hr : 0 < r) :
    HasC2Boundary ((fun q => heisMul a (heisDil r q)) '' pansuBall n) :=
  (hasC2Boundary_transDil_iff a hr _).2 (hasC2Boundary_pansuBall n)

lemma isOpen_pansuBall : IsOpen (pansuBall n) := by
  rw [pansuBall_eq_bubbleP]; exact isOpen_bubbleP

lemma pansuProfile_zero : pansuProfile 0 = Real.pi / 4 := by
  simp [pansuProfile, Real.arccos_zero]; ring

lemma isBounded_pansuBall : Bornology.IsBounded (pansuBall n) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max 1 (Real.pi / 4), fun q hq => ?_⟩
  have h1 := hq.1
  have h2 : pansuProfile ‖q.1‖ ≤ pansuProfile 0 := by
    have := gprof_antitoneOn
      (show (0 : ℝ) ∈ Icc 0 1 by simp) (show ‖q.1‖ ∈ Icc 0 1 from ⟨norm_nonneg _, h1.le⟩)
      (norm_nonneg _)
    exact this
  rw [pansuProfile_zero] at h2
  rw [Prod.norm_def]
  refine max_le_max h1.le ?_
  rw [Real.norm_eq_abs]; linarith [hq.2]

lemma zero_mem_pansuBall : (0 : StableRigidity.Heis n) ∈ pansuBall n := by
  refine ⟨by simp, ?_⟩
  simp only [Prod.snd_zero, abs_zero, Prod.fst_zero, norm_zero, pansuProfile_zero]
  positivity

/-- The volume scaling is not degenerate: `0 < |𝔅| < ∞`, so `|δ_r 𝔅| = r^{2n+2}|𝔅|` really
distinguishes the radii. -/
lemma volume_pansuBall_pos_lt_top :
    0 < volume (pansuBall n) ∧ volume (pansuBall n) < ⊤ := by
  have := volume_pos_toReal (isOpen_pansuBall (n := n)) isBounded_pansuBall ⟨0, zero_mem_pansuBall⟩
  rw [ENNReal.toReal_pos_iff] at this
  exact this

end Sanity

end Inv

end PansuC2
