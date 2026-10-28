/-
**the normalization H₀ = 2n by a dilation** : dilation of the data of a hypersurface and the unnormalized form of
CKL-RIG Theorem 1.1.

For `r > 0` the dilation `δ_r(z,t) = (rz, r²t)` (`dilL r`) maps a hypersurface `S` with atlas `c`, unit
normal `N` and partition of unity `σ` to `δ_r S` with
* the atlas `δ_r ∘ φ_i` on the same domains (`C2Chart.dilate`, `dilAtlas`);
* the unit normal `N'(δ_r p) = (r N_H, N_T)/|(r N_H, N_T)|` in frame coordinates (`dilNormal`, `dilN`):
  `dδ_r` multiplies horizontal frame components by `r` and the `T`-component by `r²`, so `(r N_H, N_T)`
  is `g₁`-orthogonal to `dδ_r(T_pΣ)`;
* the partition `χ_i ∘ δ_r⁻¹` (`HPerimeterData.dilate`), same basis.
Then `IsUnitNormal`, `IsC3Reg`, `VPStable` and `V_c(Id) > 0` are preserved, `P_c`, `V_c` of `δ_r S` are
those of `S` precomposed with `δ_r` (so `P₀(δ_rΣ) = r^{2n+1}P₀(Σ)`, `|δ_rΩ| = r^{2n+2}|Ω|`), and
`H₀' (δ_r p) = H₀(p)/r` (`H0C_dilate`), i.e. `H₀ ∘ δ_r⁻¹ = r H₀'`. With `H₀ ≡ h > 0` (CKL-RIG Lemma 3.1,) the dilate by `r = h/(2n)` has `H₀ ≡ 2n` and `C2_rigidity_final` applies (`C2_rigidity_general`).
-/
module

public import PansuC2.RigidityC3Final

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

/-! ### The dilated normal (pointwise) -/

/-- `r²|M_H|² + M_T²`, the squared length of `(r M_H, M_T)`. -/
def dilQ (r : ℝ) (M : V × ℝ) : ℝ := r ^ 2 * ‖M.1‖ ^ 2 + M.2 ^ 2

/-- The normal of `δ_r Σ` at `δ_r p` in frame coordinates, given the normal `M` of `Σ` at `p`:
`(r M_H, M_T)/|(r M_H, M_T)|`. -/
def dilNormal (r : ℝ) (M : V × ℝ) : V × ℝ :=
  (((Real.sqrt (dilQ r M))⁻¹ * r) • M.1, (Real.sqrt (dilQ r M))⁻¹ * M.2)

lemma dilQ_pos {r : ℝ} (hr : r ≠ 0) {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) : 0 < dilQ r M := by
  unfold dilQ
  by_cases h : M.1 = 0
  · rw [h, norm_zero] at hM ⊢; nlinarith
  · have : 0 < ‖M.1‖ := norm_pos_iff.mpr h
    positivity

lemma dilNormal_unit {r : ℝ} (hr : r ≠ 0) {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) :
    ‖(dilNormal r M).1‖ ^ 2 + (dilNormal r M).2 ^ 2 = 1 := by
  have hq := dilQ_pos hr hM
  have hs := Real.sq_sqrt hq.le
  have hs0 : Real.sqrt (dilQ r M) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  simp only [dilNormal, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [inv_pow, hs]
  unfold dilQ at hq ⊢
  field_simp

lemma dilNormal_one {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) : dilNormal 1 M = M := by
  have : dilQ 1 M = 1 := by simp [dilQ, hM]
  ext <;> simp [dilNormal, this]

lemma dilNormal_eq {r s : ℝ} {M : V × ℝ} (hs : Real.sqrt (dilQ r M) = s) :
    dilNormal r M = ((s⁻¹ * r) • M.1, s⁻¹ * M.2) := by
  rw [dilNormal, hs]

lemma dilNormal_inv {r : ℝ} (hr : r ≠ 0) {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) :
    dilNormal r⁻¹ (dilNormal r M) = M := by
  have hq := dilQ_pos hr hM
  set k := (Real.sqrt (dilQ r M))⁻¹ with hk
  have hk0 : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr hq)
  have e1 : dilNormal r M = ((k * r) • M.1, k * M.2) := dilNormal_eq rfl
  clear_value k
  have hq' : dilQ r⁻¹ (dilNormal r M) = k ^ 2 := by
    rw [e1, dilQ]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    linear_combination hM
  have hs : Real.sqrt (dilQ r⁻¹ (dilNormal r M)) = k := by
    rw [hq', Real.sqrt_sq hk0.le]
  rw [dilNormal_eq hs, e1]
  ext
  · simp only [smul_smul]
    rw [show k⁻¹ * r⁻¹ * (k * r) = 1 by field_simp, one_smul]
  · simp only
    field_simp

lemma dilNormal_fst {r : ℝ} (M : V × ℝ) :
    (dilNormal r M).1 = ((Real.sqrt (dilQ r M))⁻¹ * r) • M.1 := rfl

lemma dilNormal_fst_ne_zero {r : ℝ} (hr : 0 < r) {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) :
    (dilNormal r M).1 ≠ 0 ↔ M.1 ≠ 0 := by
  have hc : (Real.sqrt (dilQ r M))⁻¹ * r ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (dilQ_pos hr.ne' hM)).ne') hr.ne'
  rw [dilNormal_fst, Ne, smul_eq_zero, not_or]
  exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

/-- `ν_H` is unchanged by the dilation of the normal. -/
lemma nuOf_dilNormal {r : ℝ} (hr : 0 < r) {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) :
    nuOf (dilNormal r M) = nuOf M := by
  have hc : 0 < (Real.sqrt (dilQ r M))⁻¹ * r :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (dilQ_pos hr.ne' hM))) hr
  set c := (Real.sqrt (dilQ r M))⁻¹ * r
  simp only [nuOf, dilNormal_fst, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  rw [← Complex.coe_smul, smul_smul, mul_inv, ← Complex.ofReal_mul]
  congr 2
  by_cases h : ‖M.1‖ = 0
  · simp [h]
  · have hs : 0 < Real.sqrt (dilQ r M) := Real.sqrt_pos.mpr (dilQ_pos hr.ne' hM)
    rw [abs_of_pos (by positivity : 0 < (Real.sqrt (dilQ r M))⁻¹ * r)]
    field_simp

/-- The horizontal tangent space is unchanged. -/
lemma horSpace_dilNormal {r : ℝ} (hr : 0 < r) {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) :
    horSpace (dilNormal r M) = horSpace M := by
  have hc : (Real.sqrt (dilQ r M))⁻¹ * r ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (dilQ_pos hr.ne' hM)).ne') hr.ne'
  rw [horSpace, horSpace, dilNormal_fst, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc)]

/-- `g₁(N', dδ_r v)` at `δ_r p` is a positive multiple of `g₁(N, v)` at `p`. -/
lemma g1pair_dilNormal (r : ℝ) (p M v : V × ℝ) :
    g1pair (Heis.ofProd (dilL r p)) (dilNormal r M) (dilL r v) =
      (Real.sqrt (dilQ r M))⁻¹ * r ^ 2 * g1pair (Heis.ofProd p) M v := by
  simp only [g1pair_eq, Θc, dilNormal, dilL_apply, rip_rsmul_left, rip_rsmul_right]
  rw [show I • (r • p.1) = r • (I • p.1) from smul_comm _ _ _, rip_rsmul_left]
  ring

lemma contDiffAt_dilNormal {r : ℝ} {M : V × ℝ} (hM : 0 < dilQ r M) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (dilNormal r) M := by
  have hq : ContDiff ℝ k (dilQ r : V × ℝ → ℝ) :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_fst)).add (contDiff_snd.pow 2)
  have hs : ContDiffAt ℝ k (fun M : V × ℝ => (Real.sqrt (dilQ r M))⁻¹) M :=
    (hq.contDiffAt.sqrt hM.ne').inv (Real.sqrt_pos.mpr hM).ne'
  exact ((hs.mul contDiffAt_const).smul contDiffAt_fst).prodMk (hs.mul contDiffAt_snd)

/-! ### The dilated hypersurface -/

lemma dilL_inv_dilL {r : ℝ} (hr : r ≠ 0) (p : V × ℝ) : dilL r⁻¹ (dilL r p) = p := by
  ext <;> simp [smul_smul, hr]

lemma dilL_dilL_inv {r : ℝ} (hr : r ≠ 0) (p : V × ℝ) : dilL r (dilL r⁻¹ p) = p := by
  ext <;> simp [smul_smul, hr]

lemma dilL_comm (r s : ℝ) : (dilL r : (V × ℝ) →L[ℝ] V × ℝ) ∘ dilL s = dilL s ∘ dilL r := by
  funext p; ext <;> simp [smul_smul, mul_comm] <;> ring

/-- `δ_r` (`r ≠ 0`) as a continuous linear equivalence of `V × ℝ`. -/
def dilE {r : ℝ} (hr : r ≠ 0) : (V × ℝ) ≃L[ℝ] V × ℝ :=
  ContinuousLinearEquiv.equivOfInverse (dilL r) (dilL r⁻¹) (dilL_inv_dilL hr) (dilL_dilL_inv hr)

@[simp] lemma coe_dilE {r : ℝ} (hr : r ≠ 0) : ⇑(dilE (V := V) hr) = dilL r := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fderiv_dilL_comp {f : E → V × ℝ} {y : E} (hf : DifferentiableAt ℝ f y) (r : ℝ) :
    fderiv ℝ (dilL r ∘ f) y = (dilL r).comp (fderiv ℝ f y) :=
  ((dilL r).hasFDerivAt.comp y hf.hasFDerivAt).fderiv

lemma C2Chart.differentiableAt {S : Set (V × ℝ)} (ch : C2Chart E S) {y : E} (hy : y ∈ ch.U) :
    DifferentiableAt ℝ ch.φ y :=
  (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)

/-- The dilated chart `δ_r ∘ φ` of `δ_r S` (same domain). -/
def C2Chart.dilate {S : Set (V × ℝ)} {r : ℝ} (hr : r ≠ 0) (ch : C2Chart E S) :
    C2Chart E (dilL r '' S) where
  U := ch.U
  φ := dilL r ∘ ch.φ
  isOpen := ch.isOpen
  contDiff := (dilL r).contDiff.comp_contDiffOn ch.contDiff
  immersion y hy := by
    rw [fderiv_dilL_comp (ch.differentiableAt hy)]
    exact (dilE hr).injective.comp (ch.immersion y hy)
  mapsTo y hy := ⟨ch.φ y, ch.mapsTo hy, rfl⟩
  nhds_image y hy W hW := by
    have h : (dilE hr).toHomeomorph '' (ch.φ '' W) ∈
        Filter.map (dilE hr).toHomeomorph (𝓝[S] (ch.φ y)) := image_mem_map (ch.nhds_image y hy W hW)
    rw [(dilE hr).toHomeomorph.isEmbedding.map_nhdsWithin_eq] at h
    rw [image_comp]
    simpa using h

/-- The dilated atlas `δ_r ∘ φ_i` of `δ_r S`. -/
def dilAtlas {S : Set (V × ℝ)} {ι : Type*} {r : ℝ} (hr : r ≠ 0) (c : ι → C2Chart E S) :
    ι → C2Chart E (dilL r '' S) := fun i => (c i).dilate hr

/-- The unit normal of `δ_r S`: `N'(q) = dilNormal r (N(δ_r⁻¹ q))`. -/
def dilN (r : ℝ) (N : V × ℝ → V × ℝ) (q : V × ℝ) : V × ℝ := dilNormal r (N (dilL r⁻¹ q))

lemma dilN_dilL {r : ℝ} (hr : r ≠ 0) (N : V × ℝ → V × ℝ) (p : V × ℝ) :
    dilN r N (dilL r p) = dilNormal r (N p) := by
  rw [dilN, dilL_inv_dilL hr]

variable [FiniteDimensional ℂ V]

/-- **the normalization H₀ = 2n by a dilation: the unit normal is preserved.** -/
theorem IsUnitNormal.dilate {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S}
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) {r : ℝ} (hr : r ≠ 0) :
    IsUnitNormal (dilL r '' S) (dilAtlas hr c) (dilN r N) where
  unit := by
    rintro _ ⟨x, hx, rfl⟩
    rw [dilN_dilL hr]; exact dilNormal_unit hr (hN.unit x hx)
  normal i y hy v := by
    change g1pair (Heis.ofProd (dilL r ((c i).φ y))) (dilN r N (dilL r ((c i).φ y)))
      (fderiv ℝ (dilL r ∘ (c i).φ) y v) = 0
    rw [dilN_dilL hr, fderiv_dilL_comp ((c i).differentiableAt hy), ContinuousLinearMap.comp_apply,
      g1pair_dilNormal, hN.normal i y hy v, mul_zero]
  contDiff i := by
    have e : dilN r N ∘ (dilAtlas hr c i).φ = dilNormal r ∘ (N ∘ (c i).φ) := by
      funext y; exact dilN_dilL hr N _
    rw [e]
    intro y hy
    exact (contDiffAt_dilNormal (dilQ_pos hr (hN.unit _ ((c i).mapsTo hy)))).comp_contDiffWithinAt
      y (hN.contDiff i y hy)

lemma regSet_dilate {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S}
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) {r : ℝ} (hr : 0 < r) (i : ι) :
    {y | y ∈ (dilAtlas hr.ne' c i).U ∧ (dilN r N ((dilAtlas hr.ne' c i).φ y)).1 ≠ 0} =
      {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} := by
  ext y
  change y ∈ (c i).U ∧ (dilN r N (dilL r ((c i).φ y))).1 ≠ 0 ↔ _
  rw [dilN_dilL hr.ne']
  constructor
  · rintro ⟨hy, h⟩; exact ⟨hy, (dilNormal_fst_ne_zero hr (hN.unit _ ((c i).mapsTo hy))).mp h⟩
  · rintro ⟨hy, h⟩; exact ⟨hy, (dilNormal_fst_ne_zero hr (hN.unit _ ((c i).mapsTo hy))).mpr h⟩

/-- **the normalization H₀ = 2n by a dilation: `C³` regularity on `Σ_reg` is preserved.** -/
theorem IsC3Reg.dilate {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S}
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (h3 : IsC3Reg c N) {r : ℝ} (hr : 0 < r) :
    IsC3Reg (dilAtlas hr.ne' c) (dilN r N) where
  chart i := by
    rw [regSet_dilate hN hr i]
    exact (dilL r).contDiff.comp_contDiffOn (h3.chart i)
  normal i := by
    rw [regSet_dilate hN hr i]
    have e : (fun y => dilN r N ((dilAtlas hr.ne' c i).φ y)) = dilNormal r ∘ fun y => N ((c i).φ y) := by
      funext y; exact dilN_dilL hr.ne' N _
    rw [e]
    intro y hy
    exact (contDiffAt_dilNormal (dilQ_pos hr.ne' (hN.unit _ ((c i).mapsTo hy.1)))).comp_contDiffWithinAt
      y (h3.normal i y hy)

local notation "𝔪" => Module.finrank ℝ V

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- `det[δ_r a, δ_r w_1, …, δ_r w_{2n}] = r^{2n+2} det[a, w_1, …, w_{2n}]`. -/
lemma detCol_dilL (r : ℝ) (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) :
    detCol (fun j => dilL r (w j)) (dilL r a) = r ^ (𝔪 + 2) * detCol w a := by
  set u : Fin (𝔪 + 1) → ℝ := Matrix.vecCons (r ^ 2) fun _ => r
  have hM : coordMat (Matrix.vecCons (dilL r a) fun j => dilL r (w j)) =
      Matrix.of fun i j => u i * coordMat (Matrix.vecCons a w) i j := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [coordMat, u, rip_rsmul_right]
  rw [detCol_apply, detCol_apply, hM, Matrix.det_mul_column]
  simp only [u, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The `g₁`-pairing of `N(p)` with `δ_r⁻¹` of the coordinate normal of `δ_r Σ` at `δ_r p`. -/
lemma g1pair_ofFrameC_dilNormal {r : ℝ} (hr : r ≠ 0) (p M : V × ℝ) :
    g1pair (Heis.ofProd p) M (dilL r⁻¹ (ofFrameC (dilL r p) (dilNormal r M))) =
      (Real.sqrt (dilQ r M))⁻¹ * (‖M.1‖ ^ 2 + (r ^ 2)⁻¹ * M.2 ^ 2) := by
  simp only [g1pair_eq, Θc, ofFrameC, dilNormal, dilL_apply, smul_smul, rip_rsmul_right,
    rip_self]
  rw [show I • (r • p.1) = r • (I • p.1) from smul_comm _ _ _, rip_rsmul_left]
  field_simp
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Frame sums depend on `M` only through the horizontal tangent space `horSpace M`. -/
lemma frameSum_congr_horSpace {M M' : V × ℝ} (h : horSpace M = horSpace M') (f : V → ℝ) :
    frameSum M f = frameSum M' f := by
  have key : ∀ K K' : Submodule ℝ V, K = K' →
      (∑ k, f (stdOrthonormalBasis ℝ K k : V)) = ∑ k, f (stdOrthonormalBasis ℝ K' k : V) := by
    rintro K _ rfl; rfl
  exact key _ _ h

variable [FiniteDimensional ℝ E]

/-- The horizontal lift in the dilated chart: `lift' X = r⁻¹ lift X` (`dδ_r` multiplies horizontal
vectors by `r`). -/
lemma lift_dilate (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) {S : Set (V × ℝ)}
    {ch : C2Chart E S} {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N) {r : ℝ} (hr : r ≠ 0) {y : E}
    (hy : y ∈ ch.U) {X : V} (hX : X ∈ horSpace (N (ch.φ y))) :
    lift (ch.dilate hr) y X = r⁻¹ • lift ch y X := by
  apply lift_eq_of_fderiv (ch := ch.dilate hr) hy
  change fderiv ℝ (dilL r ∘ ch.φ) y _ = hor (dilL r (ch.φ y)) X
  rw [fderiv_dilL_comp (ch.differentiableAt hy), ContinuousLinearMap.comp_apply, map_smul,
    fderiv_lift hE hN hy hX]
  ext
  · simp [hor, smul_smul, hr]
  · simp only [hor, dilL_apply, Prod.smul_snd, smul_eq_mul]
    rw [show I • (r • (ch.φ y).1) = r • (I • (ch.φ y).1) from smul_comm _ _ _, rip_rsmul_left]
    field_simp

/-- **the normalization H₀ = 2n by a dilation: scaling of the horizontal mean curvature**, `H₀'(δ_r p) = H₀(p)/r`
(i.e. `H₀ = r · H₀' ∘ δ_r`), pointwise in every chart. -/
theorem H0C_dilate (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) {S : Set (V × ℝ)} {ι : Type*}
    {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) {r : ℝ} (hr : 0 < r)
    (i : ι) {y : E} (hy : y ∈ (c i).U) :
    H0C (dilAtlas hr.ne' c i) (dilN r N) y = r⁻¹ * H0C (c i) N y := by
  have hM := hN.unit _ ((c i).mapsTo hy)
  have hnu : nuC (dilAtlas hr.ne' c i) (dilN r N) =ᶠ[𝓝 y] nuC (c i) N := by
    filter_upwards [(c i).isOpen.mem_nhds hy] with y' hy'
    change nuOf (dilN r N (dilL r ((c i).φ y'))) = nuOf (N ((c i).φ y'))
    rw [dilN_dilL hr.ne', nuOf_dilNormal hr (hN.unit _ ((c i).mapsTo hy'))]
  have hpt : dilN r N ((dilAtlas hr.ne' c i).φ y) = dilNormal r (N ((c i).φ y)) :=
    dilN_dilL hr.ne' N _
  rw [H0C, H0C, hnu.fderiv_eq, hpt, frameSum_congr_horSpace (horSpace_dilNormal hr hM), frameSum,
    frameSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hX := (hframe (N ((c i).φ y)) k).2
  change rip (fderiv ℝ (nuC (c i) N) y (lift ((c i).dilate hr.ne') y _)) _ = _
  rw [lift_dilate hE (hN.chart i) hr.ne' hy hX, map_smul, rip_rsmul_left]

/-- `H₀ ≡ h` on `Σ_reg` implies `H₀' ≡ h/r` on `(δ_r Σ)_reg`. -/
theorem HZeroEq.dilate (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) {S : Set (V × ℝ)}
    {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) {r : ℝ}
    (hr : 0 < r) {h : ℝ} (hH : HZeroEq c N h) :
    HZeroEq (dilAtlas hr.ne' c) (dilN r N) (r⁻¹ * h) := by
  intro i y hy hreg
  have hreg' : (N ((c i).φ y)).1 ≠ 0 := by
    have : (dilN r N ((dilAtlas hr.ne' c i).φ y)).1 ≠ 0 := hreg
    rwa [show (dilAtlas hr.ne' c i).φ y = dilL r ((c i).φ y) from rfl, dilN_dilL hr.ne',
      dilNormal_fst_ne_zero hr (hN.unit _ ((c i).mapsTo hy))] at this
  rw [H0C_dilate hE hN hr i hy, hH i y hy hreg']

variable [MeasurableSpace E] [BorelSpace E]

namespace HPerimeterData

variable {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S}

/-- The partition of unity of `δ_r S`: `χ_i ∘ δ_r⁻¹`, same charts, same basis. -/
def dilate (σ : HPerimeterData S c) {r : ℝ} (hr : r ≠ 0) :
    HPerimeterData (dilL r '' S) (dilAtlas hr c) where
  s := σ.s
  χ i := σ.χ i ∘ dilL r⁻¹
  continuous i := (σ.continuous i).comp (dilL r⁻¹).continuous
  nonneg i p := σ.nonneg i _
  sum_eq_one := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, dilL_inv_dilL hr]
    exact σ.sum_eq_one x hx
  support i hi := by
    rintro _ ⟨x, hx, rfl⟩ h
    simp only [Function.comp_apply, dilL_inv_dilL hr] at h
    obtain ⟨y, hy, hyx⟩ := σ.support i hi x hx h
    exact ⟨y, hy, by simp [dilAtlas, C2Chart.dilate, hyx]⟩
  injOn i hi := (dilE hr).injective.comp_injOn (σ.injOn i hi)
  compactSupport i hi := by
    obtain ⟨K, hK, hKU, hz⟩ := σ.compactSupport i hi
    refine ⟨K, hK, hKU, fun y hy hyK => ?_⟩
    show σ.χ i (dilL r⁻¹ (dilL r ((c i).φ y))) = 0
    rw [dilL_inv_dilL hr]; exact hz y hy hyK
  basis := σ.basis

variable (σ : HPerimeterData S c) {r : ℝ}

lemma dilate_χ (hr : r ≠ 0) (i : ι) (y : E) :
    (σ.dilate hr).χ i ((dilAtlas hr c i).φ y) = σ.χ i ((c i).φ y) := by
  show σ.χ i (dilL r⁻¹ (dilL r ((c i).φ y))) = _
  rw [dilL_inv_dilL hr]

/-- The orientation of the dilated charts relative to the dilated normal is unchanged. -/
lemma orientC_dilate {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (hr : 0 < r)
    (b : Module.Basis (Fin 𝔪) ℝ E) {i : ι} {y : E} (hy : y ∈ (c i).U) :
    orientC (dilAtlas hr.ne' c i) (dilN r N) b y = orientC (c i) N b y := by
  set p := (c i).φ y
  set M := N p
  have hM := hN.unit p ((c i).mapsTo hy)
  set n0 := ofFrameC (dilL r p) (dilNormal r M)
  have hd : ∀ j, fderiv ℝ (dilAtlas hr.ne' c i).φ y (b j) = dilL r (fderiv ℝ (c i).φ y (b j)) :=
    fun j => by
      change fderiv ℝ (dilL r ∘ (c i).φ) y (b j) = _
      rw [fderiv_dilL_comp ((c i).differentiableAt hy)]; rfl
  have hcd : chartDet (dilAtlas hr.ne' c i) (dilN r N) b y =
      r ^ (𝔪 + 2) * g1pair (Heis.ofProd p) M (dilL r⁻¹ n0) * chartDet (c i) N b y := by
    have e1 : chartDet (dilAtlas hr.ne' c i) (dilN r N) b y =
        detCol (fun j => dilL r (fderiv ℝ (c i).φ y (b j))) (dilL r (dilL r⁻¹ n0)) := by
      rw [dilL_dilL_inv hr.ne', chartDet]
      simp only [hd]
      change detCol _ (ofFrameC (dilL r p) (dilN r N (dilL r p))) = _
      rw [dilN_dilL hr.ne']
    rw [e1, detCol_dilL, detCol_chart (hN.chart i) b hy, g1Lin_apply, mul_assoc]
  have hpos : 0 < r ^ (𝔪 + 2) * g1pair (Heis.ofProd p) M (dilL r⁻¹ n0) := by
    rw [g1pair_ofFrameC_dilNormal hr.ne']
    have hq := Real.sqrt_pos.mpr (dilQ_pos hr.ne' hM)
    have : 0 < ‖M.1‖ ^ 2 + (r ^ 2)⁻¹ * M.2 ^ 2 := by
      by_cases h : M.1 = 0
      · rw [h, norm_zero] at hM ⊢
        have : M.2 ^ 2 = 1 := by linarith
        rw [this]; positivity
      · have := norm_pos_iff.mpr h; positivity
    positivity
  rw [orientC, orientC, hcd, sign_mul, sign_pos hpos, one_mul]

/-- **the normalization H₀ = 2n by a dilation: the chart perimeter of `δ_r S`** is that of `S` precomposed with `δ_r`. -/
theorem Pc_dilate (hr : r ≠ 0) (b : Module.Basis (Fin 𝔪) ℝ E) (Ψ : V × ℝ → V × ℝ) :
    (σ.dilate hr).Pc b Ψ = σ.Pc b (Ψ ∘ dilL r) := by
  simp only [Pc, dilate_χ]
  rfl

/-- **the normalization H₀ = 2n by a dilation: the chart volume of `δ_r S`** is that of `S` precomposed with `δ_r`. -/
theorem Vc_dilate {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (hr : 0 < r)
    (b : Module.Basis (Fin 𝔪) ℝ E) (Ψ : V × ℝ → V × ℝ) :
    (σ.dilate hr.ne').Vc b (dilN r N) Ψ = σ.Vc b N (Ψ ∘ dilL r) := by
  simp only [Vc, dilate_χ]
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  rw [orientC_dilate hN hr b hy]
  rfl

/-- Homogeneity: `P₀(δ_r Σ) = r^{2n+1} P₀(Σ)` (chart form, `r > 0`). -/
theorem Pc_dilate_id (hr : 0 < r) (b : Module.Basis (Fin 𝔪) ℝ E) :
    (σ.dilate hr.ne').Pc b id = r ^ (𝔪 + 1) * σ.Pc b id := by
  rw [Pc_dilate, Function.id_comp, ← Function.comp_id (dilL r : V × ℝ → V × ℝ),
    σ.Pc_dil b differentiable_id hr.le]

/-- Homogeneity: `|δ_r Ω| = r^{2n+2} |Ω|` (chart form, `r > 0`). -/
theorem Vc_dilate_id {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (hr : 0 < r)
    (b : Module.Basis (Fin 𝔪) ℝ E) :
    (σ.dilate hr.ne').Vc b (dilN r N) id = r ^ (𝔪 + 2) * σ.Vc b N id := by
  rw [Vc_dilate σ hN hr, Function.id_comp, ← Function.comp_id (dilL r : V × ℝ → V × ℝ),
    σ.Vc_dil b N differentiable_id]

/-- `(Id + sU') ∘ δ_r = δ_r ∘ (Id + sU)` for `U = δ_r⁻¹ ∘ U' ∘ δ_r`. -/
lemma affFam_dilL (hr : r ≠ 0) (U' : V × ℝ → V × ℝ) (s : ℝ) :
    affFam U' s ∘ dilL r = dilL r ∘ affFam (dilL r⁻¹ ∘ U' ∘ dilL r) s := by
  funext p
  simp only [affFam, Function.comp_apply, map_add, map_smul, dilL_dilL_inv hr]

/-- **the normalization H₀ = 2n by a dilation: "dilations preserve the volume constraint, so stability is unaffected"**:
`VPStable` passes from `S` to `δ_r S` (`r > 0`). A field `U'` on `δ_r S` corresponds to
`U = δ_r⁻¹ ∘ U' ∘ δ_r`; `δV'[U'] = r^{2n+2} δV[U]`, the volume corrections agree, and the perimeter
along the volume-preserving family of `δ_r S` is `r^{2n+1}` times that of `S`. -/
theorem VPStable.dilate {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (hr : 0 < r)
    {b : Module.Basis (Fin 𝔪) ℝ E} (hst : σ.VPStable b N) :
    (σ.dilate hr.ne').VPStable b (dilN r N) := by
  intro U' hU' hc hδ
  set σ' := σ.dilate hr.ne'
  set U := dilL r⁻¹ ∘ U' ∘ dilL r with hUdef
  have hUs : ContDiff ℝ ∞ U := (dilL r⁻¹).contDiff.comp (hU'.comp (dilL r).contDiff)
  have hUd : Differentiable ℝ U := hUs.differentiable (by simp)
  have hUc : HasCompactSupport U :=
    (hc.comp_homeomorph (dilE hr.ne').toHomeomorph).comp_left (map_zero (dilL r⁻¹))
  have hV : ∀ s, σ'.Vc b (dilN r N) (affFam U' s) = r ^ (𝔪 + 2) * σ.Vc b N (affFam U s) := by
    intro s
    rw [Vc_dilate σ hN hr, affFam_dilL hr.ne', σ.Vc_dil b N (differentiable_affFam hUd s)]
  have hV0 : σ'.Vc b (dilN r N) id = r ^ (𝔪 + 2) * σ.Vc b N id := Vc_dilate_id σ hN hr b
  have hδ0 : σ.deltaV b N U = 0 := by
    have h : σ'.deltaV b (dilN r N) U' = r ^ (𝔪 + 2) * σ.deltaV b N U := by
      simp only [deltaV, hV]
      rw [deriv_const_mul_field']
    rw [h] at hδ
    exact (mul_eq_zero.mp hδ).resolve_left (pow_ne_zero _ hr.ne')
  have hlam : ∀ s, σ'.volCorr b (dilN r N) U' s = σ.volCorr b N U s := by
    intro s
    simp only [volCorr, hV, hV0, mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')]
  have hP : (fun s => σ'.Pc b (σ'.vpFamily b (dilN r N) U' s)) =
      fun s => r ^ (𝔪 + 1) * σ.Pc b (σ.vpFamily b N U s) := by
    funext s
    rw [Pc_dilate, vpFamily, vpFamily, hlam, Function.comp_assoc, affFam_dilL hr.ne',
      ← Function.comp_assoc, dilL_comm, Function.comp_assoc,
      σ.Pc_dil b ((dilL _).differentiable.comp (differentiable_affFam hUd s)) hr.le]
  obtain ⟨h1, h2⟩ := hst U hUs hUc hδ0
  refine ⟨?_, ?_⟩
  · rw [hP, deriv_const_mul_field']
    simp only [h1, mul_zero]
  · rw [hP, deriv_const_mul_field', deriv_const_mul_field']
    exact mul_nonneg (pow_nonneg hr.le _) h2

end HPerimeterData

/-! ### Positive volume from `H₀ ≡ h > 0` (CKL-RIG Lemma 3.1) -/

namespace HPerimeterData

variable {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S} (σ : HPerimeterData S c)

/-- **CKL-RIG Lemma 3.1 from `H₀ ≡ h`**: if `H₀ ≡ h` on `Σ_reg` then `h (2n+2)|Ω| = (2n+1) P₀(Σ)` (chart form),
by CKL-JS Proposition 2.7 tested with `Dil` and the homogeneity `δP₀[Dil] = (2n+1)P₀`,
`δV[Dil] = (2n+2)|Ω|` (`n ≥ 2`). -/
theorem hStat_mul_Vc_of_HZeroEq (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) {hh : ℝ} (hH : HZeroEq c N hh) :
    hh * (((𝔪 : ℝ) + 2) * σ.Vc (σ.cbasis h) N id) = ((𝔪 : ℝ) + 1) * σ.Pc (σ.cbasis h) id := by
  have hFV := (σ.firstVariation hn h hN DilC contDiff_DilC hh).2
  have h0 : σ.integral N (fun i y => (H0C (c i) N y - hh) * speedC (c i) N DilC y) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [setIntegral_congr_fun (c i).isOpen.measurableSet (g := fun _ => (0 : ℝ)), integral_zero]
    intro y hy
    by_cases hreg : (N ((c i).φ y)).1 = 0
    · simp [weight_eq_zero hreg]
    · simp [hH i y hy hreg]
  rw [h0, σ.deltaP_DilC _ (by omega) hN, σ.deltaV_DilC _ hN] at hFV
  linarith

/-- **Positive volume from positive horizontal mean curvature**: `H₀ ≡ h > 0` on `Σ_reg` (and `Σ ≠ ∅`)
implies `V_c(Id) = |Ω| > 0` (`n ≥ 2`). -/
theorem Vc_pos_of_HZeroEq (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) {hh : ℝ} (hH : HZeroEq c N hh) (hh0 : 0 < hh)
    (hne : S.Nonempty) : 0 < σ.Vc (σ.cbasis h) N id := by
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := by rw [h, finrank_real_of_complex]
  have hP : 0 < σ.Pc (σ.cbasis h) id := by
    rw [σ.Pc_id _ hN]
    exact σ.P0_pos (by omega) hE hne hN (σ.integrable_one (by omega) h hN)
  have key := σ.hStat_mul_Vc_of_HZeroEq hn h hN hH
  have h1 : 0 < ((𝔪 : ℝ) + 1) * σ.Pc (σ.cbasis h) id := by positivity
  rw [← key] at h1
  have h2 : 0 < ((𝔪 : ℝ) + 2) * σ.Vc (σ.cbasis h) N id := pos_of_mul_pos_right h1 hh0.le
  exact pos_of_mul_pos_right h2 (by positivity)

end HPerimeterData

/-! ### Left translates of dilates of the unit Pansu surface -/

/-- `a · δ_r 𝒮`, the left translate by `a` of the dilate `δ_r 𝒮` of the unit Pansu surface. -/
def modelSetDil (a : Heis V) (r : ℝ) : Set (V × ℝ) := (fun q : Heis V => toProd (a * dil r q)) '' surf

/-- `M` is the outward unit normal of `a · δ_r 𝒮` at `p` (in frame coordinates): either
`p = a · δ_r ι(u,ζ)` and `M` is the image `dilNormal r (N_𝒮(u,ζ))` of the outward normal of `𝒮` at
`ι(u,ζ)`, or `p = a · δ_r(0, ±π/4)` is a pole and `M = ±T`. For `r = 1` this is
`IsOutwardNormalAt` (`isOutwardNormalDilAt_one`). -/
def IsOutwardNormalDilAt (a : Heis V) (r : ℝ) (p : V × ℝ) (M : V × ℝ) : Prop :=
  (∃ u ζ, |u| < Real.pi / 2 ∧ ‖ζ‖ = 1 ∧ Heis.ofProd p = a * dil r (ι u ζ) ∧
      M = dilNormal r (Nm u ζ)) ∨
  (Heis.ofProd p = a * dil r ⟨0, Real.pi / 4⟩ ∧ M = ((0 : V), (1 : ℝ))) ∨
  (Heis.ofProd p = a * dil r ⟨0, -(Real.pi / 4)⟩ ∧ M = ((0 : V), (-1 : ℝ)))

/-- Sanity: `a · δ_1 𝒮 = 𝒮_a`. -/
lemma modelSetDil_one (a : Heis V) : modelSetDil a 1 = modelSet a := by
  simp [modelSetDil, modelSet, dil_one]

lemma dilNormal_vert {r : ℝ} {s : ℝ} (hs : s ^ 2 = 1) :
    dilNormal r (((0 : V), s) : V × ℝ) = ((0 : V), s) := by
  have : dilQ r (((0 : V), s) : V × ℝ) = 1 := by simp [dilQ, hs]
  ext <;> simp [dilNormal, this]

/-- Sanity: for `r = 1`, `IsOutwardNormalDilAt` is `IsOutwardNormalAt`. -/
lemma isOutwardNormalDilAt_one (a : Heis V) (p M : V × ℝ) :
    IsOutwardNormalDilAt a 1 p M ↔ IsOutwardNormalAt a p M := by
  unfold IsOutwardNormalDilAt IsOutwardNormalAt
  simp only [dil_one]
  constructor
  · rintro (⟨u, ζ, hu, hζ, hp, hM⟩ | h | h)
    · exact Or.inl ⟨u, ζ, hu, hζ, hp, by rw [hM, dilNormal_one (Nm_unit hζ u)]⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨u, ζ, hu, hζ, hp, hM⟩ | h | h)
    · exact Or.inl ⟨u, ζ, hu, hζ, hp, by rw [hM, dilNormal_one (Nm_unit hζ u)]⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

lemma ofProd_dilL (r : ℝ) (p : V × ℝ) : Heis.ofProd (dilL r p) = dil r (Heis.ofProd p) := by
  rw [dilL_eq_dil, Heis.ofProd_toProd]

lemma dil_inv_dil {r : ℝ} (hr : r ≠ 0) (q : Heis V) : dil r⁻¹ (dil r q) = q := by
  rw [dil_dil, inv_mul_cancel₀ hr, dil_one]

/-- Undoing the dilation: if `δ_ρ S = 𝒮_{a'}` then `S = δ_ρ⁻¹ a' · δ_ρ⁻¹ 𝒮`. -/
lemma eq_modelSetDil_of_dilate {S : Set (V × ℝ)} {ρ : ℝ} (hρ : ρ ≠ 0) {a' : Heis V}
    (h : dilL ρ '' S = modelSet a') : S = modelSetDil (dil ρ⁻¹ a') ρ⁻¹ := by
  have hS : S = dilL ρ⁻¹ '' (dilL ρ '' S) := by
    rw [image_image]; simp only [dilL_inv_dilL hρ, image_id']
  rw [hS, h, modelSet, modelSetDil, image_image]
  refine image_congr fun q _ => ?_
  rw [dilL_eq_dil, Heis.ofProd_toProd, dil_mul]

/-- Undoing the dilation on the normal. -/
lemma isOutwardNormalDilAt_of_dilate {ρ : ℝ} (hρ : ρ ≠ 0) {a' : Heis V} {x M : V × ℝ}
    (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) (h : IsOutwardNormalAt a' (dilL ρ x) (dilNormal ρ M)) :
    IsOutwardNormalDilAt (dil ρ⁻¹ a') ρ⁻¹ x M := by
  have hx : ∀ w : Heis V, Heis.ofProd (dilL ρ x) = a' * w →
      Heis.ofProd x = dil ρ⁻¹ a' * dil ρ⁻¹ w := by
    intro w hw
    rw [← dil_mul, ← hw, ofProd_dilL, dil_inv_dil hρ]
  have hM' : M = dilNormal ρ⁻¹ (dilNormal ρ M) := (dilNormal_inv hρ hM).symm
  rcases h with ⟨u, ζ, hu, hζ, hp, hN⟩ | ⟨hp, hN⟩ | ⟨hp, hN⟩
  · exact Or.inl ⟨u, ζ, hu, hζ, hx _ hp, by rw [hM', hN]⟩
  · exact Or.inr (Or.inl ⟨hx _ hp, by rw [hM', hN, dilNormal_vert (by norm_num)]⟩)
  · exact Or.inr (Or.inr ⟨hx _ hp, by rw [hM', hN, dilNormal_vert (by norm_num)]⟩)

/-- **CKL-RIG Theorem 1.1** (unnormalized form, `C²` hypersurfaces). Let `n ≥ 2` and let `S = Σ` be a
compact atlas hypersurface (charts `C²`) with `C¹` unit normal `N`, bounding a domain of positive volume, volume-preserving stable for the chart functionals
(`VPStable`). Then `Σ` is a left translate of a dilate of the unit Pansu surface, `Σ = a · δ_r 𝒮` with
`r > 0`, `N` is its outward normal, and `H₀ ≡ 2n/r` on `Σ_reg`; the radius is `r = 2n/h` with
`h = (2n+1)P_c/((2n+2)V_c)` (`hStat`, CKL-RIG Lemma 3.1), and `P_c > 0`.

Proof as in the source: CKL-RIG Lemma 3.1 gives `H₀ ≡ h` with `h > 0` of CKL-RIG Lemma 3.1
(`VPStationary.hZeroEq`, `hStat_pos`); by the normalization H₀ = 2n by a dilation the dilate `δ_ρ Σ`, `ρ = h/(2n)`, satisfies
all hypotheses (`IsUnitNormal.dilate`, `HPerimeterData.dilate`, `VPStable.dilate`, `Vc_dilate_id`) with
`H₀ ≡ 2n` (`HZeroEq.dilate`); `C2_rigidity_final` gives `δ_ρ Σ = 𝒮_{a'}`, so
`Σ = δ_ρ⁻¹ a' · δ_ρ⁻¹ 𝒮`.

Deviations from the source (`Ω` bounded open with `C²` boundary `Σ`): `Σ` is given by an atlas of `C²`
charts with a partition of unity (`HPerimeterData`) and a `C¹` unit normal; "`Σ` bounds a domain" is replaced
by positivity of the enclosed chart volume `V_c(Id) > 0`; stability is stated for the chart functionals
(`VPStable`). -/
theorem C2_rigidity_general_radius (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) {S : Set (V × ℝ)} (hS : IsCompact S)
    {ι : Type*} (c : ι → C2Chart E S) {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N)
    (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq hE)) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq hE)) N id) :
    ∃ a : Heis V, ∃ r : ℝ, 0 < r ∧ S = modelSetDil a r ∧
      (∀ p ∈ S, IsOutwardNormalDilAt a r p (N p)) ∧
      HZeroEq c N (2 * (Module.finrank ℂ V : ℝ) / r) ∧
      0 < σ.Pc (σ.cbasis (finrank_E_eq hE)) id ∧
      r = 2 * (Module.finrank ℂ V : ℝ) / σ.hStat (σ.cbasis (finrank_E_eq hE)) N := by
  set b := σ.cbasis (finrank_E_eq hE)
  have hH : HZeroEq c N (σ.hStat b N) :=
    hst.vpStationary.hZeroEq hn (finrank_E_eq hE) hS hN h0
  have hP : 0 < σ.Pc b id := by
    rw [σ.Pc_id _ hN]
    exact σ.P0_pos (by omega) hE (σ.nonempty_of_Vc_pos h0) hN
      (σ.integrable_one (by omega) (finrank_E_eq hE) hN)
  have hh : 0 < σ.hStat b N := σ.hStat_pos hP h0
  set m : ℝ := 2 * (Module.finrank ℂ V : ℝ)
  have hm : 0 < m := by
    have : (2 : ℝ) ≤ Module.finrank ℂ V := by exact_mod_cast hn
    positivity
  set ρ := σ.hStat b N / m
  have hρ : 0 < ρ := div_pos hh hm
  have hH' : HZeroEq (dilAtlas hρ.ne' c) (dilN ρ N) m := by
    have := hH.dilate hE hN hρ
    rwa [show ρ⁻¹ * σ.hStat b N = m by simp only [ρ]; field_simp] at this
  obtain ⟨a', hS', hout⟩ := C2_rigidity_final hn hE (hS.image (dilL ρ).continuous)
    (dilAtlas hρ.ne' c) (hN.dilate hρ.ne') (σ.dilate hρ.ne')
    (HPerimeterData.VPStable.dilate σ hN hρ hst)
    (by rw [σ.Vc_dilate_id hN hρ]; exact mul_pos (pow_pos hρ _) h0) hH'
  refine ⟨dil ρ⁻¹ a', ρ⁻¹, inv_pos.mpr hρ, eq_modelSetDil_of_dilate hρ.ne' hS', fun x hx => ?_, ?_,
    hP, by simp only [ρ, inv_div]⟩
  · have := hout (dilL ρ x) ⟨x, hx, rfl⟩
    rw [dilN_dilL hρ.ne'] at this
    exact isOutwardNormalDilAt_of_dilate hρ.ne' (hN.unit x hx) this
  · rwa [show m / ρ⁻¹ = σ.hStat b N by simp only [ρ]; field_simp]

/-- `C2_rigidity_general_radius` without the radius formula. -/
theorem C2_rigidity_general (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) {S : Set (V × ℝ)} (hS : IsCompact S)
    {ι : Type*} (c : ι → C2Chart E S) {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N)
    (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq hE)) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq hE)) N id) :
    ∃ a : Heis V, ∃ r : ℝ, 0 < r ∧ S = modelSetDil a r ∧
      (∀ p ∈ S, IsOutwardNormalDilAt a r p (N p)) ∧
      HZeroEq c N (2 * (Module.finrank ℂ V : ℝ) / r) := by
  obtain ⟨a, r, hr, h1, h2, h3, -, -⟩ := C2_rigidity_general_radius hn hE hS c hN σ hst h0
  exact ⟨a, r, hr, h1, h2, h3⟩

/-- The `C³`-route form of `C2_rigidity_general` (historical statement, kept for reference): the extra
hypothesis `IsC3Reg` is not needed. -/
theorem C2_rigidity_C3_general (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) {S : Set (V × ℝ)} (hS : IsCompact S)
    {ι : Type*} (c : ι → C2Chart E S) {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N)
    (_h3 : IsC3Reg c N) (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq hE)) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq hE)) N id) :
    ∃ a : Heis V, ∃ r : ℝ, 0 < r ∧ S = modelSetDil a r ∧
      (∀ p ∈ S, IsOutwardNormalDilAt a r p (N p)) ∧
      HZeroEq c N (2 * (Module.finrank ℂ V : ℝ) / r) :=
  C2_rigidity_general hn hE hS c hN σ hst h0

/-! ### Non-vacuity on the model -/

section Model

variable [MeasurableSpace V] [BorelSpace V]

/-- **`0 < V_c` on `𝒮_a`** (`n ≥ 2`): for every partition of unity on the model atlas of `𝒮_a`, with the
outward normal, the enclosed chart volume is positive (`H₀ ≡ 2n > 0` on `𝒮_a`, `Vc_pos_of_HZeroEq`). -/
theorem model_Vc_pos (hn : 2 ≤ Module.finrank ℂ V) (a : Heis V)
    (σ : HPerimeterData (modelSet a) (modelAtlas a)) (h : Module.finrank ℝ V = 𝔪) :
    0 < σ.Vc (σ.cbasis h) (modelNormal a) id := by
  have hm : (0 : ℝ) < 2 * (Module.finrank ℂ V : ℝ) := by
    have : (2 : ℝ) ≤ Module.finrank ℂ V := by exact_mod_cast hn
    positivity
  exact σ.Vc_pos_of_HZeroEq hn h (modelAtlas_isUnitNormal a) (model_HZeroEq a) hm
    (isConnected_modelSet (by omega) a).nonempty

/-- Non-vacuity of `C2_rigidity_final` / `C2_rigidity_general` (and of their `C³` forms): on `𝒮_a ⊂ ℍ²`
every hypothesis except `VPStable` holds (`VPStable` for Pansu bubbles is not claimed by the source; it follows from
the sharp isoperimetric inequality). -/
example (a : Heis (EuclideanSpace ℂ (Fin 2))) :
    ∃ σ : HPerimeterData (modelSet a) (modelAtlas a),
      IsCompact (modelSet a) ∧ IsUnitNormal (modelSet a) (modelAtlas a) (modelNormal a) ∧
      IsC3Reg (modelAtlas a) (modelNormal a) ∧
      0 < σ.Vc (σ.cbasis (finrank_E_eq (by simp [finrank_real_of_complex]))) (modelNormal a) id ∧
      HZeroEq (modelAtlas a) (modelNormal a)
        (2 * (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℝ)) := by
  obtain ⟨σ⟩ := modelAtlas_hPerimeterData a
  exact ⟨σ, isCompact_modelSet a, modelAtlas_isUnitNormal a, modelAtlas_isC3Reg a,
    model_Vc_pos (by simp) a σ _, model_HZeroEq a⟩

/-- Sanity check of the scaling law `H0C_dilate`: the dilate `δ_r 𝒮_a` has `H₀ ≡ 2n/r`, and it satisfies
the hypotheses of `C2_rigidity_general` (and `IsC3Reg`) except `VPStable` (unit normal, compact,
positive volume); `IsC3Reg` is also shown, though no longer needed. -/
example (a : Heis (EuclideanSpace ℂ (Fin 2))) {r : ℝ} (hr : 0 < r) :
    HZeroEq (dilAtlas hr.ne' (modelAtlas a)) (dilN r (modelNormal a))
        (2 * (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℝ) / r) ∧
      IsUnitNormal (dilL r '' modelSet a) (dilAtlas hr.ne' (modelAtlas a)) (dilN r (modelNormal a)) ∧
      IsC3Reg (dilAtlas hr.ne' (modelAtlas a)) (dilN r (modelNormal a)) ∧
      IsCompact (dilL r '' modelSet a) ∧
      ∃ σ : HPerimeterData (dilL r '' modelSet a) (dilAtlas hr.ne' (modelAtlas a)),
        0 < σ.Vc (σ.cbasis (finrank_E_eq (by simp [finrank_real_of_complex])))
          (dilN r (modelNormal a)) id := by
  obtain ⟨σ⟩ := modelAtlas_hPerimeterData a
  refine ⟨?_, (modelAtlas_isUnitNormal a).dilate hr.ne',
    (modelAtlas_isC3Reg a).dilate (modelAtlas_isUnitNormal a) hr,
    (isCompact_modelSet a).image (dilL r).continuous, σ.dilate hr.ne', ?_⟩
  · have := (model_HZeroEq a).dilate (by simp [finrank_real_of_complex])
      (modelAtlas_isUnitNormal a) hr
    rwa [inv_mul_eq_div] at this
  · rw [σ.Vc_dilate_id (modelAtlas_isUnitNormal a) hr]
    exact mul_pos (pow_pos hr _) (model_Vc_pos (by simp) a σ _)

end Model

end PansuC2
