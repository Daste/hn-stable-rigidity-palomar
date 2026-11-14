/-
T2, step R4b (pointwise part): **the `σ_H` density of the meridian chart.**

For the meridian chart `w ↦ ι(|w| − π/2, w/|w|)` of the unit Pansu sphere and an orthonormal basis
of `V` (so that the chart measure is Lebesgue measure), the density of `σ_H` is
`cos^{2n}u / r^{2n−1}`, `r = |w|`, `u = r − π/2` (`sigmaH_merid`). Combined with polar coordinates
`dw = r^{2n−1} dr dω` this is CKL-JS Corollary 3.2, `ι^*σ_H = cos^{2n}u du dω`.

Proof: the Gram determinant of an orthonormal basis does not depend on the basis
(`det_gram_onb`: it is `det(L*L)`); in the adapted orthonormal basis `ζ, iζ, w_k` of `V`
(`w_k` an orthonormal basis of `ζ^{⊥_ℂ}`), `d polarB` maps the basis vectors to `(1, 0)`,
`(0, iζ/r)`, `(0, w_k/r)`, so the Gram matrix is `D G D` with `G` the matrix of `ModelArea.lean`
(`det G = cos^{2(2n−1)}u`) and `D = diag(1, 1/r, …, 1/r)`.
-/
module

public import PansuC2.ModelArea
public import PansuC2.T2.ModelBall

@[expose] public section

open Complex Filter Topology Set Function Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

namespace MB

/-! ### Gram determinants in orthonormal bases -/

section Gram

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma gram_onb_eq_toMatrix (L : E →ₗ[ℝ] F) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E) :
    Matrix.gram ℝ (fun k => L (e k)) =
      LinearMap.toMatrix e.toBasis e.toBasis (LinearMap.adjoint L ∘ₗ L) := by
  ext k l
  rw [Matrix.gram_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right]

/-- The Gram determinant of the image of an orthonormal basis does not depend on the basis. -/
lemma det_gram_onb (L : E →ₗ[ℝ] F) {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (e : OrthonormalBasis ι ℝ E) (e' : OrthonormalBasis ι' ℝ E) :
    (Matrix.gram ℝ (fun k => L (e k))).det = (Matrix.gram ℝ (fun k => L (e' k))).det := by
  rw [gram_onb_eq_toMatrix, gram_onb_eq_toMatrix, LinearMap.det_toMatrix, LinearMap.det_toMatrix]

end Gram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

/-! ### The derivative of `polarB` -/

lemma fderiv_polarB_apply {w : V} (hw : w ≠ 0) (v : V) :
    fderiv ℝ polarB w v = (‖w‖⁻¹ * inner ℝ w v,
      ‖w‖⁻¹ • v + (-(‖w‖ ^ 2)⁻¹ * (‖w‖⁻¹ * inner ℝ w v)) • w) := by
  have h1 := hasFDerivAt_norm_of_ne hw
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hf : HasFDerivAt (fun x : V => ‖x‖ - Real.pi / 2) (‖w‖⁻¹ • innerSL ℝ w) w :=
    h1.sub_const _
  have hinv := (hasFDerivAt_inv hn).comp w h1
  have hs := HasFDerivAt.smul hinv (hasFDerivAt_id w)
  have h := HasFDerivAt.prodMk hf hs
  have e : polarB (V := V) = fun x : V => (‖x‖ - Real.pi / 2,
      (((fun x : ℝ => x⁻¹) ∘ (norm : V → ℝ)) • (id : V → V)) x) := by
    funext x; simp [polarB]
  rw [e, h.fderiv]
  ext <;> simp [ContinuousLinearMap.toSpanSingleton_apply] <;> ring

lemma fderiv_polarB_radial {r : ℝ} (hr : 0 < r) {ζ : V} (hζ : ‖ζ‖ = 1) :
    fderiv ℝ polarB (r • ζ) ζ = (1, 0) := by
  have hw : r • ζ ≠ 0 := smul_ne_zero hr.ne' (by intro h; rw [h, norm_zero] at hζ; norm_num at hζ)
  have hn : ‖r • ζ‖ = r := by rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg hr.le]
  have hi : inner ℝ (r • ζ) ζ = r := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hζ]; ring
  rw [fderiv_polarB_apply hw, hn, hi]
  ext
  · simp [hr.ne']
  · simp only [smul_smul]
    rw [← add_smul]
    simp only [smul_eq_zero]
    left; field_simp; ring

lemma fderiv_polarB_tangent {r : ℝ} (hr : 0 < r) {ζ v : V} (hζ : ‖ζ‖ = 1)
    (hv : inner ℝ ζ v = 0) : fderiv ℝ polarB (r • ζ) v = (0, r⁻¹ • v) := by
  have hw : r • ζ ≠ 0 := smul_ne_zero hr.ne' (by intro h; rw [h, norm_zero] at hζ; norm_num at hζ)
  have hn : ‖r • ζ‖ = r := by rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg hr.le]
  have hi : inner ℝ (r • ζ) v = 0 := by rw [real_inner_smul_left, hv, mul_zero]
  rw [fderiv_polarB_apply hw, hn, hi]
  ext <;> simp

/-! ### The adapted orthonormal basis `ζ, iζ, w_k` -/

/-- The complex-orthogonal complement `ζ^{⊥_ℂ}` as a real subspace. -/
def xiSub (ζ : V) : Submodule ℝ V := ((ℂ ∙ ζ)ᗮ).restrictScalars ℝ

lemma mem_xiSub {ζ v : V} : v ∈ xiSub ζ ↔ inner ℂ ζ v = 0 := by
  rw [xiSub, Submodule.restrictScalars_mem, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- An orthonormal basis of `ζ^{⊥_ℂ}`. -/
def wkB (ζ : V) : OrthonormalBasis (Fin (Module.finrank ℝ (xiSub ζ))) ℝ (xiSub ζ) :=
  stdOrthonormalBasis ℝ (xiSub ζ)

/-- The vectors `w_k` in `V`. -/
def wk (ζ : V) (k : Fin (Module.finrank ℝ (xiSub ζ))) : V := (wkB ζ k : V)

lemma wk_orth (ζ : V) (k l : Fin (Module.finrank ℝ (xiSub ζ))) :
    rip (wk ζ k) (wk ζ l) = if k = l then 1 else 0 := by
  rw [rip_eq_real_inner]
  exact (orthonormal_iff_ite.mp ((wkB ζ).orthonormal.comp_linearIsometry
    (Submodule.subtypeₗᵢ _))) k l

lemma wk_perp (ζ : V) (k : Fin (Module.finrank ℝ (xiSub ζ))) : inner ℂ ζ (wk ζ k) = 0 :=
  mem_xiSub.mp (wkB ζ k).2

lemma wk_span (ζ : V) (v : V) (hv : inner ℂ ζ v = 0) : v = ∑ k, rip v (wk ζ k) • wk ζ k := by
  have hv' : v ∈ xiSub ζ := mem_xiSub.mpr hv
  have h := (wkB ζ).sum_repr' ⟨v, hv'⟩
  have h2 := congrArg (Subtype.val) h
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  conv_lhs => rw [← h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [rip_eq_real_inner, real_inner_comm]
  rfl

lemma card_wk {ζ : V} (hζ : ‖ζ‖ = 1) :
    Module.finrank ℝ (xiSub ζ) + 2 = 2 * Module.finrank ℂ V :=
  (sphereFrame hζ (wk ζ) (wk_orth ζ) (wk_perp ζ) (wk_span ζ)).card_eq hζ

/-- The adapted family `ζ, iζ, w_1, …, w_m`. -/
def adFam (ζ : V) : Fin 2 ⊕ Fin (Module.finrank ℝ (xiSub ζ)) → V
  | Sum.inl 0 => ζ
  | Sum.inl 1 => I • ζ
  | Sum.inr k => wk ζ k

lemma adFam_orthonormal {ζ : V} (hζ : ‖ζ‖ = 1) : Orthonormal ℝ (adFam ζ) := by
  rw [orthonormal_iff_ite]
  have hζζ : rip ζ ζ = 1 := by rw [rip_self, hζ]; norm_num
  have hIζ : rip (I • ζ) (I • ζ) = 1 := by rw [rip_I_I, hζζ]
  have hζI : rip ζ (I • ζ) = 0 := by rw [rip_comm, rip_I_self]
  have hIζ' : rip (I • ζ) ζ = 0 := rip_I_self ζ
  have hζw : ∀ k, rip ζ (wk ζ k) = 0 := fun k => by simp [rip, wk_perp]
  have hwζ : ∀ k, rip (wk ζ k) ζ = 0 := fun k => by rw [rip_comm]; exact hζw k
  have hIw : ∀ k, rip (I • ζ) (wk ζ k) = 0 := fun k => by simp [rip, inner_smul_left, wk_perp]
  have hwI : ∀ k, rip (wk ζ k) (I • ζ) = 0 := fun k => by rw [rip_comm]; exact hIw k
  intro i j
  rw [← rip_eq_real_inner]
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [adFam, hζζ, hIζ, hζI, hIζ']
  · fin_cases i <;> simp [adFam, hζw, hIw]
  · fin_cases j <;> simp [adFam, hwζ, hwI]
  · simp only [adFam, wk_orth, Sum.inr.injEq]

/-- The adapted orthonormal basis of `V`. -/
def adBasis {ζ : V} (hζ : ‖ζ‖ = 1) :
    OrthonormalBasis (Fin 2 ⊕ Fin (Module.finrank ℝ (xiSub ζ))) ℝ V :=
  (basisOfOrthonormalOfCardEqFinrank (adFam_orthonormal hζ) (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_real_of_complex,
      ← card_wk hζ]; ring)).toOrthonormalBasis (by
    rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact adFam_orthonormal hζ)

lemma adBasis_apply {ζ : V} (hζ : ‖ζ‖ = 1) (i) : adBasis hζ i = adFam ζ i := by
  rw [adBasis, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-! ### The Gram determinant of the meridian chart -/

lemma Xc_zero_smul (u s : ℝ) (ζ v : V) : Xc u 0 ζ (s • v) = s • Xc u 0 ζ v := by
  simp only [Xc, dιw, zero_smul, zero_add, Prod.smul_mk, smul_zero]
  rw [smul_comm]

lemma g1_smul_smul (p : Heis V) (s t : ℝ) (X Y : V × ℝ) :
    g1 p (s • X) (t • Y) = s * t * g1 p X Y := by
  simp only [g1, Θ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, rip_rsmul_left, rip_rsmul_right]
  ring

/-- The scale factors `1, 1/r, …, 1/r`. -/
def scl (r : ℝ) (ζ : V) : Fin 2 ⊕ Fin (Module.finrank ℝ (xiSub ζ)) → ℝ
  | Sum.inl 0 => 1
  | Sum.inl 1 => r⁻¹
  | Sum.inr _ => r⁻¹

lemma w_eq_smul_polarB {w : V} (hw : w ∈ bigDom) : w = ‖w‖ • (polarB w).2 := by
  show w = ‖w‖ • (‖w‖⁻¹ • w)
  rw [smul_smul, mul_inv_cancel₀ hw.1.ne', one_smul]

lemma fderiv_meridB_radial {w : V} (hw : w ∈ bigDom) :
    fderiv ℝ meridB w (polarB w).2 = Xc (polarB w).1 1 (polarB w).2 0 := by
  have hζ : ‖(polarB w).2‖ = 1 := norm_polarB_snd (ne_zero_of_mem_bigDom hw)
  rw [fderiv_meridB hw, ContinuousLinearMap.comp_apply]
  have h := fderiv_polarB_radial hw.1 hζ
  rw [← w_eq_smul_polarB hw] at h
  rw [h, fderiv_merid_apply]

lemma fderiv_meridB_tangent {w : V} (hw : w ∈ bigDom) {v : V}
    (hv : inner ℝ (polarB w).2 v = 0) :
    fderiv ℝ meridB w v = ‖w‖⁻¹ • Xc (polarB w).1 0 (polarB w).2 v := by
  have hζ : ‖(polarB w).2‖ = 1 := norm_polarB_snd (ne_zero_of_mem_bigDom hw)
  rw [fderiv_meridB hw, ContinuousLinearMap.comp_apply]
  have h := fderiv_polarB_tangent hw.1 hζ hv
  rw [← w_eq_smul_polarB hw] at h
  rw [h, fderiv_merid_apply, Xc_zero_smul]

lemma fderiv_meridB_adFam {w : V} (hw : w ∈ bigDom) :
    ∀ i, fderiv ℝ meridB w (adFam (polarB w).2 i) =
      scl ‖w‖ (polarB w).2 i • Xc (polarB w).1 (chartDir (polarB w).2 (wk (polarB w).2) i).1
        (polarB w).2 (chartDir (polarB w).2 (wk (polarB w).2) i).2
  | Sum.inl 0 => by
      simp only [adFam, scl, chartDir, one_smul]; exact fderiv_meridB_radial hw
  | Sum.inl 1 => by
      simp only [adFam, scl, chartDir]
      exact fderiv_meridB_tangent hw (by rw [← rip_eq_real_inner, rip_comm, rip_I_self])
  | Sum.inr k => by
      simp only [adFam, scl, chartDir]
      refine fderiv_meridB_tangent hw ?_
      rw [← rip_eq_real_inner]; simp [rip, wk_perp]

lemma meridChartP_φ_eq : (meridChartP (V := V)).φ = meridB := funext meridChartP_φ

/-- The Gram matrix of the meridian chart in the adapted basis: `D G D`. -/
lemma gramC_merid_adBasis {w : V} (hw : w ∈ bigDom) :
    gramC meridChartP (adBasis (norm_polarB_snd (ne_zero_of_mem_bigDom hw))).toBasis w =
      Matrix.diagonal (scl ‖w‖ (polarB w).2) *
        gramChart (polarB w).1 (polarB w).2 (wk (polarB w).2) *
        Matrix.diagonal (scl ‖w‖ (polarB w).2) := by
  ext i j
  rw [gramC_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [OrthonormalBasis.coe_toBasis, adBasis_apply, meridChartP_φ_eq,
    fderiv_meridB_adFam hw, g1_smul_smul]
  have e : Heis.ofProd (meridB w) = ι (polarB w).1 (polarB w).2 := rfl
  rw [e]
  simp only [gramChart]
  ring

lemma prod_scl (r : ℝ) (ζ : V) :
    ∏ i, scl r ζ i = r⁻¹ ^ (Module.finrank ℝ (xiSub ζ) + 1) := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_two]
  simp only [scl, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- `√det G = (cos u / r)^{2n−1}` for the meridian chart and the adapted basis. -/
lemma det_gramC_merid_adBasis {w : V} (hw : w ∈ bigDom) :
    (gramC meridChartP (adBasis (norm_polarB_snd (ne_zero_of_mem_bigDom hw))).toBasis w).det =
      (Real.cos (polarB w).1 / ‖w‖) ^ (2 * (Module.finrank ℝ (xiSub (polarB w).2) + 1)) := by
  have hζ := norm_polarB_snd (ne_zero_of_mem_bigDom hw)
  rw [gramC_merid_adBasis hw, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, prod_scl,
    (area_density_model (abs_polarB_fst_lt hw) hζ (wk_orth _) (wk_perp _)).1]
  rw [div_pow, div_eq_mul_inv, ← inv_pow]
  ring

/-- **The `σ_H` density of the meridian chart** (orthonormal basis of `V`):
`|N_H| √det g₁(dφ e_k, dφ e_l) = cos^{2n}u / r^{2n−1}`. -/
theorem sigmaH_merid {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ V)
    {w : V} (hw : w ∈ bigDom) :
    sigmaHDensity meridChartP Nmod e.toBasis w =
      Real.cos (polarB w).1 ^ (2 * Module.finrank ℂ V) / ‖w‖ ^ (2 * Module.finrank ℂ V - 1) := by
  have h0 := ne_zero_of_mem_bigDom hw
  have hζ := norm_polarB_snd h0
  have hu := abs_polarB_fst_lt hw
  have hc := cos_pos_of_abs_lt hu
  have hr : 0 < ‖w‖ := hw.1
  set L : V →ₗ[ℝ] WithLp 2 (V × ℝ) := (WithLp.linearEquiv 2 ℝ (V × ℝ)).symm.toLinearMap ∘ₗ
    frameLin (meridChartP.φ w) ∘ₗ (fderiv ℝ meridChartP.φ w : V →ₗ[ℝ] V × ℝ)
  have hg1 : gramC meridChartP e.toBasis w = Matrix.gram ℝ (fun k => L (e k)) := by
    simp [gramC, L]
  have hg2 : gramC meridChartP (adBasis hζ).toBasis w =
      Matrix.gram ℝ (fun k => L (adBasis hζ k)) := by
    simp [gramC, L]
  have hdet : (gramC meridChartP e.toBasis w).det =
      (gramC meridChartP (adBasis hζ).toBasis w).det := by
    rw [hg1, hg2]; exact det_gram_onb L e (adBasis hζ)
  have hm := card_wk hζ
  rw [sigmaHDensity, hdet, det_gramC_merid_adBasis hw, meridChartP_φ_eq, Nmod_meridB hw,
    norm_Nm_H hu hζ, pow_mul', Real.sqrt_sq (by positivity)]
  have e2 : 2 * Module.finrank ℂ V - 1 = Module.finrank ℝ (xiSub (polarB w).2) + 1 := by omega
  have e3 : 2 * Module.finrank ℂ V = Module.finrank ℝ (xiSub (polarB w).2) + 1 + 1 := by omega
  rw [e2, e3, div_pow, pow_succ _ (Module.finrank ℝ (xiSub (polarB w).2) + 1)]
  field_simp

end MB

end PansuC2
