/-
Chart functionals for horizontal perimeter and volume (CKL-JS §2, "Cofactor densities",
the chart densities of perimeter and volume), without Hausdorff measure.

For a `C¹` map `f : E → V × ℝ` (a chart of a hypersurface, possibly composed with a deformation `Ψ`) and
a basis `b_1, …, b_{2n}` of the chart space `E`:
* `cofG b f x ∈ V` is the cofactor vector `G_f = (G_{f,a})_a`,
  `G_{f,a} = −det[D_a(f), ∂_1 f, …, ∂_{2n} f]`, read in the orthonormal frame `e_a` of `𝒟 ≅ V`
  (`D_a(f) = hor (f x) e_a` is the coordinate vector of the left-invariant horizontal field with
  horizontal part `e_a` at `f(x)`);
* `cofV b f x = t(f x) · det D(z ∘ f)` is the volume cofactor density.
Determinants are taken in the Euclidean coordinates `(t, ⟨e_1, z⟩, …, ⟨e_{2n}, z⟩)` of `V × ℝ`
(`coordMat`), `e = eV` a fixed real orthonormal basis of `V`. Both are polynomials in `(f, Df)`.

With a partition of unity on `S` (`HPerimeterData`), the chart functionals are
`P_c(Ψ) = Σ_ℓ ∫_{U_ℓ} χ_ℓ(φ_ℓ y) |G_{Ψ∘φ_ℓ}(y)| dy` and
`V_c(Ψ) = Σ_ℓ ∫_{U_ℓ} χ_ℓ(φ_ℓ y) ε_ℓ(y) v_{Ψ∘φ_ℓ}(y) dy`, `ε_ℓ = ±1` the orientation of the chart
relative to `N`. `Pc_id`: `P_c(Id) = P₀(Σ)` as already defined with the `σ_H` chart density
(coherence). The identification of `P_c(Ψ)`, `V_c(Ψ)` with `P₀(Ψ Ω)` and `|Ψ Ω|` (FSSC area formula,
Stokes) is classical and not needed for the formal statements (README).
-/
module

public import PansuC2.Rigidity

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

/-- The fixed real orthonormal basis `e_1, …, e_{2n}` of `V ≅ 𝒟` (Euclidean coordinates of `ℂⁿ`). -/
def eV : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V

local notation "𝔪" => Module.finrank ℝ V

/-- The coordinate matrix of a family `u_0, …, u_{2n}` of coordinate vectors of `V × ℝ`:
row `0` is the `t`-coordinate, row `k+1` the coordinate `⟨e_k, z⟩`. -/
def coordMat (u : Fin (𝔪 + 1) → V × ℝ) : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) ℝ :=
  Matrix.of fun r c => Fin.cases (motive := fun _ => ℝ) (u c).2 (fun k => rip (eV k) (u c).1) r

@[simp] lemma coordMat_zero (u : Fin (𝔪 + 1) → V × ℝ) (c : Fin (𝔪 + 1)) :
    coordMat u 0 c = (u c).2 := rfl

@[simp] lemma coordMat_succ (u : Fin (𝔪 + 1) → V × ℝ) (k : Fin 𝔪) (c : Fin (𝔪 + 1)) :
    coordMat u k.succ c = rip (eV k) (u c).1 := rfl

/-- The cofactor vector `G_f(x) = Σ_a G_{f,a} e_a`, `G_{f,a} = −det[D_a(f), ∂_1 f, …, ∂_{2n} f]`
(CKL-JS §2, "Cofactor densities"). -/
def cofG (b : Module.Basis (Fin 𝔪) ℝ E) (f : E → V × ℝ) (x : E) : V :=
  ∑ a, (-(coordMat (vecCons (hor (f x) (eV a)) fun j => fderiv ℝ f x (b j))).det) • eV a

/-- The volume cofactor density `v_f(x) = t(f x) · det D(z ∘ f)(x)` (CKL-JS §2), the determinant
in the bases `b` of `E` and `e` of `V`. -/
def cofV (b : Module.Basis (Fin 𝔪) ℝ E) (f : E → V × ℝ) (x : E) : ℝ :=
  (f x).2 * (Matrix.of fun k j => rip (eV k) (fderiv ℝ f x (b j)).1).det

/-! ### Linear algebra of `coordMat` -/

/-- `coordMat uᵀ coordMat u` is the Euclidean Gram matrix of the coordinate vectors. -/
lemma coordMat_transpose_mul (u : Fin (𝔪 + 1) → V × ℝ) :
    (coordMat u)ᵀ * coordMat u =
      Matrix.of fun i j => rip (u i).1 (u j).1 + (u i).2 * (u j).2 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, coordMat_zero,
    coordMat_succ, Matrix.of_apply]
  have h := (eV (V := V)).sum_inner_mul_inner (u i).1 (u j).1
  simp only [← rip_eq_real_inner] at h
  rw [rip_comm (u i).1 (u j).1] at h ⊢
  have : ∑ k : Fin 𝔪, rip (eV k) (u i).1 * rip (eV k) (u j).1 = rip (u j).1 (u i).1 := by
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [rip_comm (u i).1, mul_comm]
  rw [this]; ring

/-- `det(coordMat u)² = det` of the Euclidean Gram matrix. -/
lemma det_coordMat_sq (u : Fin (𝔪 + 1) → V × ℝ) :
    (coordMat u).det ^ 2 =
      (Matrix.of fun i j => rip (u i).1 (u j).1 + (u i).2 * (u j).2).det := by
  rw [← coordMat_transpose_mul, Matrix.det_mul, Matrix.det_transpose, sq]

lemma coordMat_vecCons_apply (a : V × ℝ) (w : Fin 𝔪 → V × ℝ) (r : Fin (𝔪 + 1)) :
    coordMat (vecCons a w) r 0 =
      Fin.cases (motive := fun _ => ℝ) a.2 (fun k => rip (eV k) a.1) r := by
  simp [coordMat]

lemma coordMat_vecCons_submatrix (a a' : V × ℝ) (w : Fin 𝔪 → V × ℝ) (f : Fin 𝔪 → Fin (𝔪 + 1)) :
    (coordMat (vecCons a w)).submatrix f Fin.succ = (coordMat (vecCons a' w)).submatrix f Fin.succ := by
  ext i j; simp [coordMat]

/-- The determinant `det[a, w_1, …, w_{2n}]` as a linear function of the first column. -/
def detCol (w : Fin 𝔪 → V × ℝ) : (V × ℝ) →ₗ[ℝ] ℝ where
  toFun a := (coordMat (vecCons a w)).det
  map_add' a a' := by
    rw [Matrix.det_succ_column_zero, Matrix.det_succ_column_zero (coordMat (vecCons a w)),
      Matrix.det_succ_column_zero (coordMat (vecCons a' w)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordMat_vecCons_submatrix (a + a') a w, coordMat_vecCons_submatrix a' a w]
    simp only [coordMat_vecCons_apply]
    cases i using Fin.cases <;> simp [rip_add_right] <;> ring
  map_smul' t a := by
    rw [Matrix.det_succ_column_zero, Matrix.det_succ_column_zero (coordMat (vecCons a w)),
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordMat_vecCons_submatrix (t • a) a w]
    simp only [coordMat_vecCons_apply]
    cases i using Fin.cases <;> simp [rip_rsmul_right] <;> ring

lemma detCol_apply (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) :
    detCol w a = (coordMat (vecCons a w)).det := rfl

lemma detCol_self (w : Fin 𝔪 → V × ℝ) (j : Fin 𝔪) : detCol w (w j) = 0 := by
  rw [detCol_apply]
  refine Matrix.det_zero_of_column_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm ?_
  intro r; simp [coordMat]

lemma sum_rip_eV (x y : V) : ∑ k, rip x (eV k) * rip (eV k) y = rip x y := by
  simp only [rip_eq_real_inner]; exact (eV (V := V)).sum_inner_mul_inner x y

/-- Passing to frame coordinates (`frameLin p`, a shear) does not change the determinant. -/
lemma det_coordMat_frameLin (p : V × ℝ) (u : Fin (𝔪 + 1) → V × ℝ) :
    (coordMat fun c => frameLin p (u c)).det = (coordMat u).det := by
  classical
  set A : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) ℝ := Matrix.of fun r c =>
    if r = c then 1 else if r = 0 then
      Fin.cases (motive := fun _ => ℝ) 0 (fun k => rip (I • p.1) (eV k)) c else 0 with hA
  have hAM : coordMat (fun c => frameLin p (u c)) = A * coordMat u := by
    ext r c
    simp only [Matrix.mul_apply, hA, Matrix.of_apply, Fin.sum_univ_succ]
    cases r using Fin.cases with
    | zero =>
      simp only [coordMat_zero, coordMat_succ, ite_true, one_mul, Fin.cases_zero, Fin.cases_succ,
        (Fin.succ_ne_zero _).symm, ite_false]
      simp only [frameLin, LinearMap.coe_mk, AddHom.coe_mk, Θc]
      rw [sum_rip_eV]
    | succ k =>
      simp only [coordMat_succ, Fin.succ_ne_zero, ite_false, mul_zero, zero_add, Fin.succ_inj]
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp [frameLin]
  have hdet : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hA]
    · intro i j hij
      have hi : i ≠ 0 := fun h => by subst h; exact (Fin.not_lt_zero j) hij
      have hne : i ≠ j := (ne_of_lt (show j < i from hij)).symm
      simp [hA, hi, hne]
  rw [hAM, Matrix.det_mul, hdet, one_mul]

/-! ### The cofactor vector of a chart is `−c N_H`, `|c| = √det(g₁-Gram)` -/

section Chart

variable {S : Set (V × ℝ)} {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- The coordinate vector whose frame coordinates are `N` at `p`. -/
def ofFrameC (p N : V × ℝ) : V × ℝ := (N.1, N.2 - rip (I • p.1) N.1)

omit [FiniteDimensional ℂ V] in
lemma frameLin_ofFrameC (p N : V × ℝ) : frameLin p (ofFrameC p N) = N := by
  ext <;> simp [frameLin, ofFrameC, Θc]

omit [FiniteDimensional ℂ V] in
lemma finrank_E_of_basis (b : Module.Basis (Fin 𝔪) ℝ E) :
    Module.finrank ℝ E = 2 * Module.finrank ℂ V := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, finrank_real_of_complex]

/-- The chart determinant `c(y) = det[n₀, ∂_1 φ, …, ∂_{2n} φ]`, `n₀` the coordinate vector of `N`. -/
def chartDet (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (b : Module.Basis (Fin 𝔪) ℝ E) (y : E) : ℝ :=
  detCol (fun j => fderiv ℝ ch.φ y (b j)) (ofFrameC (ch.φ y) (N (ch.φ y)))

variable [FiniteDimensional ℝ E]

/-- In a chart, `det[a, ∂φ] = g₁(N, a) · det[n₀, ∂φ]` for every coordinate vector `a`. -/
lemma detCol_chart (hN : ChartNormal ch N) (b : Module.Basis (Fin 𝔪) ℝ E) {y : E} (hy : y ∈ ch.U)
    (a : V × ℝ) :
    detCol (fun j => fderiv ℝ ch.φ y (b j)) a =
      g1Lin (ch.φ y) (N (ch.φ y)) a * chartDet ch N b y := by
  set w : Fin 𝔪 → V × ℝ := fun j => fderiv ℝ ch.φ y (b j)
  set L := g1Lin (ch.φ y) (N (ch.φ y))
  set n0 := ofFrameC (ch.φ y) (N (ch.φ y))
  have hE := finrank_E_of_basis (V := V) b
  have hker : ∀ v ∈ LinearMap.ker L, detCol w v = 0 := by
    intro v hv
    rw [← range_fderiv_eq_ker hE hN hy] at hv
    obtain ⟨e, rfl⟩ := hv
    have he : (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ) e = ∑ j, b.repr e j • w j := by
      have := congrArg (fderiv ℝ ch.φ y) (b.sum_repr e)
      rw [map_sum] at this
      simp only [map_smul] at this
      exact this.symm
    rw [he, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, detCol_self, smul_zero]
  have hn0 : L n0 = 1 := by
    have hM := hN.unit _ (ch.mapsTo hy)
    rw [g1Lin_apply, g1pair_eq]
    simp only [Θc, n0, ofFrameC, sub_add_cancel, rip_self]
    rw [← hM]; ring
  have hmem : a - L a • n0 ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hn0, smul_eq_mul, mul_one, sub_self]
  have h := hker _ hmem
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  rw [h]; rfl

/-- In a chart, the cofactor vector is `G_φ = −c N_H` with `c = chartDet` (so `G ∥ N_H`). -/
lemma cofG_chart (hN : ChartNormal ch N) (b : Module.Basis (Fin 𝔪) ℝ E) {y : E} (hy : y ∈ ch.U) :
    cofG b ch.φ y = -(chartDet ch N b y) • (N (ch.φ y)).1 := by
  have h : ∀ a, (coordMat (vecCons (hor (ch.φ y) (eV a)) fun j => fderiv ℝ ch.φ y (b j))).det =
      rip (eV a) (N (ch.φ y)).1 * chartDet ch N b y := by
    intro a
    rw [← detCol_apply, detCol_chart hN b hy, g1Lin_apply, g1pair_hor, rip_comm]
  simp only [cofG, h]
  conv_rhs => rw [← (eV (V := V)).sum_repr' (N (ch.φ y)).1]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, rip_eq_real_inner]; congr 1; ring

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
/-- Block form of a Gram determinant with a unit first vector orthogonal to the others. -/
lemma det_gram_vecCons (Nv : V × ℝ) (w : Fin 𝔪 → V × ℝ)
    (h1 : rip Nv.1 Nv.1 + Nv.2 * Nv.2 = 1) (h0 : ∀ k, rip Nv.1 (w k).1 + Nv.2 * (w k).2 = 0) :
    (Matrix.of fun i j => rip ((vecCons Nv w) i).1 ((vecCons Nv w) j).1 +
        ((vecCons Nv w) i).2 * ((vecCons Nv w) j).2).det =
      (Matrix.of fun k l => rip (w k).1 (w l).1 + (w k).2 * (w l).2).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, h0, h1, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul,
    Fin.succAbove_zero]
  congr 1

omit [FiniteDimensional ℝ E] in
/-- `c² = det(g₁-Gram of ∂φ)`. -/
lemma chartDet_sq (hN : ChartNormal ch N) (b : Module.Basis (Fin 𝔪) ℝ E) {y : E} (hy : y ∈ ch.U) :
    chartDet ch N b y ^ 2 = (gramC ch b y).det := by
  have hM := hN.unit _ (ch.mapsTo hy)
  have hfam : (fun c => frameLin (ch.φ y)
      (vecCons (ofFrameC (ch.φ y) (N (ch.φ y))) (fun j => fderiv ℝ ch.φ y (b j)) c)) =
      vecCons (N (ch.φ y)) (fun j => frameLin (ch.φ y) (fderiv ℝ ch.φ y (b j))) := by
    funext c
    cases c using Fin.cases <;> simp [frameLin_ofFrameC]
  rw [chartDet, detCol_apply, ← det_coordMat_frameLin (ch.φ y), hfam, det_coordMat_sq,
    det_gram_vecCons]
  · congr 1
    ext k l
    simp only [Matrix.of_apply, gramC_apply]
    rfl
  · rw [rip_self, ← hM]; ring
  · intro k
    have := hN.normal y hy (b k)
    rw [g1pair_eq] at this
    simpa [frameLin] using this

/-- **Coherence (pointwise).** `|G_φ| = |N_H| √det(g₁-Gram of ∂φ)`: the cofactor density of the
chart is the `σ_H` chart density `sigmaHDensity` of `Rigidity.lean`. -/
theorem norm_cofG_chart (hN : ChartNormal ch N) (b : Module.Basis (Fin 𝔪) ℝ E) {y : E}
    (hy : y ∈ ch.U) : ‖cofG b ch.φ y‖ = sigmaHDensity ch N b y := by
  rw [cofG_chart hN b hy, norm_smul, norm_neg, sigmaHDensity, ← chartDet_sq hN b hy,
    Real.sqrt_sq_eq_abs, Real.norm_eq_abs, mul_comm]

end Chart

/-! ### Dilations and homogeneity of the cofactor densities -/

/-- The dilation `δ_r(z,t) = (rz, r²t)` in coordinates, as a continuous linear map of `V × ℝ`. -/
def dilL (r : ℝ) : (V × ℝ) →L[ℝ] V × ℝ :=
  (r • ContinuousLinearMap.fst ℝ V ℝ).prod (r ^ 2 • ContinuousLinearMap.snd ℝ V ℝ)

omit [FiniteDimensional ℂ V] in
@[simp] lemma dilL_apply (r : ℝ) (p : V × ℝ) : dilL r p = (r • p.1, r ^ 2 * p.2) := by
  simp [dilL]

omit [FiniteDimensional ℂ V] in
/-- Sanity check: `dilL r` is `Heis.dil r` in coordinates. -/
lemma dilL_eq_dil (r : ℝ) (p : V × ℝ) : dilL r p = (Heis.dil r (Heis.ofProd p)).toProd := by
  simp only [dilL_apply, Heis.dil, Heis.ofProd, Heis.toProd]
  congr 1

omit [FiniteDimensional ℂ V] in
lemma dilL_one : (dilL 1 : (V × ℝ) →L[ℝ] V × ℝ) = ContinuousLinearMap.id ℝ _ := by
  ext p <;> simp

/-- Homogeneity `G_{δ_r ∘ f} = r^{2n+1} G_f` (used for CKL-RIG Lemma 3.1, `P₀(δ_r Σ) = r^{2n+1} P₀(Σ)`). -/
theorem cofG_dil (b : Module.Basis (Fin 𝔪) ℝ E) {f : E → V × ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (r : ℝ) :
    cofG b (dilL r ∘ f) x = r ^ (𝔪 + 1) • cofG b f x := by
  have hd : fderiv ℝ (dilL r ∘ f) x = (dilL r).comp (fderiv ℝ f x) :=
    ((dilL r).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp only [cofG, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  set w : Fin 𝔪 → V × ℝ := fun j => fderiv ℝ f x (b j)
  set M := coordMat (vecCons (hor (f x) (eV a)) w)
  set u : Fin (𝔪 + 1) → ℝ := vecCons r fun _ => 1
  set v : Fin (𝔪 + 1) → ℝ := vecCons 1 fun _ => r
  have hM : coordMat (vecCons (hor ((dilL r ∘ f) x) (eV a)) fun j => fderiv ℝ (dilL r ∘ f) x (b j))
      = Matrix.of fun i j => v j * (Matrix.of fun i j => u i * M i j) i j := by
    ext i j
    simp only [hd, ContinuousLinearMap.coe_comp, Function.comp_apply, Matrix.of_apply, M, u, v,
      w]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [coordMat, hor, smul_comm (I : ℂ) r, rip_rsmul_left, rip_rsmul_right] <;> ring
  rw [hM, Matrix.det_mul_row, Matrix.det_mul_column]
  simp only [u, v, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.prod_const_one, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul]
  ring

/-- Homogeneity `v_{δ_r ∘ f} = r^{2n+2} v_f` (used for CKL-RIG Lemma 3.1, `|δ_r Ω| = r^{2n+2} |Ω|`). -/
theorem cofV_dil (b : Module.Basis (Fin 𝔪) ℝ E) {f : E → V × ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (r : ℝ) :
    cofV b (dilL r ∘ f) x = r ^ (𝔪 + 2) * cofV b f x := by
  have hd : fderiv ℝ (dilL r ∘ f) x = (dilL r).comp (fderiv ℝ f x) :=
    ((dilL r).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have hM : (Matrix.of fun k j => rip (eV k) (fderiv ℝ (dilL r ∘ f) x (b j)).1) =
      Matrix.of fun k j => r * (Matrix.of fun k j => rip (eV k) (fderiv ℝ f x (b j)).1) k j := by
    ext k j; simp [hd, rip_rsmul_right]
  simp only [cofV, hM, Matrix.det_mul_column, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Function.comp_apply, dilL_apply]
  ring

/-! ### The chart functionals `P_c`, `V_c` -/

/-- The orientation sign `ε = sgn det[n₀, ∂_1 φ, …, ∂_{2n} φ] ∈ {−1, 0, 1}` of a chart relative to
`N` (`≠ 0` on the chart, `chartDet_ne_zero`); the chart is positively oriented (normal first) iff `ε = 1`. -/
def orientC {S : Set (V × ℝ)} (ch : C2Chart E S) (N : V × ℝ → V × ℝ)
    (b : Module.Basis (Fin 𝔪) ℝ E) (y : E) : ℝ :=
  ((SignType.sign (chartDet ch N b y) : SignType) : ℝ)

lemma chartDet_ne_zero {S : Set (V × ℝ)} {ch : C2Chart E S} {N : V × ℝ → V × ℝ}
    [FiniteDimensional ℝ E] (hN : ChartNormal ch N) (b : Module.Basis (Fin 𝔪) ℝ E) {y : E}
    (hy : y ∈ ch.U) : chartDet ch N b y ≠ 0 := by
  intro h
  have h2 := chartDet_sq hN b hy
  rw [h, sq, mul_zero] at h2
  -- the Gram determinant of an immersion is positive
  have hli : LinearIndependent ℝ
      (fun k => WithLp.toLp 2 (frameLin (ch.φ y) (fderiv ℝ ch.φ y (b k)))) := by
    set f : E →ₗ[ℝ] WithLp 2 (V × ℝ) := (WithLp.linearEquiv 2 ℝ (V × ℝ)).symm.toLinearMap ∘ₗ
      frameLin (ch.φ y) ∘ₗ (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ)
    have hf : LinearMap.ker f = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact (WithLp.linearEquiv 2 ℝ (V × ℝ)).symm.injective.comp
        ((frameLin_injective _).comp (ch.immersion y hy))
    exact b.linearIndependent.map' f hf
  have hdet : 0 < (gramC ch b y).det := (Matrix.posDef_gram_of_linearIndependent hli).det_pos
  linarith

lemma orientC_sq {S : Set (V × ℝ)} {ch : C2Chart E S} {N : V × ℝ → V × ℝ}
    [FiniteDimensional ℝ E] (hN : ChartNormal ch N) (b : Module.Basis (Fin 𝔪) ℝ E) {y : E}
    (hy : y ∈ ch.U) : orientC ch N b y = 1 ∨ orientC ch N b y = -1 := by
  rcases lt_or_gt_of_ne (chartDet_ne_zero hN b hy) with h | h
  · right; simp [orientC, sign_neg h]
  · left; simp [orientC, sign_pos h]

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S}
  (σ : HPerimeterData S c)

/-- The basis of `HPerimeterData` indexed by `Fin (2n)` (`dim E = dim_ℝ V`). -/
def cbasis (h : Module.finrank ℝ E = 𝔪) : Module.Basis (Fin 𝔪) ℝ E :=
  σ.basis.reindex (finCongr h)

/-- The **chart perimeter functional** `P_c(Ψ) = Σ_ℓ ∫_{U_ℓ} χ_ℓ(φ_ℓ y) |G_{Ψ∘φ_ℓ}(y)| dy` of the deformed
hypersurface `Ψ(Σ)`, in the fixed charts `Ψ ∘ φ_ℓ` with the same partition of unity (CKL-JS §2,
the chart densities of perimeter and volume and the proof of CKL-JS Proposition 2.6). -/
def Pc (b : Module.Basis (Fin 𝔪) ℝ E) (Ψ : V × ℝ → V × ℝ) : ℝ :=
  ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * ‖cofG b (Ψ ∘ (c i).φ) y‖ ∂b.addHaar

/-- The **chart volume functional** `V_c(Ψ) = Σ_ℓ ∫_{U_ℓ} χ_ℓ(φ_ℓ y) ε_ℓ(y) v_{Ψ∘φ_ℓ}(y) dy`
(`∫_{∂(ΨΩ)} t dz` with `ε_ℓ` orienting the charts by `N`; CKL-JS §2, the chart densities of perimeter and volume). -/
def Vc (b : Module.Basis (Fin 𝔪) ℝ E) (N : V × ℝ → V × ℝ) (Ψ : V × ℝ → V × ℝ) : ℝ :=
  ∑ i ∈ σ.s, ∫ y in (c i).U,
    σ.χ i ((c i).φ y) * orientC (c i) N b y * cofV b (Ψ ∘ (c i).φ) y ∂b.addHaar

omit [FiniteDimensional ℂ V] [MeasurableSpace E] [BorelSpace E] in
lemma gramC_reindex {ι' ι'' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
    (ch : C2Chart E S) (b : Module.Basis ι' ℝ E) (e : ι' ≃ ι'') (y : E) :
    gramC ch (b.reindex e) y = (gramC ch b y).submatrix e.symm e.symm := by
  ext k l; simp [gramC, Matrix.gram_apply, Module.Basis.reindex_apply]

omit [FiniteDimensional ℂ V] [MeasurableSpace E] [BorelSpace E] in
lemma sigmaHDensity_reindex {ι' ι'' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype ι'']
    [DecidableEq ι''] (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (b : Module.Basis ι' ℝ E)
    (e : ι' ≃ ι'') (y : E) : sigmaHDensity ch N (b.reindex e) y = sigmaHDensity ch N b y := by
  rw [sigmaHDensity, sigmaHDensity, gramC_reindex, Matrix.det_submatrix_equiv_self]

/-- **Coherence:** `P_c(Id) = P₀(Σ)`, the latter the `σ_H`-integral of `1` already used in
`Rigidity.lean` (`σ.P0`). -/
theorem Pc_id [FiniteDimensional ℝ E] (h : Module.finrank ℝ E = 𝔪) {N : V × ℝ → V × ℝ}
    (hN : IsUnitNormal S c N) : σ.Pc (σ.cbasis h) id = σ.P0 N := by
  simp only [Pc, P0, HPerimeterData.integral, weight, mul_one, Function.id_comp]
  rw [cbasis, Module.Basis.addHaar_reindex]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  rw [norm_cofG_chart (hN.chart i) _ hy, sigmaHDensity_reindex]

/-- Homogeneity of `P_c`: `P_c(δ_r ∘ Ψ) = r^{2n+1} P_c(Ψ)` for `r ≥ 0`. -/
theorem Pc_dil (b : Module.Basis (Fin 𝔪) ℝ E) {Ψ : V × ℝ → V × ℝ} (hΨ : Differentiable ℝ Ψ)
    {r : ℝ} (hr : 0 ≤ r) : σ.Pc b (dilL r ∘ Ψ) = r ^ (𝔪 + 1) * σ.Pc b Ψ := by
  simp only [Pc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  have hd : DifferentiableAt ℝ (Ψ ∘ (c i).φ) y :=
    (hΨ _).comp y (((c i).contDiff.contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt
      (by norm_num))
  rw [Function.comp_assoc, cofG_dil b hd, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hr]
  ring

/-- Homogeneity of `V_c`: `V_c(δ_r ∘ Ψ) = r^{2n+2} V_c(Ψ)`. -/
theorem Vc_dil (b : Module.Basis (Fin 𝔪) ℝ E) (N : V × ℝ → V × ℝ) {Ψ : V × ℝ → V × ℝ}
    (hΨ : Differentiable ℝ Ψ) (r : ℝ) : σ.Vc b N (dilL r ∘ Ψ) = r ^ (𝔪 + 2) * σ.Vc b N Ψ := by
  simp only [Vc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  have hd : DifferentiableAt ℝ (Ψ ∘ (c i).φ) y :=
    (hΨ _).comp y (((c i).contDiff.contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt
      (by norm_num))
  rw [Function.comp_assoc, cofV_dil b hd]
  ring

end HPerimeterData

end PansuC2
