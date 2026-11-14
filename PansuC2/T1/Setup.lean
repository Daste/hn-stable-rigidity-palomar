/-
T1, setup: coordinates and Lebesgue measure on `ℍⁿ = ℂⁿ × ℝ`.

* `Bh`: the basis `e_t = (0,1)`, `(e_k, 0)` of `V × ℝ` whose coordinates are `coordVec`
  (`(t, ⟨e_1, z⟩, …, ⟨e_{2n}, z⟩)`, `e = eV`); the determinant of a linear map of `V × ℝ` is the
  determinant of the `coordMat` of the images of `Bh` (`det_eq_det_coordMat`), and `coordMat` of the
  images of columns under `T` is multiplied by `det T` (`det_coordMat_map`).
* For `V = ℂⁿ = EuclideanSpace ℂ (Fin n)`: Mathlib's `volume` on `ℂⁿ` (the Lebesgue measure of the
  real inner product space `ℂⁿ`) is the Haar measure of the orthonormal basis `eV`
  (`volume_eq_addHaar_eV`), so that `R₀ : E × ℝ → ℂⁿ × ℝ`, `(y, s) ↦ (Σ_j y_j e_j, s)` (coordinates
  in a basis `b` of `E`) sends `b.addHaar ⊗ ds` to `volume` (`measurePreserving_R0`).
-/
module

public import PansuC2.ChartDivergence
public import PansuC2.GraphChart

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix

noncomputable section

namespace PansuC2

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

lemma finrank_prod_real : Module.finrank ℝ (V × ℝ) = 𝔪 + 1 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- `coordVec` as a linear equivalence `V × ℝ ≃ ℝ^{2n+1}`. -/
def coordEquiv : (V × ℝ) ≃ₗ[ℝ] (Fin (𝔪 + 1) → ℝ) :=
  LinearEquiv.ofBijective coordVec ⟨coordVec_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_prod_real, Module.finrank_fin_fun])).mp coordVec_injective⟩

@[simp] lemma coordEquiv_apply (x : V × ℝ) : coordEquiv x = coordVec x := rfl

/-- The basis `e_t, (e_1, 0), …, (e_{2n}, 0)` of `V × ℝ` (coordinates `coordVec`). -/
def Bh : Module.Basis (Fin (𝔪 + 1)) ℝ (V × ℝ) := Module.Basis.ofEquivFun coordEquiv

lemma Bh_repr (x : V × ℝ) (r : Fin (𝔪 + 1)) : Bh.repr x r = coordVec x r := by
  simp [Bh]

lemma coordVec_Bh (c : Fin (𝔪 + 1)) : coordVec (Bh (V := V) c) = Pi.single c 1 := by
  funext r
  rw [← Bh_repr, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  by_cases h : r = c
  · subst h; simp
  · simp [h, Ne.symm h]

lemma Bh_zero : Bh (V := V) 0 = ((0 : V), (1 : ℝ)) := by
  apply coordVec_injective
  rw [coordVec_Bh]
  funext r
  cases r using Fin.cases with
  | zero => simp
  | succ k => simp [Pi.single_apply, Fin.succ_ne_zero]

lemma Bh_succ (k : Fin 𝔪) : Bh (V := V) k.succ = ((eV k : V), (0 : ℝ)) := by
  apply coordVec_injective
  rw [coordVec_Bh]
  funext r
  cases r using Fin.cases with
  | zero => simp [Pi.single_apply, (Fin.succ_ne_zero k).symm]
  | succ j =>
    simp only [coordVec_succ, Pi.single_apply, Fin.succ_inj]
    rw [eV_orthonormal]

/-- The matrix of a linear map of `V × ℝ` in the basis `Bh` is `coordMat` of the images of `Bh`. -/
lemma toMatrix_Bh (T : (V × ℝ) →ₗ[ℝ] (V × ℝ)) :
    LinearMap.toMatrix Bh Bh T = coordMat (fun c => T (Bh c)) := by
  ext r c
  rw [LinearMap.toMatrix_apply, Bh_repr, coordMat_apply']

/-- `det T = det[T e_t, T(e_1,0), …, T(e_{2n},0)]` in Euclidean coordinates. -/
lemma det_eq_det_coordMat (T : (V × ℝ) →ₗ[ℝ] (V × ℝ)) :
    LinearMap.det T = (coordMat fun c => T (Bh c)).det := by
  rw [← LinearMap.det_toMatrix Bh, toMatrix_Bh]

/-- `coordMat (T ∘ u) = [T] coordMat u`. -/
lemma coordMat_map (T : (V × ℝ) →ₗ[ℝ] (V × ℝ)) (u : Fin (𝔪 + 1) → V × ℝ) :
    coordMat (fun c => T (u c)) = LinearMap.toMatrix Bh Bh T * coordMat u := by
  ext r c
  have h := congrFun (LinearMap.toMatrix_mulVec_repr Bh Bh T (u c)) r
  rw [Bh_repr] at h
  rw [coordMat_apply', ← h, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Bh_repr, coordMat_apply']

/-- `det[T u_0, …, T u_{2n}] = det T · det[u_0, …, u_{2n}]`. -/
lemma det_coordMat_map (T : (V × ℝ) →ₗ[ℝ] (V × ℝ)) (u : Fin (𝔪 + 1) → V × ℝ) :
    (coordMat fun c => T (u c)).det = LinearMap.det T * (coordMat u).det := by
  rw [coordMat_map, Matrix.det_mul, LinearMap.det_toMatrix]

/-- `detCol (T ∘ w) (T a) = det T · detCol w a`. -/
lemma detCol_map (T : (V × ℝ) →ₗ[ℝ] (V × ℝ)) (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) :
    detCol (fun j => T (w j)) (T a) = LinearMap.det T * detCol w a := by
  rw [detCol_apply, detCol_apply, ← det_coordMat_map]
  congr 2
  funext c
  cases c using Fin.cases <;> rfl

/-- Expansion in the orthonormal basis `eV`: `w = Σ_k ⟨e_k, w⟩ e_k`. -/
lemma eV_expand (w : V) : w = ∑ k, rip (eV k) w • (eV k : V) := by
  have := (eV (V := V)).sum_repr' w
  calc w = ∑ k, inner ℝ (eV k : V) w • (eV k : V) := this.symm
    _ = _ := Finset.sum_congr rfl fun k _ => by rw [rip_eq_real_inner]

end General

/-! ### The Lebesgue measure of `ℂⁿ × ℝ` -/

section Euclid

variable {n : ℕ}

/-- The real inner product of `ℂⁿ` (Mathlib's instance on `EuclideanSpace ℂ (Fin n)`) is
`rip x y = Re ⟨x, y⟩`. -/
lemma inner_real_euclidean (x y : EuclideanSpace ℂ (Fin n)) : inner ℝ x y = rip x y := by
  simp only [rip, PiLp.inner_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.inner, mul_comm]

/-- `eV` is orthonormal for Mathlib's real inner product on `ℂⁿ`. -/
lemma orthonormal_eV_euclidean :
    Orthonormal ℝ (fun k => (eV k : EuclideanSpace ℂ (Fin n))) := by
  rw [orthonormal_iff_ite]
  intro k j
  rw [inner_real_euclidean, eV_orthonormal]

/-- The orthonormal basis `eV` of `ℂⁿ` as a real basis. -/
def eVB (n : ℕ) :
    Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ (EuclideanSpace ℂ (Fin n)) :=
  @OrthonormalBasis.toBasis _ ℝ _ (EuclideanSpace ℂ (Fin n)) _ InnerProductSpace.complexToReal _
    (eV (V := EuclideanSpace ℂ (Fin n)))

@[simp] lemma eVB_apply (k : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) :
    eVB n k = (eV k : EuclideanSpace ℂ (Fin n)) := by
  have h : ⇑(eVB n) = fun k => (eV k : EuclideanSpace ℂ (Fin n)) := by simp [eVB]
  exact congrFun h k

lemma orthonormal_eVB : Orthonormal ℝ (eVB n) := by
  have h : ⇑(eVB n) = fun k => (eV k : EuclideanSpace ℂ (Fin n)) := by simp [eVB]
  rw [h]; exact orthonormal_eV_euclidean

/-- `volume` on `ℂⁿ` is the Haar measure of the orthonormal basis `eV`. -/
lemma volume_eq_addHaar_eV :
    (volume : Measure (EuclideanSpace ℂ (Fin n))) = (eVB n).addHaar := by
  have h := ((eVB n).toOrthonormalBasis orthonormal_eVB).addHaar_eq_volume
  rw [← h, Module.Basis.toBasis_toOrthonormalBasis]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)

/-- The linear isomorphism `E ≃ ℂⁿ`, `b_j ↦ e_j`. -/
def Rz : E ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
  (b.equiv (eVB n) (Equiv.refl _)).toContinuousLinearEquiv

omit [MeasurableSpace E] [BorelSpace E] in
lemma Rz_basis (j : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) :
    Rz b (b j) = (eV j : EuclideanSpace ℂ (Fin n)) := by
  simp [Rz]

lemma map_Rz : Measure.map (Rz b) b.addHaar = volume := by
  rw [volume_eq_addHaar_eV, Module.Basis.map_addHaar]
  congr 1
  simp [Rz, Module.Basis.map_equiv]

lemma measurePreserving_Rz : MeasurePreserving (Rz b) b.addHaar volume :=
  ⟨(Rz b).continuous.measurable, map_Rz b⟩

/-- The coordinate map `R₀(y, s) = (Σ_j y_j e_j, s)` of `ℂⁿ × ℝ`. -/
def R0 (q : E × ℝ) : EuclideanSpace ℂ (Fin n) × ℝ := (Rz b q.1, q.2)

/-- `R₀` sends `b.addHaar ⊗ ds` to the Lebesgue measure `dz dt` of `ℂⁿ × ℝ`. -/
lemma measurePreserving_R0 :
    MeasurePreserving (R0 b) (b.addHaar.prod volume) (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)) := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_Rz b).prod (MeasurePreserving.id volume)

end Euclid

end PansuC2
