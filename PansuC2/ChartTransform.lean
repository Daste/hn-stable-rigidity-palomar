/-
Transformation rule for the cofactor densities under a change of chart (CKL-JS §2, "Cofactor
densities": "For a chart change `f ∘ χ` one has `G_{f∘χ} = (det Dχ) G_f ∘ χ`", and similarly for `v`).

For `χ : E → E` differentiable at `x` and `f` differentiable at `χ x`:
`cofG_comp`: `G_{f∘χ}(x) = det Dχ(x) · G_f(χ x)`; `cofV_comp`: `v_{f∘χ}(x) = det Dχ(x) · v_f(χ x)`
(`det` the determinant of the linear map `Dχ(x) : E → E`, independent of the basis).
Consequently `|G_{f∘χ}| = |det Dχ| |G_f| ∘ χ` (`norm_cofG_comp`), so `|G| dx` is invariant under
changes of chart (change of variables), and the zero set of `G_{f∘χ}` is `χ⁻¹` of that of `G_f` where
`χ` is a local diffeomorphism.
-/
module

public import PansuC2.ChartFunctionals

@[expose] public section

open Complex Filter Topology Set Matrix

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

/-- Column operations on `[a, w_1, …, w_{2n}]`: replacing `w_j` by `Σ_k M_{kj} w_k` multiplies the
determinant by `det M`. -/
lemma det_coordMat_vecCons_comb (a : V × ℝ) (w : Fin 𝔪 → V × ℝ) (M : Matrix (Fin 𝔪) (Fin 𝔪) ℝ) :
    (coordMat (vecCons a fun j => ∑ k, M k j • w k)).det = M.det * (coordMat (vecCons a w)).det := by
  set B : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) ℝ := Matrix.of fun r c =>
    Fin.cases (motive := fun _ => ℝ) (Fin.cases (motive := fun _ => ℝ) 1 (fun _ => 0) c)
      (fun k => Fin.cases (motive := fun _ => ℝ) 0 (fun j => M k j) c) r with hB
  have hM : coordMat (vecCons a fun j => ∑ k, M k j • w k) = coordMat (vecCons a w) * B := by
    ext r c
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, hB, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ]
    cases c using Fin.cases with
    | zero => cases r using Fin.cases <;> simp [coordMat]
    | succ j =>
      simp only [Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add, Matrix.cons_val_succ]
      cases r using Fin.cases with
      | zero =>
        simp only [coordMat_zero, Matrix.cons_val_succ, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      | succ i =>
        simp only [coordMat_succ, Matrix.cons_val_succ, Prod.fst_sum, Prod.smul_fst,
          rip_sum_right, rip_rsmul_right]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hBdet : B.det = M.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [hB, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    congr 1
  rw [hM, Matrix.det_mul, hBdet, mul_comm]

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- `D(f∘χ)(b_j) = Σ_k [Dχ]_{kj} Df(b_k)`. -/
lemma fderiv_comp_basis {f : E → V × ℝ} {χ : E → E} {x : E}
    (hf : DifferentiableAt ℝ f (χ x)) (hχ : DifferentiableAt ℝ χ x) (j : Fin 𝔪) :
    fderiv ℝ (f ∘ χ) x (b j) = ∑ k, LinearMap.toMatrix b b (fderiv ℝ χ x : E →ₗ[ℝ] E) k j •
      fderiv ℝ f (χ x) (b k) := by
  rw [fderiv_comp x hf hχ, ContinuousLinearMap.coe_comp, Function.comp_apply]
  conv_lhs => rw [← b.sum_repr (fderiv ℝ χ x (b j))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]

/-- **Transformation rule** `G_{f∘χ} = (det Dχ) G_f ∘ χ` (CKL-JS §2, "Cofactor densities"). -/
theorem cofG_comp {f : E → V × ℝ} {χ : E → E} {x : E}
    (hf : DifferentiableAt ℝ f (χ x)) (hχ : DifferentiableAt ℝ χ x) :
    cofG b (f ∘ χ) x = LinearMap.det (fderiv ℝ χ x : E →ₗ[ℝ] E) • cofG b f (χ x) := by
  simp only [cofG, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [fderiv_comp_basis b hf hχ, Function.comp_apply]
  rw [det_coordMat_vecCons_comb, LinearMap.det_toMatrix]
  ring

/-- **Transformation rule** `v_{f∘χ} = (det Dχ) v_f ∘ χ` (CKL-JS §2, "Cofactor densities"). -/
theorem cofV_comp {f : E → V × ℝ} {χ : E → E} {x : E}
    (hf : DifferentiableAt ℝ f (χ x)) (hχ : DifferentiableAt ℝ χ x) :
    cofV b (f ∘ χ) x = LinearMap.det (fderiv ℝ χ x : E →ₗ[ℝ] E) * cofV b f (χ x) := by
  set A : Matrix (Fin 𝔪) (Fin 𝔪) ℝ := Matrix.of fun k j => rip (eV k) (fderiv ℝ f (χ x) (b j)).1
  set M := LinearMap.toMatrix b b (fderiv ℝ χ x : E →ₗ[ℝ] E)
  have hmat : (Matrix.of fun k j => rip (eV k) (fderiv ℝ (f ∘ χ) x (b j)).1) = A * M := by
    ext k j
    simp only [Matrix.of_apply, fderiv_comp_basis b hf hχ, Prod.fst_sum, Prod.smul_fst,
      rip_sum_right, rip_rsmul_right, Matrix.mul_apply, A]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [cofV, cofV, hmat, Matrix.det_mul, LinearMap.det_toMatrix, Function.comp_apply]
  ring

/-- `|G_{f∘χ}| = |det Dχ| |G_f| ∘ χ`: the perimeter density transforms as a density. -/
theorem norm_cofG_comp {f : E → V × ℝ} {χ : E → E} {x : E}
    (hf : DifferentiableAt ℝ f (χ x)) (hχ : DifferentiableAt ℝ χ x) :
    ‖cofG b (f ∘ χ) x‖ = |LinearMap.det (fderiv ℝ χ x : E →ₗ[ℝ] E)| * ‖cofG b f (χ x)‖ := by
  rw [cofG_comp b hf hχ, norm_smul, Real.norm_eq_abs]

/-- Sanity check: the identity change of chart. -/
example (f : E → V × ℝ) (x : E) (hf : DifferentiableAt ℝ f x) :
    cofG b (f ∘ id) x = cofG b f x := by
  rw [cofG_comp b hf differentiableAt_id, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.det_id,
    one_smul, id]

end PansuC2
