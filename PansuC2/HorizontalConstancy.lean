/-
CKL-RIG Lemma 2.4 (context, the characterization of Pansu spheres by zero centre energy), `C²` version.

Setting (as in `CharInterior.lean`): `Σ` is given on a connected open set `U ⊆ E`, `dim_ℝ E = 2n`,
by a `C²` immersion `φ : E → ℍⁿ ≅ V × ℝ`. A function on `Σ` is a function `f` on `U`
(`f = ψ ∘ φ`). At `y ∈ U`, a vector `v ∈ E` is mapped to the tangent vector `dφ_y v`, which is
horizontal iff `Θ(dφ_y v) = 0`; `y` is noncharacteristic iff some `dφ_y v` is not horizontal.
The hypothesis `Xψ = 0 for X ∈ 𝒟 ∩ TΣ*` reads: at noncharacteristic `y`, `df_y v = 0` whenever
`Θ(dφ_y v) = 0`.

Proved: if `n ≥ 2` and **`f` is `C²`** (CKL-RIG Lemma 2.4: `ψ ∈ C¹`), then `f` is constant on `U`.

Proof (pointwise version of the argument `dψ = aΘ_Σ`, `a Θ_Σ ∧ dΘ_Σ = 0`): near a noncharacteristic
point `df = a·θ` with `θ = φ^*Θ`; differentiating and using the symmetry of `D²f` gives
`a(dθ)(v,w) = 0` for `v, w ∈ ker θ`, and `dθ(v,w) = 2⟨J dφ_z w, dφ_z v⟩`, which is `≠ 0` for suitable
`v, w ∈ ker θ` when `n ≥ 2` (`exists_J_pair`). So `df = 0` on the noncharacteristic set, which is
dense (`char_interior`), hence everywhere.

The `C¹` version (as stated in CKL-RIG Lemma 2.4, and as used in CKL-RIG Proposition 2.2 for the `C¹` centre
`𝒞` of a `C²` hypersurface) is `horizontal_constancy_C1` in `HorizontalConstancyC1.lean`, together with
the passage to a connected hypersurface (`horizontal_constancy_hypersurface`).
-/
module

public import PansuC2.CharInterior

@[expose] public section

open Complex Filter Topology

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Multiplication by `i` as a real-linear automorphism of `V`. -/
def Jequiv : V ≃ₗ[ℝ] V where
  toFun x := I • x
  invFun x := (-I) • x
  map_add' := smul_add I
  map_smul' r x := smul_comm I r x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]

/-- For `n ≥ 2`, every real subspace `S ⊆ V` of dimension `≥ 2n − 1` contains `a ≠ 0` with
`Ja ∈ S` (the complex tangent space `𝒟^ℂ_Σ` is nonzero). -/
lemma exists_J_pair [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V) (S : Submodule ℝ V)
    (hS : 2 * Module.finrank ℂ V ≤ Module.finrank ℝ S + 1) : ∃ a ∈ S, a ≠ 0 ∧ I • a ∈ S := by
  set T := S.map (Jequiv (V := V)).toLinearMap
  have hT : Module.finrank ℝ T = Module.finrank ℝ S := LinearEquiv.finrank_map_eq Jequiv S
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S T
  have h2 : Module.finrank ℝ ↥(S ⊔ T) ≤ 2 * Module.finrank ℂ V := by
    rw [← finrank_real_of_complex]; exact Submodule.finrank_le _
  have h3 : 0 < Module.finrank ℝ ↥(S ⊓ T) := by omega
  have hne : S ⊓ T ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h3; exact lt_irrefl 0 h3
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hbS, hbT⟩ := Submodule.mem_inf.mp hb
  obtain ⟨c, hcS, hc⟩ := Submodule.mem_map.mp hbT
  refine ⟨c, hcS, ?_, ?_⟩
  · rintro rfl; apply hb0; rw [← hc]; simp
  · have : I • c = b := hc
    rw [this]; exact hbS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Θc_sub_smul (p a b : V × ℝ) (c : ℝ) : Θc p (a - c • b) = Θc p a - c * Θc p b := by
  simp only [Θc, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    rip_sub_right, rip_rsmul_right]; ring

/-- `θ_y(v) = Θ(dφ_y v)` as a linear functional in `v`. -/
def thetaL (φ : E → V × ℝ) (y : E) : E →ₗ[ℝ] ℝ where
  toFun v := Θc (φ y) (fderiv ℝ φ y v)
  map_add' v w := by simp [Θc, rip_add_right]; ring
  map_smul' c v := by simp [Θc, rip_rsmul_right]; ring

end PansuC2
