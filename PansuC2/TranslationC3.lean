/-
**CKL-RIG Proposition 3.3** (`Lα = 0` weakly) unconditionally for `C²` hypersurfaces (the names keep
the suffix `_C3` of the `C³` route, where they were first proved): the hypothesis `LocalPairing` of
`jacobiForm_alpha_eq_zero` / `weakJacobi_alpha` is discharged by `HPerimeterData.localPairing`.

Non-vacuity: on the model `𝒮_a` (`n = 2`) all hypotheses hold (`model_HZeroEq`).
-/
module

public import PansuC2.PairingApprox
public import PansuC2.ModelC3
public import PansuC2.HPerimeterExists

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

attribute [local instance] InnerProductSpace.complexToReal

variable {S : Set (V × ℝ)}

namespace HPerimeterData

variable {ι : Type*} {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- **CKL-RIG Proposition 3.3** (`C²` hypersurfaces, `n ≥ 2`): if `H₀ ≡ h` on `Σ_reg`, then
`𝒥(α, ψ) = 0` for every `ψ ∈ C¹_c(Σ_reg)`. -/
theorem jacobiForm_alpha_eq_zero_C3 (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S) (hN : IsUnitNormal S c N)
    {h : ℝ} (hH : HZeroEq c N h) {ψ : V × ℝ → ℝ} (hψ : IsRegTest c N ψ) :
    σ.jacobiForm N (alphaFn N) ψ = 0 :=
  σ.jacobiForm_alpha_eq_zero (b := σ.cbasis (finrank_E_eq hE)) hE hS hN hH
    (σ.localPairing hn hE (finrank_E_eq hE) hS hN) hψ

/-- **CKL-RIG Proposition 3.3** (`C²` hypersurfaces): `Lα = 0` weakly when `H₀ ≡ h` on `Σ_reg`. -/
theorem weakJacobi_alpha_C3 (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S) (hN : IsUnitNormal S c N)
    {h : ℝ} (hH : HZeroEq c N h) : σ.WeakJacobi N (alphaFn N) fun _ => 0 :=
  σ.weakJacobi_alpha (b := σ.cbasis (finrank_E_eq hE)) hE hS hN hH
    (σ.localPairing hn hE (finrank_E_eq hE) hS hN)

end HPerimeterData

/-- Non-vacuity: on the model `𝒮_a` in `ℍ²` all hypotheses of `weakJacobi_alpha_C3` hold, so
`Lα = 0` weakly on `𝒮_a`. -/
example (a : Heis (EuclideanSpace ℂ (Fin 2))) :
    ∃ σ : HPerimeterData (modelSet a) (modelAtlas a),
      σ.WeakJacobi (modelNormal a) (alphaFn (modelNormal a)) fun _ => 0 := by
  obtain ⟨σ⟩ := modelAtlas_hPerimeterData a
  exact ⟨σ, σ.weakJacobi_alpha_C3 (by simp) (by simp [finrank_real_of_complex])
    (isCompact_modelSet a) (modelAtlas_isUnitNormal a) (model_HZeroEq a)⟩

end PansuC2
