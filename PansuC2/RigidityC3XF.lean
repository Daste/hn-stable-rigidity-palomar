/-
CKL-RIG Theorem 1.1 (`C²` hypersurfaces) with the input `hess_XF` (CKL-RIG Proposition 4.6)
discharged: `C2_rigidity_C3_step2` has `step2` (CKL-RIG Theorem 4.1 Step 2,
`∫ F LF = −𝓔 − ∫|∇u|² − 2n P₀`) as its only remaining analytic hypothesis (discharged in `Step2.lean`;
final form `C2_rigidity_C3_final`).

Sanity and non-vacuity:
* `model_LFC_polar`: `LF = −2n` on `𝒮_a` (the computation after CKL-JS (3.4)), from
  `q = (2n−2)sec²u` and `|∇u|² = |E_u|² − 2Zu − 1 = 1`;
* `example`s: the hypotheses of `hessF_testField` and of `hess_XF_eq` hold on `𝒮_a ⊂ ℍ²`.
-/
module

public import PansuC2.HessianXF
public import PansuC2.ModelPotential

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

/-- **Sanity check of `LFC`**: `LF = −2n` on `𝒮_a` (after CKL-JS (3.4)), in the polar
charts (all of `𝒮_reg` off the equator). -/
theorem model_LFC_polar (hV : 2 ≤ Module.finrank ℂ V) (a : Heis V) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {z : V} (hz : z ∈ (polarChart a σ hσ).U)
    (hreg : (modelNormal a ((polarChart a σ hσ).φ z)).1 ≠ 0) :
    LFC (polarChart a σ hσ) (modelNormal a) z = -(2 * (Module.finrank ℂ V : ℝ)) := by
  have hi : ∃ i, modelAtlas a i = polarChart a σ hσ := by
    rcases hσ with rfl | rfl
    · exact ⟨some true, rfl⟩
    · exact ⟨some false, rfl⟩
  obtain ⟨i, hi⟩ := hi
  have hN : ChartNormal (polarChart a σ hσ) (modelNormal a) := hi ▸ modelAtlas_chartNormal a i
  have hy : z ∈ (modelAtlas a i).U := by rw [hi]; exact hz
  have hreg' : (modelNormal a ((modelAtlas a i).φ z)).1 ≠ 0 := by rw [hi]; exact hreg
  have hEu := model_EuSqC hV a i hy hreg'
  have hZu := model_ZuC hV a i hy hreg'
  rw [hi] at hEu hZu
  have hgu := gradUSqC_eq (finrank_real_of_complex V) hN hz hreg
  rw [hEu, hZu] at hgu
  have hc := cos_tiltC_ne_zero hN hz hreg
  rw [LFC, model_qC_polar a hσ hV hz hreg, hgu]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-- The test field `X_F = XFExt(·, N)` has normalized speed `F(α)` on `Σ_reg` (CKL-RIG Lemma 3.4). -/
lemma speedFn_XFExt {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}
    (hN : IsUnitNormal S c N) {X : V × ℝ → V × ℝ}
    (hXS : ∀ p ∈ S, X p = XFExt p (N p)) :
    ∀ p ∈ S, (N p).1 ≠ 0 → speedFn N X p = FFn N p := fun p hp h0 =>
  speedFn_eq_FFn_of_normal (hN.unit p hp) h0 (by rw [hXS p hp]; exact g1pair_XFExt p (hN.unit p hp))

namespace HPerimeterData

variable {ι : Type*} {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- **The input `hess_XF` of `C2_rigidity_C3`, discharged** (CKL-RIG Proposition 4.6 for the test field of
CKL-RIG Lemma 3.4, `C²` hypersurfaces): for every `C¹` field restricting to `X_F` on `Σ`,
`Hess(X_F, X_F) = ∫_Σ F LF dσ_H`. -/
theorem hess_XF_eq (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S)
    (hN : IsUnitNormal S c N)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ))) :
    ∀ XF : c1Fields V, (∀ p ∈ S, XF.1 p = XFExt p (N p)) →
      σ.hessF (σ.cbasis (finrank_E_eq hE)) N (2 * (Module.finrank ℂ V : ℝ)) XF.1 XF.1 =
        σ.integral N fun i y => FC (c i) N y * LFC (c i) N y :=
  fun XF hXF => (σ.hessF_testField hn (finrank_E_eq hE) hS hN hH0 XF.2
    (speedFn_XFExt hN hXF)).2

end HPerimeterData

/-- **CKL-RIG Theorem 1.1 with CKL-RIG Proposition 4.6 discharged** (`C²` hypersurfaces; historical name). Let
`n ≥ 2` and let `S = Σ` be a compact atlas hypersurface (charts `C²`) with `C¹` unit normal `N`, bounding a domain of positive volume, volume-preserving stable for the
chart functionals (`VPStable`), with `H₀ ≡ 2n` on `Σ_reg`. If CKL-RIG Theorem 4.1 Step 2 holds, i.e.
`∫_Σ F LF dσ_H = −𝓔 − ∫_Σ |∇^H_Σ u|² dσ_H − 2n P₀(Σ)` (`LF = −cos²u q − 2|∇^H_Σ u|²`, CKL-RIG Proposition 3.3),
then `Σ` is a left translate of the unit Pansu surface, with `N` its outward normal. -/
theorem C2_rigidity_C3_step2 (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S) {ι : Type*}
    (c : ι → C2Chart E S) {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N)
    (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq hE)) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq hE)) N id)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)))
    (step2 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)) →
      (σ.integral N fun i y => FC (c i) N y * LFC (c i) N y) =
        -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N) :
    ∃ a : Heis V, S = modelSet a ∧ ∀ p ∈ S, IsOutwardNormalAt a p (N p) :=
  C2_rigidity_C3 hn hE hS c hN σ hst h0 hH0 _ (σ.hess_XF_eq hn hE hS hN hH0) step2

/-- Non-vacuity of CKL-RIG Proposition 4.6 (`hessF_testField`): on `𝒮_a ⊂ ℍ²` with its outward normal all
hypotheses hold (`HPerimeterData` exists, `H₀ ≡ 2n`, and the test field has a
`C¹` extension with speed `F(α)` on `𝒮_reg`). -/
example (a : Heis (EuclideanSpace ℂ (Fin 2))) :
    ∃ σ : HPerimeterData (modelSet a) (modelAtlas a),
    ∃ X : EuclideanSpace ℂ (Fin 2) × ℝ → EuclideanSpace ℂ (Fin 2) × ℝ, ContDiff ℝ 1 X ∧
      (∀ p ∈ modelSet a, (modelNormal a p).1 ≠ 0 →
        speedFn (modelNormal a) X p = FFn (modelNormal a) p) ∧
      σ.hessF (σ.cbasis rfl) (modelNormal a)
          (2 * (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℝ)) X X =
        σ.integral (modelNormal a) fun i y => FC (modelAtlas a i) (modelNormal a) y *
          LFC (modelAtlas a i) (modelNormal a) y := by
  obtain ⟨σ⟩ := modelAtlas_hPerimeterData a
  have hE : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) =
      2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) := by simp [finrank_real_of_complex]
  have hN := modelAtlas_isUnitNormal a
  obtain ⟨X, hX, hXS⟩ := exists_XF_extension hE (isCompact_modelSet a) (modelAtlas a)
    (fun p hp => σ.exists_chart hp) hN
  have hsp := speedFn_XFExt hN hXS
  exact ⟨σ, X, hX, hsp, (σ.hessF_testField (by simp) rfl (isCompact_modelSet a) hN
    (model_HZeroEq a) hX hsp).2⟩

end PansuC2
