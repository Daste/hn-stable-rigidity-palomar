/-
CKL-RIG Theorem 1.1 (`C²` hypersurfaces) with the input `hess_XF` (CKL-RIG Proposition 4.6)
discharged: `C2_rigidity_C3_step2` has `step2` (CKL-RIG Theorem 4.1 Step 2,
`∫ F LF = −𝓔 − ∫|∇u|² − 2n P₀`) as its only remaining analytic hypothesis (discharged in `Step2.lean`;
final form `C2_rigidity_final`).
-/
module

public import PansuC2.HessianXF
public import PansuC2.ModelSanity
public import PansuC2.WeakCalculus

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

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

end PansuC2
