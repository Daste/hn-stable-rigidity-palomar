/-
**The `C³` route**: the target statement of CKL-RIG Theorem 1.1
for hypersurfaces that are `C³` on their noncharacteristic part.

Regularity class. The charts are `C³` and the unit normal is `C²` along the charts *on `Σ_reg`*
(`IsC3Reg`). Requiring `C³` at the characteristic points as well would make the target vacuous: the model
`𝒮` itself is not `C³` at its poles (in the polar charts `t = ±g(|z|)` with
`g(r) = (arccos r + r√(1−r²))/2 = π/4 − r³/3 + O(r⁵)`, since `g'(r) = −r²/√(1−r²)`; `|z|³` is `C²` but not
`C³` at `z = 0`). All the places where the `C³` route needs third derivatives (the pointwise integration
by parts behind CKL-JS Proposition 2.9 and the Codazzi contraction behind CKL-RIG Lemma 4.2) are on compact
parts of `Σ_reg`, so `C³` on `Σ_reg` is what they use; `𝒮` is smooth on `𝒮_reg`.

Superseded by the `C²` route: `IsC3Reg` is no longer a hypothesis of any
theorem of the chain; the final results are `C2_rigidity_final` and `C2_rigidity_general`.
-/
module

public import PansuC2.NormalExtension
public import PansuC2.DivergenceLocal

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

variable {S : Set (V × ℝ)}

/-- The hypersurface is **`C³` on its noncharacteristic part**: every chart is `C³` and the unit normal
is `C²` along every chart on `{N_H ≠ 0}`. (The second condition follows from the first on `Σ_reg`, the
normal being determined by `Dφ` up to a locally constant sign; it is recorded separately.) -/
structure IsC3Reg {ι : Type*} (c : ι → C2Chart E S) (N : V × ℝ → V × ℝ) : Prop where
  chart : ∀ i, ContDiffOn ℝ 3 (c i).φ {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0}
  normal : ∀ i, ContDiffOn ℝ 2 (fun y => N ((c i).φ y)) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0}

variable [MeasurableSpace E] [BorelSpace E] {ι : Type*}

/-- **CKL-RIG Theorem 1.1, conditional on `hess_XF` and `step2`** (historical target of the `C³` route). Let
`n ≥ 2` and let `S = Σ` be a compact atlas hypersurface (charts `C²`) with `C¹` unit normal `N`, bounding a domain of positive volume, volume-preserving stable for the chart functionals
(`VPStable`), with `H₀ ≡ 2n` on `Σ_reg`. Then `Σ` is a left translate of the unit Pansu surface, with `N`
its outward normal.

Remaining hypotheses (discharged later): `hess_XF` (CKL-RIG Proposition 4.6, for every `C¹` field restricting
to `X_F` on `S`) and `step2` (CKL-RIG Theorem 4.1 Step 2). (Historical: this theorem used to carry the
unused regularity hypothesis `IsC3Reg`; on the `C²` route it is no longer needed
anywhere, so it was dropped.) The input `hess_XF` is
discharged in `RigidityC3XF.lean` (`HPerimeterData.hess_XF_eq`, with `IFLF = ∫_Σ F LF dσ_H`), giving
`C2_rigidity_C3_step2`, whose only remaining analytic hypothesis is `step2`; `step2` is discharged in
`Step2.lean` (`HPerimeterData.step2`), giving `C2_rigidity_C3_final` (`RigidityC3Final.lean`). -/
theorem C2_rigidity_C3 (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S) (c : ι → C2Chart E S)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq hE)) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq hE)) N id)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)))
    (IFLF : ℝ)
    (hess_XF : ∀ XF : c1Fields V, (∀ p ∈ S, XF.1 p = XFExt p (N p)) →
      σ.hessF (σ.cbasis (finrank_E_eq hE)) N (2 * (Module.finrank ℂ V : ℝ)) XF.1 XF.1 = IFLF)
    (step2 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)) →
      IFLF = -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N) :
    ∃ a : Heis V, S = modelSet a ∧ ∀ p ∈ S, IsOutwardNormalAt a p (N p) :=
  C2_rigidity_of_VPStable_B hn hE hS c hN σ hst h0 hH0 IFLF hess_XF step2

end PansuC2
