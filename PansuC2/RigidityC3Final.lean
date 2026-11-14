/-
**CKL-RIG Theorem 1.1, final form** (for `C²` hypersurfaces):
`C2_rigidity_C3_step2` with its last analytic hypothesis `step2` (CKL-RIG Theorem 4.1 Step 2)
discharged by `HPerimeterData.step2` (CKL-RIG Proposition 3.3 tested with `u cos²u ψ`, CKL-RIG Lemma 4.2 tested with
`ωψ`, the chart form of CKL-RIG (2.9), and CKL-RIG Lemma B.1 for `Y_ω + u∇^H_Σ u`).
-/
module

public import PansuC2.RigidityC3XF
public import PansuC2.RigidityStable
public import PansuC2.Step2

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

/-- **CKL-RIG Theorem 1.1, normalized form** (`C²` hypersurfaces; no analytic hypothesis left).
Let `n ≥ 2` and let `S = Σ` be a compact atlas hypersurface (charts `C²`) with `C¹` unit normal `N`,
bounding a domain of positive volume, volume-preserving stable for the chart functionals (`VPStable`), with
`H₀ ≡ 2n` on `Σ_reg` (the normalization of the normalization H₀ = 2n by a dilation). Then `Σ` is a left translate of the unit
Pansu surface `𝒮`, and `N` is its outward normal.

Deviations from the source (`Ω` bounded with `C²` boundary): the normalization `H₀ ≡ 2n` is a hypothesis
here (CKL-RIG Lemma 3.1 gives `H₀ ≡ h`, `VPStationary.hZeroEq`; the dilation to `h = 2n`, the normalization H₀ = 2n by a dilation,
and the unnormalized theorem are `C2_rigidity_general` in `Normalization.lean`); `Σ` is given by an atlas
with a partition of unity (`HPerimeterData`) and stability is stated for the chart functionals. -/
theorem C2_rigidity_final (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S) {ι : Type*}
    (c : ι → C2Chart E S) {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N)
    (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq hE)) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq hE)) N id)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ))) :
    ∃ a : Heis V, S = modelSet a ∧ ∀ p ∈ S, IsOutwardNormalAt a p (N p) :=
  C2_rigidity_C3_step2 hn hE hS c hN σ hst h0 hH0
    fun _ => σ.step2 hn (finrank_E_eq hE) hS hN hH0

end PansuC2
