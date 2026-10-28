/-
Milestone A, closing step: the fields `stab`, `stable`, `connected`, `mult`, `dV_Dil` of
`RigidityInputs` are derived from the concrete stability notion `VPStable` (chart functionals), with
`M` the space of `C¹` fields, `Hess = Hess_h` and `δV` the chart forms (`ChartForms.lean`).

The input **CKL-JS Proposition 2.7** (`FirstVariation`):
`δ𝓕_h[W] = ∫_Σ (H₀ − h) φ_W dσ_H` for `C¹` fields, an absolutely convergent integral, is stated here and
proved in `FirstVariation.lean` (`HPerimeterData.firstVariation`; `C2_rigidity_of_VPStable'` uses it). It
identifies the multiplier of CKL-RIG Lemma 3.1 with the constant value `2n` of `H₀` (field `mult`).
The fields `dV_XF` (`δV[X_F] = I_F`, a Stokes argument), `hess_XF`, `step2`, `flux` and the
finiteness fields remain hypotheses.
-/
module

public import PansuC2.ChartStationary
public import PansuC2.NormalData

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-- The normalized normal speed `φ_W = g₁(W, N)/|N_H|` of a field `W` at the chart point `φ(y)`
(φ_W = ⟨W,N⟩/cos u: `φ_W = ⟨W_H, ν_H⟩ + αΘ(W)`; `0` at characteristic points). -/
def speedC (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (W : V × ℝ → V × ℝ) (y : E) : ℝ :=
  g1pair (Heis.ofProd (ch.φ y)) (N (ch.φ y)) (W (ch.φ y)) / ‖(N (ch.φ y)).1‖

omit [FiniteDimensional ℂ V] in
/-- Sanity check against φ_W = ⟨W,N⟩/cos u: at a noncharacteristic point,
`φ_W = ⟨W_H, ν_H⟩ + tan(u) Θ(W)`. -/
lemma speedC_eq (ch : C2Chart E S) {N : V × ℝ → V × ℝ} (W : V × ℝ → V × ℝ) {y : E}
    (hN : ‖(N (ch.φ y)).1‖ ^ 2 + (N (ch.φ y)).2 ^ 2 = 1) (h0 : (N (ch.φ y)).1 ≠ 0) :
    speedC ch N W y = rip (W (ch.φ y)).1 (nuOf (N (ch.φ y))) +
      Real.tan (tiltOf (N (ch.φ y))) * Θ (Heis.ofProd (ch.φ y)) (W (ch.φ y)) := by
  have := speed_formula hN h0 ((W (ch.φ y)).1, Θ (Heis.ofProd (ch.φ y)) (W (ch.φ y)))
  rw [cos_tiltOf hN] at this
  exact this

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c)
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) (N : V × ℝ → V × ℝ)

/-- **CKL-JS Proposition 2.7** (as a statement): for every `C¹` field `W` and every `h`,
`δ𝓕_h[W] = δP₀[W] − h δV[W] = ∫_Σ (H₀ − h) φ_W dσ_H`, and the integral converges absolutely.
Proved in `FirstVariation.lean` (`HPerimeterData.firstVariation`, `n ≥ 2`, `σ.cbasis`, `IsUnitNormal`). -/
def FirstVariation : Prop :=
  ∀ W : V × ℝ → V × ℝ, ContDiff ℝ 1 W → ∀ h : ℝ,
    σ.Integrable N (fun i y => (H0C (c i) N y - h) * speedC (c i) N W y) ∧
      σ.deltaP b W - h * σ.deltaV b N W =
        σ.integral N fun i y => (H0C (c i) N y - h) * speedC (c i) N W y

variable {σ b N}

omit [FiniteDimensional ℝ E] in
/-- the Hessian at a stationary boundary, first claim, from CKL-JS Proposition 2.7: if `H₀ ≡ h` on `Σ_reg`, then
`δ𝓕_h = 0`, i.e. `δP₀[W] = h δV[W]` for every `C¹` field `W`. -/
theorem FirstVariation.deltaP_eq (hFV : σ.FirstVariation b N) {h : ℝ} (hH : HZeroEq c N h)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) : σ.deltaP b W = h * σ.deltaV b N W := by
  have h1 := (hFV W hW h).2
  have h2 : (σ.integral N fun i y => (H0C (c i) N y - h) * speedC (c i) N W y) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    refine (setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_).trans
      (integral_zero _ _)
    by_cases h0 : (N ((c i).φ y)).1 = 0
    · simp [weight_eq_zero h0]
    · simp [hH i y hy h0]
  linarith

/-- **CKL-RIG Lemma 3.1, "if" direction, in its `H₀` form** (given CKL-JS Proposition 2.7): if `H₀ ≡ h` on
`Σ_reg` for a constant `h`, then `Σ` is volume-preserving stationary and `h` is the value of CKL-RIG Lemma 3.1. -/
theorem vpStationary_of_HZeroEq (hn : 2 ≤ Module.finrank ℂ V) (hS : IsCompact S)
    (hN : IsUnitNormal S c N) (h0 : 0 < σ.Vc b N id) (hFV : σ.FirstVariation b N) {h : ℝ}
    (hH : HZeroEq c N h) : σ.VPStationary b N ∧ h = σ.hStat b N := by
  have hV : 0 < Module.finrank ℂ V := by omega
  have hmult : h = σ.hStat b N :=
    mult_eq_hStat hV hN h0 (hFV.deltaP_eq hH contDiff_DilC)
  refine ⟨(vpStationary_iff hn hS hN h0).mpr fun W hW => ?_, hmult⟩
  rw [← hmult]
  exact hFV.deltaP_eq hH hW

/-- **CKL-RIG Lemma 3.1, "only if" direction, up to the last step** (given CKL-JS Proposition 2.7): at a
volume-preserving stationary boundary, `∫_Σ (H₀ − h) φ_W dσ_H = 0` for every `C¹` field `W`, `h` of
CKL-RIG Lemma 3.1. (The source concludes `H₀ ≡ h` on `Σ_reg` by testing with fields supported in `Σ_reg`; that
last step needs the continuity of `H₀` on `Σ_reg` and is not formalized.) -/
theorem VPStationary.integral_H0_speed_eq_zero (hst : σ.VPStationary b N)
    (hn : 2 ≤ Module.finrank ℂ V) (hS : IsCompact S) (hN : IsUnitNormal S c N)
    (h0 : 0 < σ.Vc b N id) (hFV : σ.FirstVariation b N) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) :
    (σ.integral N fun i y => (H0C (c i) N y - σ.hStat b N) * speedC (c i) N W y) = 0 := by
  rw [← (hFV W hW _).2, (vpStationary_iff hn hS hN h0).mp hst W hW, sub_self]

end HPerimeterData

/-! ### `RigidityInputs` from `VPStable` -/

lemma finrank_E_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) : Module.finrank ℝ E = 𝔪 := by
  rw [hE, finrank_real_of_complex]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}

/-- **The inputs of `C2_rigidity` from volume-preserving stability** With `M` the space of
`C¹` fields and `Hess = Hess_h`, `δV`, `Dil` the concrete chart forms in the charts of `σ`
(basis `b = σ.cbasis`), the fields
* `stab` (CKL-RIG Proposition 3.2: `Hess_h(Dil,·) = −hδV`, `δV[Dil] > 0`), `stable` (CKL-RIG Lemma 3.1,
  extended to `C¹` fields), `connected` (CKL-RIG Proposition 3.2) follow from `VPStable` alone;
* `mult` (`h = 2n`) and `dV_Dil` (CKL-RIG Lemma 3.1) follow from `VPStable`, `H₀ ≡ 2n` on `Σ_reg` and
  CKL-JS Proposition 2.7 (`FirstVariation`).
The test field `XF` (a `C¹` field), `δV[X_F] = I_F` (`dV_XF`), `Hess_{2n}(X_F,X_F) = ∫F·LF`
(`hess_XF`), `step2`, `flux` and the finiteness fields are hypotheses. -/
def RigidityInputs.ofVPStable (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S) {c : ι → C2Chart E S}
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq hE)) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq hE)) N id)
    (hFV : σ.FirstVariation (σ.cbasis (finrank_E_eq hE)) N)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)))
    (XF : c1Fields V) (dV_XF : σ.deltaV (σ.cbasis (finrank_E_eq hE)) N XF.1 = σ.IF N)
    (IFLF : ℝ)
    (hess_XF : σ.hessF (σ.cbasis (finrank_E_eq hE)) N (2 * (Module.finrank ℂ V : ℝ)) XF.1 XF.1 = IFLF)
    (step2 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)) →
      IFLF = -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N)
    (flux : 2 * (Module.finrank ℂ V : ℝ) * σ.IF N =
      (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N - σ.beta N)
    (int_one : σ.Integrable N fun _ _ => 1)
    (int_F : σ.Integrable N fun i y => FC (c i) N y)
    (int_beta : σ.Integrable N fun i y => ZuC (c i) N y + 1)
    (int_energy : σ.Integrable N fun i y => centreEnergyC (c i) N y)
    (int_Eu : σ.Integrable N fun i y => EuSqC (c i) N y) :
    RigidityInputs (c1Fields V) c N σ :=
  have hstat := hst.vpStationary
  have hmult : 2 * (Module.finrank ℂ V : ℝ) = σ.hStat (σ.cbasis (finrank_E_eq hE)) N :=
    (σ.vpStationary_of_HZeroEq hn hS hN h0 hFV hH0).2
  { stab := σ.stabData hn hS hN h0 hstat
    XF := XF
    connected := HPerimeterData.VPStable.isConnected σ hst hn hE hS hN h0
    stable := fun W hW => hst.hessF_nonneg hn hS hN h0 W.2 hW
    mult := hmult.symm
    dV_Dil := by
      show σ.deltaV (σ.cbasis (finrank_E_eq hE)) N DilC = _
      have hm : (𝔪 : ℝ) = 2 * (Module.finrank ℂ V : ℝ) := by
        rw [finrank_real_of_complex]; push_cast; ring
      have hn0 : (0 : ℝ) < Module.finrank ℂ V := by exact_mod_cast (show 0 < _ by omega)
      rw [σ.deltaV_DilC _ hN, ← σ.Pc_id (finrank_E_eq hE) hN]
      rw [HPerimeterData.hStat, hm] at hmult
      have hV0 := h0.ne'
      field_simp at hmult ⊢
      rw [hm]
      linarith
    dV_XF := dV_XF
    IFLF := IFLF
    hess_XF := by
      show σ.hessF _ N (σ.hStat _ N) XF.1 XF.1 = IFLF
      rw [← hmult]; exact hess_XF
    step2 := step2
    flux := flux
    int_one := int_one
    int_F := int_F
    int_beta := int_beta
    int_energy := int_energy
    int_Eu := int_Eu }

/-- **CKL-RIG Theorem 1.1 with genuine volume-preserving stability** (given
CKL-JS Proposition 2.7): `n ≥ 2`, `Σ` a compact `C²` atlas hypersurface with `C¹` unit normal bounding
`|Ω| = V_c(Id) > 0`, volume-preserving stable (`VPStable`), `H₀ ≡ 2n` on `Σ_reg`; with
CKL-JS Proposition 2.7 and the remaining inputs (`X_F`, `δV[X_F] = I_F`, `Hess(X_F,X_F) = ∫F·LF`, Step 2,
CKL-RIG Proposition 4.4, finiteness), `Σ` is a left translate `𝒮_a` of the Pansu sphere, with outward normal. -/
theorem C2_rigidity_of_VPStable (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S) (c : ι → C2Chart E S)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq hE)) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq hE)) N id)
    (hFV : σ.FirstVariation (σ.cbasis (finrank_E_eq hE)) N)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)))
    (XF : c1Fields V) (dV_XF : σ.deltaV (σ.cbasis (finrank_E_eq hE)) N XF.1 = σ.IF N)
    (IFLF : ℝ)
    (hess_XF : σ.hessF (σ.cbasis (finrank_E_eq hE)) N (2 * (Module.finrank ℂ V : ℝ)) XF.1 XF.1 = IFLF)
    (step2 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)) →
      IFLF = -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N)
    (flux : 2 * (Module.finrank ℂ V : ℝ) * σ.IF N =
      (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N - σ.beta N)
    (int_one : σ.Integrable N fun _ _ => 1)
    (int_F : σ.Integrable N fun i y => FC (c i) N y)
    (int_beta : σ.Integrable N fun i y => ZuC (c i) N y + 1)
    (int_energy : σ.Integrable N fun i y => centreEnergyC (c i) N y)
    (int_Eu : σ.Integrable N fun i y => EuSqC (c i) N y) :
    ∃ a : Heis V, S = modelSet a ∧ ∀ p ∈ S, IsOutwardNormalAt a p (N p) :=
  C2_rigidity hn hE hS c hN σ hH0
    (RigidityInputs.ofVPStable hn hE hS hN σ hst h0 hFV hH0 XF dV_XF IFLF hess_XF step2 flux
      int_one int_F int_beta int_energy int_Eu)

end PansuC2
