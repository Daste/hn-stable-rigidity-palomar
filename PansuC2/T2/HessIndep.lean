/-
T2, step R4: **the chart forms `δV` and `Hess_h` do not depend on the atlas.**

For a bounded open `Ω` with a global `C²` defining function `ρ` and a smooth field `U`,
`Hess_h(U, U)` (chart form, `HPerimeterData.hessF` with the normal `unitN ρ`) and `δV[U]` are the
same for every atlas of `∂Ω` with a partition of unity and every basis: both are derivatives of
the ordinary functionals along `τ ↦ (Id + τU)Ω` (`Var.hasDerivAt_perimeterAlong`,
`Var.hasDerivAt_volumeAlong`, `HPerimeterData.hessF_self`).
-/
module

public import PansuC2.T1.GaussGreenAux
public import PansuC2.T2.Variation

@[expose] public section

open Filter Topology Set MeasureTheory Function
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

namespace Var

variable {n : ℕ}

/-- The affine family `Ψ_τ = Id + τU`. -/
def affVar (U : StableRigidity.Heis n → StableRigidity.Heis n) (τ : ℝ)
    (p : StableRigidity.Heis n) : StableRigidity.Heis n := p + τ • U p

lemma contDiff_affVar {U : StableRigidity.Heis n → StableRigidity.Heis n} (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (uncurry (affVar U)) :=
  contDiff_snd.add (contDiff_fst.smul (hU.comp contDiff_snd))

lemma affVar_zero (U : StableRigidity.Heis n → StableRigidity.Heis n) : affVar U 0 = id := by
  funext p; simp [affVar]

lemma vel_affVar (U : StableRigidity.Heis n → StableRigidity.Heis n) : vel (affVar U) = U := by
  funext p
  simp only [vel, affVar]
  exact ((((hasDerivAt_id (0 : ℝ)).smul_const (U p)).const_add p).deriv).trans (by simp)

lemma acc_affVar (U : StableRigidity.Heis n → StableRigidity.Heis n) : acc (affVar U) = 0 := by
  funext p
  simp only [acc, affVar, Pi.zero_apply]
  have : (fun τ : ℝ => deriv (fun τ' : ℝ => p + τ' • U p) τ) = fun _ => U p := by
    funext τ
    exact ((((hasDerivAt_id τ).smul_const (U p)).const_add p).deriv).trans (by simp)
  rw [this, deriv_const]

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)} {ι ι' : Type*} {c : ι → C2Chart E (frontier Ω)}
  {c' : ι' → C2Chart E' (frontier Ω)}

lemma deltaP_zero (σ : HPerimeterData (frontier Ω) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E) :
    σ.deltaP b 0 = 0 := by
  simp only [HPerimeterData.deltaP]
  have : (fun s => σ.Pc b (affFam (0 : StableRigidity.Heis n → StableRigidity.Heis n) s)) =
      fun _ => σ.Pc b id := by
    funext s; congr 1; funext p; simp [affFam]
  rw [this, deriv_const]

lemma deltaV_zero (σ : HPerimeterData (frontier Ω) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (N : StableRigidity.Heis n → StableRigidity.Heis n) :
    σ.deltaV b N 0 = 0 := by
  simp only [HPerimeterData.deltaV]
  have : (fun s => σ.Vc b N (affFam (0 : StableRigidity.Heis n → StableRigidity.Heis n) s)) =
      fun _ => σ.Vc b N id := by
    funext s; congr 1; funext p; simp [affFam]
  rw [this, deriv_const]

/-- `d²/ds²|₀ P_c(Id + sU)` is intrinsic: it is the second derivative of `P_H((Id + τU)Ω)`. -/
lemma deriv2_Pc_eq (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDefFun Ω ρ O) (σ : HPerimeterData (frontier Ω) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    {U : StableRigidity.Heis n → StableRigidity.Heis n} (hU : ContDiff ℝ ∞ U) :
    deriv (deriv fun s => σ.Pc b (affFam U s)) 0 =
      deriv (deriv (StableRigidity.perimeterAlong Ω (affVar U))) 0 := by
  obtain ⟨-, -, h⟩ := hasDerivAt_perimeterAlong hn hΩ hb hD σ b (contDiff_affVar hU)
    (affVar_zero U)
  rw [vel_affVar, acc_affVar, deltaP_zero, add_zero] at h
  exact h.deriv.symm

lemma deriv2_Vc_eq (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDefFun Ω ρ O) (σ : HPerimeterData (frontier Ω) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    {U : StableRigidity.Heis n → StableRigidity.Heis n} (hU : ContDiff ℝ ∞ U) :
    deriv (deriv fun s => σ.Vc b (unitN ρ) (affFam U s)) 0 =
      deriv (deriv fun τ => (volume (affVar U τ '' Ω)).toReal) 0 := by
  obtain ⟨-, -, h⟩ := hasDerivAt_volumeAlong hΩ hb hD σ b (contDiff_affVar hU) (affVar_zero U)
  rw [vel_affVar, acc_affVar, deltaV_zero, add_zero] at h
  exact h.deriv.symm

/-- **`δV[U]` does not depend on the atlas, the partition or the basis.** -/
theorem deltaV_indep (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hD : IsDefFun Ω ρ O)
    (σ : HPerimeterData (frontier Ω) c) (σ' : HPerimeterData (frontier Ω) c')
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (b' : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E')
    {U : StableRigidity.Heis n → StableRigidity.Heis n} (hU : ContDiff ℝ ∞ U) :
    σ.deltaV b (unitN ρ) U = σ'.deltaV b' (unitN ρ) U := by
  obtain ⟨-, h1, -⟩ := hasDerivAt_volumeAlong hΩ hb hD σ b (contDiff_affVar hU) (affVar_zero U)
  obtain ⟨-, h2, -⟩ := hasDerivAt_volumeAlong hΩ hb hD σ' b' (contDiff_affVar hU) (affVar_zero U)
  rw [vel_affVar] at h1 h2
  exact h1.unique h2

/-- **`Hess_h(U, U)` does not depend on the atlas, the partition or the basis** (smooth `U`). -/
theorem hessF_indep (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDefFun Ω ρ O) (σ : HPerimeterData (frontier Ω) c)
    (σ' : HPerimeterData (frontier Ω) c')
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (b' : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E')
    {U : StableRigidity.Heis n → StableRigidity.Heis n} (hU : ContDiff ℝ ∞ U) (h : ℝ) :
    σ.hessF b (unitN ρ) h U U = σ'.hessF b' (unitN ρ) h U U := by
  have hn' : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by rw [finrank_complex]; exact hn
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by simp)
  rw [σ.hessF_self hn' (isUnitNormal_unitN hD c) h hU2,
    σ'.hessF_self hn' (isUnitNormal_unitN hD c') h hU2,
    deriv2_Pc_eq hn hΩ hb hD σ b hU, deriv2_Pc_eq hn hΩ hb hD σ' b' hU,
    deriv2_Vc_eq hΩ hb hD σ b hU, deriv2_Vc_eq hΩ hb hD σ' b' hU]

end Var

end PansuC2
