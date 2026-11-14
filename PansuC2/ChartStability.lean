/-
Volume-preserving stability in chart form (definition before CKL-RIG Lemma 3.1), without Hausdorff
measure: the perimeter and the volume of the deformed domains `Ψ_s Ω` are the chart functionals
`P_c(Ψ_s)`, `V_c(Ψ_s)` of `ChartFunctionals.lean`.

Families. For a smooth compactly supported field `U` on `V × ℝ` the affine family `Id + sU` is
corrected by a dilation so as to preserve volume exactly (proof of CKL-RIG Lemma 3.1):
`Ψ_s = δ_{λ(s)} ∘ (Id + sU)`, `λ(s) = (V_c(Id)/V_c(Id + sU))^{1/(2n+2)}` (`vpFamily`).
`VPStable`: for every such `U` with `δV[U] = 0`, `d/ds|₀ P_c(Ψ_s) = 0` and `d²/ds²|₀ P_c(Ψ_s) ≥ 0`.
-/
module

public import PansuC2.ChartFunctionals

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

/-- The affine family `Id + sU`. -/
def affFam (U : V × ℝ → V × ℝ) (s : ℝ) : V × ℝ → V × ℝ := fun p => p + s • U p

omit [FiniteDimensional ℂ V] in
@[simp] lemma affFam_zero (U : V × ℝ → V × ℝ) : affFam U 0 = id := by
  funext p; simp [affFam]

omit [FiniteDimensional ℂ V] in
lemma differentiable_affFam {U : V × ℝ → V × ℝ} (hU : Differentiable ℝ U) (s : ℝ) :
    Differentiable ℝ (affFam U s) :=
  differentiable_id.add (hU.const_smul s)

/-- The dilation field `Dil = ∂_τ|₀ δ_{e^τ}`, in coordinates `(z, 2t)` (the dilation field D). -/
def DilC (p : V × ℝ) : V × ℝ := (p.1, 2 * p.2)

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S}
  (σ : HPerimeterData S c) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) (N : V × ℝ → V × ℝ)

/-- First variation of volume `δV[U] = d/ds|₀ V_c(Id + sU)` (the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality) is its formula). -/
def deltaV (U : V × ℝ → V × ℝ) : ℝ := deriv (fun s => σ.Vc b N (affFam U s)) 0

/-- First variation of perimeter `δP₀[U] = d/ds|₀ P_c(Id + sU)`. -/
def deltaP (U : V × ℝ → V × ℝ) : ℝ := deriv (fun s => σ.Pc b (affFam U s)) 0

/-- The volume correction `λ(s) = (V_c(Id)/V_c(Id + sU))^{1/(2n+2)}` (proof of CKL-RIG Lemma 3.1). -/
def volCorr (U : V × ℝ → V × ℝ) (s : ℝ) : ℝ :=
  (σ.Vc b N id / σ.Vc b N (affFam U s)) ^ (1 / ((𝔪 : ℝ) + 2))

/-- The exactly volume-preserving family `Ψ_s = δ_{λ(s)} ∘ (Id + sU)` (proof of CKL-RIG Lemma 3.1). -/
def vpFamily (U : V × ℝ → V × ℝ) (s : ℝ) : V × ℝ → V × ℝ :=
  dilL (σ.volCorr b N U s) ∘ affFam U s

/-- The two-parameter affine family `Id + rU + sW`. -/
def affFam2 (U W : V × ℝ → V × ℝ) (r s : ℝ) : V × ℝ → V × ℝ := fun p => p + r • U p + s • W p

/-- **Volume-preserving stability** (before CKL-RIG Lemma 3.1), in chart form: for every smooth
compactly supported field `U` with `δV[U] = 0`, along the volume-preserving family
`Ψ_s = δ_{λ(s)} ∘ (Id + sU)` the perimeter is stationary, `d/ds|₀ P_c(Ψ_s) = 0`, and
`d²/ds²|₀ P_c(Ψ_s) ≥ 0`. The source asks this for *every* smooth volume-preserving family of
diffeomorphisms with `Ψ₀ = Id`; the families used here are such families (for small `|s|`), so the
source's notion implies this one (README). Derivatives are Mathlib's `deriv` (that they exist is (V1)). -/
def VPStable : Prop :=
  ∀ U : V × ℝ → V × ℝ, ContDiff ℝ ∞ U → HasCompactSupport U → σ.deltaV b N U = 0 →
    deriv (fun s => σ.Pc b (σ.vpFamily b N U s)) 0 = 0 ∧
      0 ≤ deriv (deriv fun s => σ.Pc b (σ.vpFamily b N U s)) 0

lemma volCorr_nonneg {U : V × ℝ → V × ℝ} {s : ℝ} (h0 : 0 < σ.Vc b N id)
    (hs : 0 < σ.Vc b N (affFam U s)) : 0 ≤ σ.volCorr b N U s :=
  Real.rpow_nonneg (div_pos h0 hs).le _

/-- Along the family, `P_c(Ψ_s) = λ(s)^{2n+1} P_c(Id + sU)`. -/
theorem Pc_vpFamily {U : V × ℝ → V × ℝ} (hU : Differentiable ℝ U) {s : ℝ}
    (h0 : 0 < σ.Vc b N id) (hs : 0 < σ.Vc b N (affFam U s)) :
    σ.Pc b (σ.vpFamily b N U s) = σ.volCorr b N U s ^ (𝔪 + 1) * σ.Pc b (affFam U s) :=
  σ.Pc_dil b (differentiable_affFam hU s) (σ.volCorr_nonneg b N h0 hs)

end HPerimeterData

end PansuC2
