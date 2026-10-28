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

omit [FiniteDimensional ℂ V] in
/-- `Dil` is the velocity of the dilations `r ↦ δ_r` at `r = 1`. -/
lemma hasDerivAt_dilL_one (p : V × ℝ) : HasDerivAt (fun r : ℝ => dilL r p) (DilC p) 1 := by
  simp only [dilL_apply, DilC]
  refine HasDerivAt.prodMk ?_ ?_
  · simpa using (hasDerivAt_id (1 : ℝ)).smul_const p.1
  · simpa using ((hasDerivAt_pow 2 (1 : ℝ)).mul_const p.2)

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

/-- The affine second variation of `𝓕_h = P₀ − hV` for smooth fields,
`∂_r ∂_s|₀ 𝓕_h((Id + rU + sW)Ω)` in chart form ((V2): `Hess_h` equals it for smooth fields). -/
def affHess (h : ℝ) (U W : V × ℝ → V × ℝ) : ℝ :=
  deriv (fun r => deriv (fun s => σ.Pc b (affFam2 U W r s) - h * σ.Vc b N (affFam2 U W r s)) 0) 0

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

/-- `Ψ₀ = Id` (when `V_c(Id) ≠ 0`). -/
lemma vpFamily_zero {U : V × ℝ → V × ℝ} (hV : σ.Vc b N id ≠ 0) : σ.vpFamily b N U 0 = id := by
  funext p
  simp [vpFamily, volCorr, div_self hV]

lemma volCorr_nonneg {U : V × ℝ → V × ℝ} {s : ℝ} (h0 : 0 < σ.Vc b N id)
    (hs : 0 < σ.Vc b N (affFam U s)) : 0 ≤ σ.volCorr b N U s :=
  Real.rpow_nonneg (div_pos h0 hs).le _

/-- The family preserves the chart volume exactly: `V_c(Ψ_s) = V_c(Id)`. -/
theorem Vc_vpFamily {U : V × ℝ → V × ℝ} (hU : Differentiable ℝ U) {s : ℝ}
    (h0 : 0 < σ.Vc b N id) (hs : 0 < σ.Vc b N (affFam U s)) :
    σ.Vc b N (σ.vpFamily b N U s) = σ.Vc b N id := by
  rw [vpFamily, σ.Vc_dil b N (differentiable_affFam hU s), volCorr, ← Real.rpow_natCast,
    ← Real.rpow_mul (div_pos h0 hs).le]
  have : 1 / ((𝔪 : ℝ) + 2) * ((𝔪 + 2 : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [this, Real.rpow_one, div_mul_cancel₀ _ hs.ne']

/-- Along the family, `P_c(Ψ_s) = λ(s)^{2n+1} P_c(Id + sU)`. -/
theorem Pc_vpFamily {U : V × ℝ → V × ℝ} (hU : Differentiable ℝ U) {s : ℝ}
    (h0 : 0 < σ.Vc b N id) (hs : 0 < σ.Vc b N (affFam U s)) :
    σ.Pc b (σ.vpFamily b N U s) = σ.volCorr b N U s ^ (𝔪 + 1) * σ.Pc b (affFam U s) :=
  σ.Pc_dil b (differentiable_affFam hU s) (σ.volCorr_nonneg b N h0 hs)

/-- The velocity of the family at `s = 0` is `U + λ'(0) Dil`, `λ'(0) = −δV[U]/((2n+2) V_c(Id))`;
in particular it is `U` when `δV[U] = 0` (proof of CKL-RIG Lemma 3.1). Stated given the derivative
`d` of `s ↦ V_c(Id + sU)` at `0` (its existence is part of (V1)). -/
theorem hasDerivAt_vpFamily {U : V × ℝ → V × ℝ} {d : ℝ} (h0 : 0 < σ.Vc b N id)
    (hd : HasDerivAt (fun s => σ.Vc b N (affFam U s)) d 0) (p : V × ℝ) :
    HasDerivAt (fun s => σ.vpFamily b N U s p)
      (U p + (-(d / (((𝔪 : ℝ) + 2) * σ.Vc b N id))) • DilC p) 0 := by
  set V0 := σ.Vc b N id
  set k : ℝ := 1 / ((𝔪 : ℝ) + 2)
  have hV0 : σ.Vc b N (affFam U 0) = V0 := by rw [affFam_zero]
  -- `λ(s) = (V0 / V(s))^k` has derivative `−k d / V0` at `0`
  have hq : HasDerivAt (fun s => V0 / σ.Vc b N (affFam U s)) (-(V0 * d) / V0 ^ 2) 0 := by
    have := (hd.inv (by rw [hV0]; exact h0.ne')).const_mul V0
    have e : (fun s => V0 / σ.Vc b N (affFam U s)) =
        fun y => V0 * (fun s => σ.Vc b N (affFam U s))⁻¹ y := by
      funext s; simp [div_eq_mul_inv]
    rw [e]
    exact this.congr_deriv (by rw [hV0]; field_simp)
  have hq0 : V0 / σ.Vc b N (affFam U 0) = 1 := by rw [hV0, div_self h0.ne']
  have hlam : HasDerivAt (σ.volCorr b N U) (k * (-(V0 * d) / V0 ^ 2)) 0 := by
    show HasDerivAt (fun s => (V0 / σ.Vc b N (affFam U s)) ^ k) _ 0
    have := hq.rpow_const (p := k) (Or.inl (by rw [hq0]; norm_num))
    convert this using 1
    rw [hq0, Real.one_rpow]; ring
  have hlam0 : σ.volCorr b N U 0 = 1 := by
    show (V0 / σ.Vc b N (affFam U 0)) ^ k = 1
    rw [hq0, Real.one_rpow]
  have haff : HasDerivAt (fun s => affFam U s p) (U p) 0 := by
    simpa [affFam] using ((hasDerivAt_id (0 : ℝ)).smul_const (U p)).const_add p
  have h1 : HasDerivAt (fun s => σ.volCorr b N U s • (affFam U s p).1)
      (σ.volCorr b N U 0 • (U p).1 + (k * (-(V0 * d) / V0 ^ 2)) • (affFam U 0 p).1) 0 :=
    hlam.smul haff.fst
  have h2 : HasDerivAt (fun s => σ.volCorr b N U s ^ 2 * (affFam U s p).2)
      ((2 : ℕ) * σ.volCorr b N U 0 ^ (2 - 1) * (k * (-(V0 * d) / V0 ^ 2)) * (affFam U 0 p).2 +
        σ.volCorr b N U 0 ^ 2 * (U p).2) 0 :=
    (hlam.pow 2).mul haff.snd
  have hk : k * (-(V0 * d) / V0 ^ 2) = -(d / (((𝔪 : ℝ) + 2) * V0)) := by
    simp only [k]; field_simp
  have hΨ : (fun s => σ.vpFamily b N U s p) =
      fun s => (σ.volCorr b N U s • (affFam U s p).1, σ.volCorr b N U s ^ 2 * (affFam U s p).2) := by
    funext s; simp [vpFamily]
  rw [hΨ]
  convert h1.prodMk h2 using 1
  rw [hlam0, hk, affFam_zero]
  ext
  · simp [DilC, add_comm]
  · simp only [Prod.snd_add, Prod.smul_snd, DilC, smul_eq_mul, id_eq]
    push_cast; ring

/-- CKL-RIG Lemma 3.1, homogeneity input: along the dilation flow `δ_{e^τ}`,
`d/dτ|₀ P_c(δ_{e^τ}) = (2n+1) P_c(Id)`. -/
theorem hasDerivAt_Pc_dilFlow :
    HasDerivAt (fun τ : ℝ => σ.Pc b (dilL (Real.exp τ) ∘ id)) (((𝔪 : ℝ) + 1) * σ.Pc b id) 0 := by
  have h : (fun τ : ℝ => σ.Pc b (dilL (Real.exp τ) ∘ id)) =
      fun τ => Real.exp (((𝔪 : ℝ) + 1) * τ) * σ.Pc b id := by
    funext τ
    rw [σ.Pc_dil b differentiable_id (Real.exp_pos τ).le, ← Real.exp_nat_mul]
    push_cast; ring_nf
  rw [h]
  have := ((hasDerivAt_id (0 : ℝ)).const_mul ((𝔪 : ℝ) + 1)).exp.mul_const (σ.Pc b id)
  simpa using this

/-- CKL-RIG Lemma 3.1, homogeneity input: `d/dτ|₀ V_c(δ_{e^τ}) = (2n+2) V_c(Id)`. -/
theorem hasDerivAt_Vc_dilFlow :
    HasDerivAt (fun τ : ℝ => σ.Vc b N (dilL (Real.exp τ) ∘ id)) (((𝔪 : ℝ) + 2) * σ.Vc b N id) 0 := by
  have h : (fun τ : ℝ => σ.Vc b N (dilL (Real.exp τ) ∘ id)) =
      fun τ => Real.exp (((𝔪 : ℝ) + 2) * τ) * σ.Vc b N id := by
    funext τ
    rw [σ.Vc_dil b N differentiable_id, ← Real.exp_nat_mul]
    push_cast; ring_nf
  rw [h]
  have := ((hasDerivAt_id (0 : ℝ)).const_mul ((𝔪 : ℝ) + 2)).exp.mul_const (σ.Vc b N id)
  simpa using this

end HPerimeterData

end PansuC2
