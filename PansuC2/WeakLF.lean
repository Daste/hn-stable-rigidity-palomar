/-
**CKL-RIG Proposition 3.3 weakly** and the integrability of `F·LF` (CKL-RIG Proposition 4.6,
"Integrability").

* `FFn N = F(α)`, `F(α) = 1 + α arctan α` (`= 1 + u tan u` on `Σ_reg`, `FFn_comp`), and the chart-wise
  `LF = −cos²u q − 2|∇^H_Σ u|²` (`LFC`, the right side of CKL-RIG Proposition 3.3).
* `jacDens_F_sub` (pointwise): `⟨∇F,∇ψ⟩ − qFψ − (⟨∇α, ∇(F₁ψ)⟩ − qαF₁ψ) = LF ψ` on `Σ_reg`,
  `F₁ = F'(α)` (the computation of the proof of CKL-RIG Proposition 3.3: `∇F = F₁∇α`, `αF₁ − F = −cos²u`,
  `F₂|∇α|² = 2|∇u|²`).
* `jacobiForm_FFn` (**CKL-RIG Proposition 3.3 weakly**, `H₀ ≡ h`, `n ≥ 2`): `𝒥(F, ψ) = ∫ LF ψ dσ_H` for
  every `ψ ∈ C¹_c(Σ_reg)`, from CKL-RIG Proposition 3.3 (`𝒥(α, F₁ψ) = 0`).
* `integrable_FLF`: `F·LF ∈ L¹(σ_H)` (every `C²` atlas hypersurface with `C¹` normal, `n ≥ 1`):
  `|N_H| F = |N_H| + u N_T` is bounded and `LF` is bounded on compact parts of charts
  (`cos²u |𝔖|² ≤ C` by `|N_H| |Dν_H| ≤ |DN_H|`, `cos²u Zα = Zu`, `|∇u| ≤ 2|DN|`).
-/
module

public import PansuC2.ChartPartition
public import PansuC2.FluxIdentity
public import PansuC2.PairingShape
public import PansuC2.TranslationC3
public import PansuC2.WeakCalculus

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-- The test speed `F(α) = 1 + α arctan α` as a function on the ambient space (on `Σ_reg`,
`α = tan u` and `F = 1 + u tan u`). -/
def FFn (N : V × ℝ → V × ℝ) (p : V × ℝ) : ℝ := Fp (alphaFn N p)

/-- `F₁ = dF/dα` at `α`. -/
def dFFn (N : V × ℝ → V × ℝ) (p : V × ℝ) : ℝ := dFp (alphaFn N p)

/-- **The Jacobi operator applied to `F`**, `LF = −cos²u q − 2|∇^H_Σ u|²` (CKL-RIG Proposition 3.3), along a chart. -/
def LFC (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) : ℝ :=
  -(Real.cos (tiltC ch N y)) ^ 2 * qC ch N y - 2 * gradUSqC ch N y

lemma contDiff_Fp : ContDiff ℝ 1 Fp := by
  unfold Fp
  exact contDiff_const.add (contDiff_id.mul Real.contDiff_arctan)

lemma contDiff_dFp : ContDiff ℝ 1 dFp := by
  unfold dFp
  refine Real.contDiff_arctan.add (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2))
    fun x => by positivity)

lemma deriv_Fp (α : ℝ) : deriv Fp α = dFp α := (hasDerivAt_Fp α).deriv

lemma deriv_dFp (α : ℝ) : deriv dFp α = d2Fp α := (hasDerivAt_dFp α).deriv

section Pointwise

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma cos_tiltC_ne_zero (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : Real.cos (tiltC ch N y) ≠ 0 := by
  rw [cos_tiltC hN hy]; exact norm_ne_zero_iff.mpr hreg

lemma contDiffAt_alphaC (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ContDiffAt ℝ 1 (fun z => alphaFn N (ch.φ z)) y :=
  (Real.contDiffAt_tan.mpr (cos_tiltC_ne_zero hN hy hreg)).comp y (contDiffAt_tiltC hN hy hreg)

lemma FFn_comp (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    FFn N (ch.φ y) = FC ch N y := by
  rw [FFn, alphaFn, FC, Fp_tan (abs_tiltOf (hN.unit _ (ch.mapsTo hy)) hreg)]
  rfl

/-- `E α = sec²u · E u`. -/
lemma horDer_alphaFn (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    (X : V) : horDer ch (alphaFn N) y X =
      (1 / Real.cos (tiltC ch N y) ^ 2) * uDer ch N y (lift ch y X) := by
  have hc := cos_tiltC_ne_zero hN hy hreg
  have ht : HasFDerivAt (tiltC ch N) (fderiv ℝ (tiltC ch N) y) y :=
    ((contDiffAt_tiltC hN hy hreg).differentiableAt one_ne_zero).hasFDerivAt
  have h := (Real.hasDerivAt_tan hc).comp_hasFDerivAt y ht
  simp only [horDer]
  have e : (fun z => alphaFn N (ch.φ z)) = Real.tan ∘ tiltC ch N := rfl
  rw [e, h.fderiv]
  rfl

/-- `|∇α|² = sec⁴u |∇u|²`. -/
lemma gradPair_alphaFn_self (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    gradPair ch N (alphaFn N) (alphaFn N) y =
      (1 / Real.cos (tiltC ch N y) ^ 2) ^ 2 * gradUSqC ch N y := by
  simp only [gradPair, gradUSqC, frameSum, horDer_alphaFn hN hy hreg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- **The density identity behind CKL-RIG Proposition 3.3**: on `Σ_reg`,
`(⟨∇F,∇ψ⟩ − qFψ) − (⟨∇α,∇(F₁ψ)⟩ − qαF₁ψ) = LF ψ`. -/
theorem jacDens_F_sub {ι : Type*} {c : ι → C2Chart E S} (hN : IsUnitNormal S c N) {i : ι}
    {y : E} (hy : y ∈ (c i).U) (hreg : (N ((c i).φ y)).1 ≠ 0) {ψ : V × ℝ → ℝ}
    (hψ : DifferentiableAt ℝ (fun z => ψ ((c i).φ z)) y) :
    jacDens c N (FFn N) ψ i y - jacDens c N (alphaFn N) (fun p => dFFn N p * ψ p) i y =
      LFC (c i) N y * ψ ((c i).φ y) := by
  have hN' := hN.chart i
  have hα : DifferentiableAt ℝ (fun z => alphaFn N ((c i).φ z)) y :=
    (contDiffAt_alphaC hN' hy hreg).differentiableAt one_ne_zero
  have hdF : DifferentiableAt ℝ (fun z => dFFn N ((c i).φ z)) y :=
    ((contDiff_dFp.differentiable one_ne_zero) _).comp y hα
  have h1 : gradPair (c i) N (FFn N) ψ y =
      dFp (alphaFn N ((c i).φ y)) * gradPair (c i) N (alphaFn N) ψ y := by
    rw [show FFn N = fun p => Fp (alphaFn N p) from rfl,
      gradPair_comp_left ((contDiff_Fp.differentiable one_ne_zero) _) hα, deriv_Fp]
  have h2 : gradPair (c i) N (alphaFn N) (fun p => dFFn N p * ψ p) y =
      dFFn N ((c i).φ y) * gradPair (c i) N (alphaFn N) ψ y +
        ψ ((c i).φ y) * (d2Fp (alphaFn N ((c i).φ y)) *
          gradPair (c i) N (alphaFn N) (alphaFn N) y) := by
    rw [gradPair_comm, gradPair_mul_left hdF hψ, gradPair_comm (alphaFn N) ψ,
      show dFFn N = fun p => dFp (alphaFn N p) from rfl,
      gradPair_comp_left ((contDiff_dFp.differentiable one_ne_zero) _) hα, deriv_dFp]
  have hc := cos_tiltC_ne_zero hN' hy hreg
  have hαt : alphaFn N ((c i).φ y) = Real.tan (tiltC (c i) N y) := rfl
  have hsec : 1 + Real.tan (tiltC (c i) N y) ^ 2 = 1 / Real.cos (tiltC (c i) N y) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    rw [add_comm, Real.sin_sq_add_cos_sq]
  have hj1 : jacDens c N (FFn N) ψ i y = gradPair (c i) N (FFn N) ψ y -
      qC (c i) N y * FFn N ((c i).φ y) * ψ ((c i).φ y) := rfl
  have hj2 : jacDens c N (alphaFn N) (fun p => dFFn N p * ψ p) i y =
      gradPair (c i) N (alphaFn N) (fun p => dFFn N p * ψ p) y -
        qC (c i) N y * alphaFn N ((c i).φ y) * (dFFn N ((c i).φ y) * ψ ((c i).φ y)) := rfl
  rw [hj1, hj2, h1, h2, gradPair_alphaFn_self hN' hy hreg, ← hsec]
  have hcos : Real.cos (tiltC (c i) N y) ^ 2 = 1 / (1 + Real.tan (tiltC (c i) N y) ^ 2) := by
    rw [hsec]; field_simp
  simp only [LFC, FFn, dFFn, hαt, Fp, dFp, d2Fp, hcos]
  set t := Real.tan (tiltC (c i) N y)
  have ht : 0 < 1 + t ^ 2 := by positivity
  field_simp
  ring

end Pointwise

/-! ### Regularity of `F`, `F₁`, test functions -/

section Reg

variable [FiniteDimensional ℝ E] {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}

lemma isRegC1_alphaFn (hN : IsUnitNormal S c N) : IsRegC1 c N (alphaFn N) := fun i y hy =>
  (contDiffAt_alphaC (hN.chart i) hy.1 hy.2).contDiffWithinAt

lemma isRegC1_comp_alphaFn (hN : IsUnitNormal S c N) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    IsRegC1 c N (fun p => G (alphaFn N p)) := fun i y hy =>
  (hG.contDiffAt.comp y (contDiffAt_alphaC (hN.chart i) hy.1 hy.2)).contDiffWithinAt

lemma isRegC1_FFn (hN : IsUnitNormal S c N) : IsRegC1 c N (FFn N) :=
  isRegC1_comp_alphaFn hN contDiff_Fp

/-- `f ψ` is a test function if `f ∈ C¹(Σ_reg)` and `ψ ∈ C¹_c(Σ_reg)`. -/
lemma IsRegTest.mul_left (hN : IsUnitNormal S c N) {f ψ : V × ℝ → ℝ} (hf : IsRegC1 c N f)
    (hψ : IsRegTest c N ψ) : IsRegTest c N (fun p => f p * ψ p) := by
  obtain ⟨τ, hτ, hψ0⟩ := hψ.2
  obtain ⟨τ₀, hτ₀, hψz⟩ := hψ.eventually_zero hN
  refine ⟨fun i y hy => ?_, τ, hτ, fun p hp hle => by simp [hψ0 p hp hle]⟩
  by_cases hlt : ‖(N ((c i).φ y)).1‖ < τ₀
  · refine (contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hψz i y hy hlt] with z hz
    rw [show ψ ((c i).φ z) = 0 from hz, mul_zero]
  · have hreg : (N ((c i).φ y)).1 ≠ 0 := by
      intro h0; apply hlt; rw [h0, norm_zero]; exact hτ₀
    have h1 : ContDiffAt ℝ 1 (fun z => f ((c i).φ z)) y :=
      (hf i).contDiffAt ((isOpen_reg (hN.chart i)).mem_nhds ⟨hy, hreg⟩)
    have h2 : ContDiffAt ℝ 1 (fun z => ψ ((c i).φ z)) y :=
      (hψ.1 i).contDiffAt ((c i).isOpen.mem_nhds hy)
    exact (h1.mul h2).contDiffWithinAt

end Reg

/-! ### CKL-RIG Proposition 3.3, weakly -/

namespace HPerimeterData

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- **CKL-RIG Proposition 3.3, weakly** (`C²` hypersurfaces, `n ≥ 2`): if `H₀ ≡ h` on `Σ_reg`, then
`𝒥(F, ψ) = ∫ LF ψ dσ_H` for every `ψ ∈ C¹_c(Σ_reg)`, with `LF = −cos²u q − 2|∇^H_Σ u|²`. -/
theorem jacobiForm_FFn (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S) (hN : IsUnitNormal S c N)
    {h : ℝ} (hH : HZeroEq c N h) {ψ : V × ℝ → ℝ} (hψ : IsRegTest c N ψ) :
    σ.jacobiForm N (FFn N) ψ = σ.integral N fun i y => LFC (c i) N y * ψ ((c i).φ y) := by
  have hV : 0 < Module.finrank ℂ V := by omega
  have hψ' : IsRegTest c N (fun p => dFFn N p * ψ p) :=
    hψ.mul_left hN (isRegC1_comp_alphaFn hN contDiff_dFp)
  have h0 := σ.jacobiForm_alpha_eq_zero_C3 hn hE hS hN hH hψ'
  have i1 := σ.integrable_jacDens hV hE hN (isRegC1_FFn hN) hψ
  have i2 := σ.integrable_jacDens hV hE hN (isRegC1_alphaFn hN) hψ'
  have hlin := σ.integral_lincomb (N := N) (k := fun i y => LFC (c i) N y * ψ ((c i).φ y))
    1 (-1) 0 i1 i2 i1 fun i _ y hy hreg => by
      have := jacDens_F_sub hN hy hreg (((hψ.1 i).contDiffAt
        ((c i).isOpen.mem_nhds hy)).differentiableAt one_ne_zero)
      linarith
  rw [hlin]
  simp only [jacobiForm] at h0 ⊢
  rw [h0]
  ring

end HPerimeterData

/-! ### Bounds near `Σ_char` and the integrability of `F·LF` -/

section Bounds

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- `|N_H| |Dν_H[v]| ≤ |DN[v]|` along a chart (differentiate `N_H = |N_H| ν_H`; `Dν_H ⊥ ν_H`). -/
lemma norm_mul_fderiv_nuC_le (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) (v : E) :
    ‖(N (ch.φ y)).1‖ * ‖fderiv ℝ (nuC ch N) y v‖ ≤ ‖fderiv ℝ (fun z => N (ch.φ z)) y v‖ := by
  have hNφ : DifferentiableAt ℝ (fun z => N (ch.φ z)) y :=
    ((hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero)
  have hn : DifferentiableAt ℝ (fun z => ‖(N (ch.φ z)).1‖) y :=
    ((contDiffAt_norm ℝ hreg).comp y (hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).fst
      ).differentiableAt one_ne_zero
  have hν : DifferentiableAt ℝ (nuC ch N) y :=
    (contDiffAt_nuC hN hy hreg).differentiableAt one_ne_zero
  have hev : (fun z => (N (ch.φ z)).1) =ᶠ[𝓝 y] fun z => ‖(N (ch.φ z)).1‖ • nuC ch N z := by
    filter_upwards [(isOpen_reg hN).mem_nhds ⟨hy, hreg⟩] with z hz
    exact nuC_smul_eq hz.2
  set w := fderiv ℝ (nuC ch N) y v
  set a := fderiv ℝ (fun z => (N (ch.φ z)).1) y v
  have ha : a = fderiv ℝ (fun z => ‖(N (ch.φ z)).1‖) y v • nuC ch N y + ‖(N (ch.φ y)).1‖ • w := by
    simp only [a, hev.fderiv_eq, fderiv_fun_smul hn hν, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, w]
    abel
  have horth : rip (nuC ch N y) w = 0 := by rw [rip_comm]; exact rip_nu_fderiv_nuC hN hy hreg v
  have hrip : rip a w = ‖(N (ch.φ y)).1‖ * ‖w‖ ^ 2 := by
    rw [ha, rip_add_left, rip_rsmul_left, rip_rsmul_left, horth, rip_self]; ring
  have hcs : |rip a w| ≤ ‖a‖ * ‖w‖ := abs_rip_le a w
  have hafst : ‖a‖ ≤ ‖fderiv ℝ (fun z => N (ch.φ z)) y v‖ := by
    have : a = (fderiv ℝ (fun z => N (ch.φ z)) y v).1 := by
      simp only [a]
      rw [show (fun z => (N (ch.φ z)).1) = Prod.fst ∘ fun z => N (ch.φ z) from rfl,
        fderiv_comp y differentiableAt_fst hNφ, fderiv_fst]
      rfl
    rw [this]
    exact norm_fst_le _
  rcases eq_or_ne ‖w‖ 0 with hw | hw
  · rw [hw, mul_zero]; exact norm_nonneg _
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have h1 : ‖(N (ch.φ y)).1‖ * ‖w‖ ^ 2 ≤ ‖a‖ * ‖w‖ := by
      rw [← hrip]; exact (le_abs_self _).trans hcs
    have h2 : ‖(N (ch.φ y)).1‖ * ‖w‖ ≤ ‖a‖ :=
      le_of_mul_le_mul_right (by nlinarith [h1] :
        ‖(N (ch.φ y)).1‖ * ‖w‖ * ‖w‖ ≤ ‖a‖ * ‖w‖) hwpos
    linarith

/-- **`LF` is bounded on compact parts of charts** (`|LF| ≤ C` on `K ∩ Σ_reg`). -/
lemma exists_LFC_bound (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U) :
    ∃ C, ∀ y ∈ K, (N (ch.φ y)).1 ≠ 0 → |LFC ch N y| ≤ C := by
  have b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by rw [hE, finrank_real_of_complex])
  obtain ⟨BL, hBL0, hBL⟩ := exists_liftC_bound b hN hK hKU 2
  obtain ⟨BN, hBN0, hBN⟩ := exists_nonneg_bound (F := E →L[ℝ] V × ℝ) hK
    ((hN.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl).mono hKU)
  set m : ℝ := (Module.finrank ℝ V : ℝ)
  set B := 2 * BN * BL
  refine ⟨m ^ 2 * B ^ 2 + 4 * B + 2 * ((Module.finrank ℂ V : ℝ) + 1) + 2 * (m * B ^ 2),
    fun y hy hreg => ?_⟩
  have hyU := hKU hy
  have hu := hN.unit _ (ch.mapsTo hyU)
  have hc : Real.cos (tiltC ch N y) = ‖(N (ch.φ y)).1‖ := cos_tiltC hN hyU
  have hc0 : Real.cos (tiltC ch N y) ≠ 0 := cos_tiltC_ne_zero hN hyU hreg
  have hDN : ‖fderiv ℝ (fun z => N (ch.φ z)) y‖ ≤ BN := hBN y hy
  have hDu : ‖uDer ch N y‖ ≤ 2 * BN :=
    (norm_fderiv_tiltC_le hN hyU hreg).trans (by linarith)
  -- the lift of horizontal unit vectors
  have hlift : ∀ X ∈ horSpace (N (ch.φ y)), ‖X‖ ≤ 2 → ‖lift ch y X‖ ≤ BL := fun X hX hX2 => by
    rw [← liftC_eq b hE hN hyU hX]; exact hBL y hy X hX2
  have huX : ∀ X ∈ horSpace (N (ch.φ y)), ‖X‖ ≤ 2 → |uDer ch N y (lift ch y X)| ≤ B := by
    intro X hX hX2
    rw [← Real.norm_eq_abs]
    refine ((uDer ch N y).le_opNorm _).trans ?_
    have := mul_le_mul hDu (hlift X hX hX2) (norm_nonneg _) (by linarith)
    simp only [B]; linarith
  -- `|∇u|² ≤ m B²`
  have hgu : gradUSqC ch N y ≤ m * B ^ 2 := by
    have hk : ∀ k, uDer ch N y (lift ch y (hframe (N (ch.φ y)) k)) ^ 2 ≤ B ^ 2 := by
      intro k
      have h1 := huX _ (hframe (N (ch.φ y)) k).2 (by
        rw [show ‖((hframe (N (ch.φ y)) k : horSpace (N (ch.φ y))) : V)‖ = 1 from
          (hframe (N (ch.φ y))).orthonormal.1 k]; norm_num)
      have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      exact this
    calc gradUSqC ch N y = ∑ k, uDer ch N y (lift ch y (hframe (N (ch.φ y)) k)) ^ 2 := rfl
      _ ≤ ∑ _k : Fin (Module.finrank ℝ (horSpace (N (ch.φ y)))), B ^ 2 :=
          Finset.sum_le_sum fun k _ => hk k
      _ = (Module.finrank ℝ (horSpace (N (ch.φ y))) : ℝ) * B ^ 2 := by simp
      _ ≤ m * B ^ 2 := by
          gcongr
          have := Submodule.finrank_le (horSpace (N (ch.φ y)))
          simp only [m]
          exact_mod_cast this
  have hgu0 : 0 ≤ gradUSqC ch N y := by
    unfold gradUSqC frameSum; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- `cos²u |Zα| = |Zu| ≤ B`
  have hZ : |Real.cos (tiltC ch N y) ^ 2 * ZalphaC ch N y| ≤ B := by
    rw [ZalphaC, mul_div_cancel₀ _ (pow_ne_zero 2 hc0), ZuC]
    exact huX _ (nuC_mem y) (by rw [norm_I_nuC hreg]; norm_num)
  -- `cos²u α² ≤ 1`
  have hα : Real.cos (tiltC ch N y) ^ 2 * alphaC ch N y ^ 2 ≤ 1 := by
    rw [alphaC, Real.tan_eq_sin_div_cos, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hc0)]
    nlinarith [Real.sin_sq_add_cos_sq (tiltC ch N y), sq_nonneg (Real.cos (tiltC ch N y))]
  have hα0 : 0 ≤ Real.cos (tiltC ch N y) ^ 2 * alphaC ch N y ^ 2 := by positivity
  -- `cos²u |𝔖|² ≤ m² B²`
  have hS : Real.cos (tiltC ch N y) ^ 2 * shapeSqC ch N y ≤ m ^ 2 * B ^ 2 := by
    rw [shapeSqC_eq_form b hE hN hyU hreg, hc, shapeSqForm, Finset.mul_sum]
    have hν1 : ‖nuC ch N y‖ = 1 := norm_nuOf hreg
    have hterm : ∀ k l, ‖(N (ch.φ y)).1‖ ^ 2 *
        shapeFormL b ch N y (projPerp (nuC ch N y) (eV k)) (projPerp (nuC ch N y) (eV l)) ^ 2 ≤
        B ^ 2 := by
      intro k l
      set X := projPerp (nuC ch N y) (eV k)
      set Y := projPerp (nuC ch N y) (eV l)
      have hX : ‖X‖ ≤ 2 := (norm_projPerp_le hν1 _).trans (by rw [norm_eV]; norm_num)
      have hY : ‖Y‖ ≤ 2 := (norm_projPerp_le hν1 _).trans (by rw [norm_eV]; norm_num)
      have hD : ∀ Z : V, ‖Z‖ ≤ 2 → ‖(N (ch.φ y)).1‖ * ‖fderiv ℝ (nuC ch N) y (liftC b ch N y Z)‖ ≤
          BN * BL := by
        intro Z hZ
        refine (norm_mul_fderiv_nuC_le hN hyU hreg _).trans ?_
        refine ((fderiv ℝ (fun z => N (ch.φ z)) y).le_opNorm _).trans ?_
        exact mul_le_mul hDN (hBL y hy Z hZ) (norm_nonneg _) hBN0
      have h1 : ‖(N (ch.φ y)).1‖ * |shapeFormL b ch N y X Y| ≤ B := by
        rw [shapeFormL_apply, abs_div, abs_two]
        have e1 : |rip (fderiv ℝ (nuC ch N) y (liftC b ch N y X)) Y| ≤
            ‖fderiv ℝ (nuC ch N) y (liftC b ch N y X)‖ * ‖Y‖ := abs_rip_le _ _
        have e2 : |rip (fderiv ℝ (nuC ch N) y (liftC b ch N y Y)) X| ≤
            ‖fderiv ℝ (nuC ch N) y (liftC b ch N y Y)‖ * ‖X‖ := abs_rip_le _ _
        have hn0 : 0 ≤ ‖(N (ch.φ y)).1‖ := norm_nonneg _
        have f1 := hD X hX
        have f2 := hD Y hY
        have g1 : ‖(N (ch.φ y)).1‖ * (‖fderiv ℝ (nuC ch N) y (liftC b ch N y X)‖ * ‖Y‖) ≤
            BN * BL * 2 := by
          rw [← mul_assoc]
          exact mul_le_mul f1 hY (norm_nonneg _) (by positivity)
        have g2 : ‖(N (ch.φ y)).1‖ * (‖fderiv ℝ (nuC ch N) y (liftC b ch N y Y)‖ * ‖X‖) ≤
            BN * BL * 2 := by
          rw [← mul_assoc]
          exact mul_le_mul f2 hX (norm_nonneg _) (by positivity)
        have habs := abs_add_le (rip (fderiv ℝ (nuC ch N) y (liftC b ch N y X)) Y)
          (rip (fderiv ℝ (nuC ch N) y (liftC b ch N y Y)) X)
        calc ‖(N (ch.φ y)).1‖ * (|rip (fderiv ℝ (nuC ch N) y (liftC b ch N y X)) Y +
              rip (fderiv ℝ (nuC ch N) y (liftC b ch N y Y)) X| / 2)
            ≤ ‖(N (ch.φ y)).1‖ * ((‖fderiv ℝ (nuC ch N) y (liftC b ch N y X)‖ * ‖Y‖ +
              ‖fderiv ℝ (nuC ch N) y (liftC b ch N y Y)‖ * ‖X‖) / 2) := by
                gcongr; linarith
          _ ≤ B := by simp only [B]; nlinarith
      have h2 : 0 ≤ ‖(N (ch.φ y)).1‖ * |shapeFormL b ch N y X Y| := by positivity
      calc ‖(N (ch.φ y)).1‖ ^ 2 * shapeFormL b ch N y X Y ^ 2 =
          (‖(N (ch.φ y)).1‖ * |shapeFormL b ch N y X Y|) ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ B ^ 2 := pow_le_pow_left₀ h2 h1 2
    calc ∑ k, ‖(N (ch.φ y)).1‖ ^ 2 * ∑ l, shapeFormL b ch N y (projPerp (nuC ch N y) (eV k))
          (projPerp (nuC ch N y) (eV l)) ^ 2
        = ∑ k, ∑ l, ‖(N (ch.φ y)).1‖ ^ 2 * shapeFormL b ch N y (projPerp (nuC ch N y) (eV k))
          (projPerp (nuC ch N y) (eV l)) ^ 2 := by simp only [Finset.mul_sum]
      _ ≤ ∑ _k : Fin 𝔪, ∑ _l : Fin 𝔪, B ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
      _ = m ^ 2 * B ^ 2 := by simp [m]; ring
  have hS0 : 0 ≤ Real.cos (tiltC ch N y) ^ 2 * shapeSqC ch N y :=
    mul_nonneg (sq_nonneg _) (shapeSqC_nonneg y)
  have hLF : LFC ch N y = -(Real.cos (tiltC ch N y) ^ 2 * shapeSqC ch N y +
      4 * (Real.cos (tiltC ch N y) ^ 2 * ZalphaC ch N y) +
      2 * ((Module.finrank ℂ V : ℝ) + 1) * (Real.cos (tiltC ch N y) ^ 2 * alphaC ch N y ^ 2)) -
      2 * gradUSqC ch N y := by
    simp only [LFC, qC]; ring
  rw [hLF]
  have hZ' := abs_le.mp hZ
  have hn1 : (0 : ℝ) ≤ (Module.finrank ℂ V : ℝ) + 1 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end Bounds

namespace HPerimeterData

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

lemma continuousOn_FC (hN : IsUnitNormal S c N) (i : ι) :
    ContinuousOn (FC (c i) N) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} := by
  intro y hy
  have ht := (contDiffAt_tiltC (hN.chart i) hy.1 hy.2).continuousAt
  have htan := (Real.continuousAt_tan.mpr (cos_tiltC_ne_zero (hN.chart i) hy.1 hy.2)).comp ht
  exact (continuousAt_const.add (ht.mul htan)).continuousWithinAt

lemma continuousOn_LFC (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : IsUnitNormal S c N) (i : ι) :
    ContinuousOn (LFC (c i) N) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} := by
  have hreg : IsRegC1 c N (fun p => tiltOf (N p)) := fun i y hy =>
    (contDiffAt_tiltC (hN.chart i) hy.1 hy.2).contDiffWithinAt
  have hg : ContinuousOn (gradUSqC (c i) N) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} := by
    refine (continuousOn_gradPair (f := fun p => tiltOf (N p)) (g := fun p => tiltOf (N p)) hE
      (hN.chart i) (hreg i) (hreg i)).congr fun y _ => ?_
    simp only [gradUSqC, gradPair, frameSum, horDer, sq]
    rfl
  have hcos : ContinuousOn (fun y => Real.cos (tiltC (c i) N y))
      {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} :=
    Real.continuous_cos.comp_continuousOn ((continuousOn_tiltC (hN.chart i)).mono fun y hy => hy.1)
  exact ((hcos.pow 2).neg.mul (continuousOn_qC hE (hN.chart i))).sub (continuousOn_const.mul hg)

/-- **`F·LF ∈ L¹(σ_H)`** (CKL-RIG Proposition 4.6, "Integrability"): `|N_H| F = |N_H| + u N_T` is bounded and
`LF` is bounded on compact parts of charts. -/
theorem integrable_FLF (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) : σ.Integrable N fun i y => FC (c i) N y * LFC (c i) N y := by
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  intro i hi
  refine σ.integrableOn_of_reg hV hE hN hi ?_ (fun y _ h0 => by simp [weight, h0]) fun K hK hKU => ?_
  · exact ((σ.continuousOn_weight hN i).mono fun y hy => hy.1).mul
      ((continuousOn_FC hN i).mul (continuousOn_LFC hE hN i))
  · obtain ⟨CL, hCL⟩ := exists_LFC_bound hE (hN.chart i) hK hKU
    obtain ⟨Bχ, hBχ0, hBχ⟩ := exists_nonneg_bound hK
      (((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mono hKU)
    obtain ⟨Bc, hBc0, hBc⟩ := exists_nonneg_bound hK ((continuousOn_chartDet (hN.chart i) b).mono hKU)
    refine ⟨Bχ * Bc * (1 + Real.pi / 2) * max CL 0, fun y hy hreg => ?_⟩
    have hyU := hKU hy
    have hu := hN.unit _ ((c i).mapsTo hyU)
    have hsig : sigmaHDensity (c i) N σ.basis y = ‖(N ((c i).φ y)).1‖ * |chartDet (c i) N b y| := by
      rw [← sigmaHDensity_reindex (c i) N σ.basis (finCongr h)]
      exact sigmaHDensity_eq_abs hN b hyU
    -- `|N_H| |F| ≤ 1 + π/2`
    have hNF : ‖(N ((c i).φ y)).1‖ * |FC (c i) N y| ≤ 1 + Real.pi / 2 := by
      have hc : Real.cos (tiltC (c i) N y) = ‖(N ((c i).φ y)).1‖ := cos_tiltC (hN.chart i) hyU
      have hc0 := cos_tiltC_ne_zero (hN.chart i) hyU hreg
      have e : ‖(N ((c i).φ y)).1‖ * FC (c i) N y = Real.cos (tiltC (c i) N y) +
          tiltC (c i) N y * Real.sin (tiltC (c i) N y) := by
        rw [← hc, FC, Real.tan_eq_sin_div_cos]; field_simp
      rw [← abs_of_nonneg (norm_nonneg (N ((c i).φ y)).1), ← abs_mul, e]
      have hb := abs_tiltOf hu hreg
      have h1 : |Real.cos (tiltC (c i) N y)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |tiltC (c i) N y * Real.sin (tiltC (c i) N y)| ≤ Real.pi / 2 := by
        rw [abs_mul]
        calc |tiltC (c i) N y| * |Real.sin (tiltC (c i) N y)| ≤ Real.pi / 2 * 1 :=
              mul_le_mul hb.le (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = Real.pi / 2 := mul_one _
      exact (abs_add_le _ _).trans (by linarith)
    have hχ : |σ.χ i ((c i).φ y)| ≤ Bχ := by simpa [Real.norm_eq_abs] using hBχ y hy
    have hcd : |chartDet (c i) N b y| ≤ Bc := by simpa [Real.norm_eq_abs] using hBc y hy
    have hL : |LFC (c i) N y| ≤ max CL 0 := (hCL y hy hreg).trans (le_max_left _ _)
    rw [weight, hsig, abs_mul, abs_mul, abs_mul, abs_mul, abs_norm, abs_abs,
      abs_of_nonneg (σ.nonneg _ _)]
    have hχ' : σ.χ i ((c i).φ y) ≤ Bχ := (le_abs_self _).trans hχ
    calc σ.χ i ((c i).φ y) * (‖(N ((c i).φ y)).1‖ * |chartDet (c i) N b y|) *
          (|FC (c i) N y| * |LFC (c i) N y|)
        = σ.χ i ((c i).φ y) * |chartDet (c i) N b y| * (‖(N ((c i).φ y)).1‖ * |FC (c i) N y|) *
          |LFC (c i) N y| := by ring
      _ ≤ Bχ * Bc * (1 + Real.pi / 2) * max CL 0 := by
          gcongr

end HPerimeterData

end PansuC2
