/-
**CKL-RIG Lemma 4.2** for `C²` hypersurfaces (the `C²` route).

The source (CKL-RIG Lemma 4.2) mollifies the chart and invokes the Codazzi contraction for C³ hypersurfaces, which rests on the
symmetrized Codazzi identity of Giovannardi–Pinamonti–Verzellesi (arXiv:2409.20359v2, Cor. 3.15; see CKL-RIG Appendix A). Here the identity is proved directly in each chart: the field
`Y = (E_𝔖 − (H₀ − 2n)Id)Z` has the chart flux `codYFlux = c|N_H| lift Y`; when `ν̃∘φ ∈ C²` its divergence
is `−(2n − 2) c N_T (H₀ − 2n)` (`CodazziFlux.lean`), and for `C²` hypersurfaces (`ν̃∘φ ∈ C¹` only) the
part `colVec2 b ν̃ Z̃ ν̃ φ` of the flux is integrated by parts weakly by approximating its column field
`ν̃` in `C¹`, the chart fixed (`integral_mul_div_colVec2_C1`, `codDiv_eq`, `CodazziC2.lean`). A smooth
partition of unity gives the weak identity. The chart is never approximated and no quoted result is used.

* `codazziPair ch N ψ y = ⟨Y, ∇^H_Σ ψ⟩ = Σ_a ⟨Y, E_a⟩ E_aψ`, with
  `⟨Y, X⟩ = ⟨𝔖Z, X⟩ − ⟨Z + ⟨Z, Z⟩Z, X⟩ − (H₀ − 2n)⟨Z, X⟩` (`E_𝔖 = 𝔖 − (Id + Z⊗Z)`, CKL-RIG (2.7));
* `HPerimeterData.weak_codazzi`: `∫_Σ ⟨Y, ∇^H_Σ ψ⟩ dσ_H = (2n − 2) ∫_Σ α(H₀ − 2n) ψ dσ_H` for
  `ψ ∈ C¹_c(Σ_reg)` (`IsRegTest`).
-/
module

public import PansuC2.CodazziC2
public import PansuC2.PairingGlobal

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

/-! ### The density -/

section Density

variable (ch : C2Chart E S) (N : V × ℝ → V × ℝ)

/-- `⟨Y, X⟩` for the field `Y = (E_𝔖 − (H₀ − 2n)Id)Z` of CKL-RIG Lemma 4.2 (`Z = Jν_H`,
`E_𝔖 = 𝔖 − (Id + Z⊗Z)`, CKL-RIG (2.7)): `⟨𝔖Z, X⟩ − ⟨Z + ⟨Z,Z⟩Z, X⟩ − (H₀ − 2n)⟨Z, X⟩`. -/
def codazziY (y : E) (X : V) : ℝ :=
  shapeForm ch N y (I • nuC ch N y) X -
    rip (I • nuC ch N y + rip (I • nuC ch N y) (I • nuC ch N y) • (I • nuC ch N y)) X -
    (H0C ch N y - 2 * (Module.finrank ℂ V : ℝ)) * rip (I • nuC ch N y) X

/-- `⟨Y, ∇^H_Σ ψ⟩ = Σ_a ⟨Y, E_a⟩ E_a ψ` over the frame of `𝒟 ∩ TΣ`. -/
def codazziPair (ψ : V × ℝ → ℝ) (y : E) : ℝ :=
  frameSum (N (ch.φ y)) fun X => codazziY ch N y X * horDer ch ψ y X

end Density

section Pointwise

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- `E W = Σ_a ⟨E_a, W⟩ E_a ψ` for `W ∈ 𝒟 ∩ TΣ` (linearity of `E ↦ Eψ`). -/
lemma horDer_frame (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (ψ : V × ℝ → ℝ) {W : V} (hW : W ∈ horSpace (N (ch.φ y))) :
    horDer ch ψ y W = frameSum (N (ch.φ y)) fun X => rip X W * horDer ch ψ y X := by
  set M := N (ch.φ y)
  have hexp := sum_hframe_smul hW
  have hsub : (⟨W, hW⟩ : horSpace M) = ∑ c, rip (hframe M c : V) W • hframe M c := by
    ext; rw [Submodule.coe_sum]; simp only [Submodule.coe_smul]; exact hexp.symm
  have hlin : lift ch y W = ∑ c, rip (hframe M c : V) W • lift ch y (hframe M c) := by
    rw [← liftLin_apply hE hN hy ⟨W, hW⟩, hsub, map_sum]
    simp only [map_smul, liftLin_apply]
  simp only [horDer, frameSum, hlin, map_sum, map_smul, smul_eq_mul]

/-- `⟨Y, X⟩ = ⟨Dν[lift Z] − H₀Z + (2n − 2)Z, X⟩` on `𝒟 ∩ TΣ`. -/
lemma codazziY_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {X : V}
    (hX : X ∈ horSpace (N (ch.φ y))) :
    codazziY ch N y X = rip X (fderiv ℝ (nuC ch N) y (lift ch y (I • nuC ch N y)) -
      H0C ch N y • (I • nuC ch N y) + (2 * (Module.finrank ℂ V : ℝ) - 2) • (I • nuC ch N y)) := by
  have hZZ : rip (I • nuC ch N y) (I • nuC ch N y) = 1 := by rw [rip_I_I, rip_nuC_self hreg]
  rw [codazziY, shapeForm_Z hE hN hy hreg hX, hZZ, one_smul]
  simp only [rip_add_left, rip_add_right, rip_sub_right, rip_rsmul_right]
  rw [rip_comm X, rip_comm X (I • nuC ch N y)]
  ring

/-- **The pointwise flux identity**: `σ_H · ⟨Y, ∇ψ⟩ = ε Dψ̃[codYFlux]` at noncharacteristic points. -/
theorem sigmaH_mul_codazziPair (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    (ψ : V × ℝ → ℝ) :
    sigmaHDensity ch N b y * codazziPair ch N ψ y =
      orientC ch N b y * fderiv ℝ (fun z => ψ (ch.φ z)) y (codYFlux b ch N y) := by
  set W := fderiv ℝ (nuC ch N) y (lift ch y (I • nuC ch N y)) -
      H0C ch N y • (I • nuC ch N y) + (2 * (Module.finrank ℂ V : ℝ) - 2) • (I • nuC ch N y)
  have hZm : I • nuC ch N y ∈ horSpace (N (ch.φ y)) := mem_horSpace.mpr (I_nuC_mem hreg)
  have hW : W ∈ horSpace (N (ch.φ y)) :=
    Submodule.add_mem _ (Submodule.sub_mem _ (fderiv_nuC_mem hN hy hreg _)
      (Submodule.smul_mem _ _ hZm)) (Submodule.smul_mem _ _ hZm)
  have hpair : codazziPair ch N ψ y = horDer ch ψ y W := by
    rw [horDer_frame hE hN hy ψ hW, codazziPair]
    unfold frameSum
    refine Finset.sum_congr rfl fun c _ => ?_
    show codazziY ch N y _ * _ = rip _ W * _
    rw [codazziY_eq hE hN hy hreg (hframe (N (ch.φ y)) c).2]
  rw [hpair, codYFlux_eq b hE hN hy hreg, map_smul, smul_eq_mul, sigmaH_eq b hN hy, horDer,
    orientC, ← sign_mul_self (chartDet ch N b y)]
  ring

/-- `σ_H α = |c| N_T`. -/
lemma sigmaH_mul_alphaC (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    sigmaHDensity ch N b y * alphaC ch N y = |chartDet ch N b y| * (N (ch.φ y)).2 := by
  rw [sigmaH_eq b hN hy, alphaC_eq_alphaN hN hy, alphaN]
  field_simp [norm_ne_zero_iff.mpr hreg]

end Pointwise

/-! ### One chart -/

section OneChart

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- **CKL-RIG Lemma 4.2 in one chart** (`C²` hypersurfaces): for `ψ∘φ ∈ C¹(U)` vanishing off a compact
`K` of the noncharacteristic part, `∫_U σ_H ⟨Y, ∇ψ⟩ = (2n − 2) ∫_U σ_H α(H₀ − 2n) ψ`.

Only `N∘φ ∈ C¹` is used: the part `colVec2 b ν̃ Z̃ ν̃ φ` of the flux, the only one containing a derivative
of `ν̃`, is integrated by parts with `integral_mul_div_colVec2_C1` (approximation of the column field `ν̃`
in `C¹`, chart fixed), and its divergence is the first-order expression of `codDiv_eq`. -/
theorem integral_codazzi_chart (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U) (hKreg : ∀ y ∈ K, (N (ch.φ y)).1 ≠ 0)
    {ψ : V × ℝ → ℝ} (hψ : ContDiffOn ℝ 1 (fun z => ψ (ch.φ z)) ch.U)
    (hψ0 : ∀ y ∈ ch.U, y ∉ K → ψ (ch.φ y) = 0) :
    ∫ y in ch.U, sigmaHDensity ch N b y * codazziPair ch N ψ y ∂μ =
      (2 * (Module.finrank ℂ V : ℝ) - 2) * ∫ y in ch.U, sigmaHDensity ch N b y *
        (alphaC ch N y * (H0C ch N y - 2 * (Module.finrank ℂ V : ℝ)) * ψ (ch.φ y)) ∂μ := by
  set n2 : ℝ := 2 * (Module.finrank ℂ V : ℝ)
  set U' := {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0}
  have hU' : IsOpen U' := isOpen_reg hN
  have hU'U : U' ⊆ ch.U := fun y hy => hy.1
  have hKU' : K ⊆ U' := fun y hy => ⟨hKU hy, hKreg y hy⟩
  have hU'm : MeasurableSet U' := hU'.measurableSet
  set ψt : E → ℝ := fun z => ψ (ch.φ z)
  have hψt0 : ∀ y ∈ ch.U, y ∉ K → fderiv ℝ ψt y = 0 := by
    intro y hy hyK
    have hev : ψt =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(hK.isClosed.isOpen_compl.inter ch.isOpen).mem_nhds ⟨hyK, hy⟩] with z hz
      exact hψ0 z hz.2 hz.1
    rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  have h1 : ContDiffOn ℝ 1 (nuHor ch N) U' := fun y hy =>
    (contDiffAt_nuHor hN hy.1 hy.2).contDiffWithinAt
  have hz1 : ContDiffOn ℝ 1 (zHor ch N) U' := contDiffOn_zHor hU'U h1
  have hφ2 : ContDiffOn ℝ 2 ch.φ U' := ch.contDiff.mono hU'U
  set ε := orientC ch N b
  have hc : ContDiffOn ℝ 1 ε U' := by
    intro y hy
    refine (contDiffAt_const (c := ε y)).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    exact orientC_eventually_eq b hN hy.1
  set f : E → ℝ := fun z => ε z * ψt z
  have hf : ContDiffOn ℝ 1 f U' := hc.mul (hψ.mono hU'U)
  have hf0 : ∀ y ∈ U', y ∉ K → f y = 0 := fun y hy hyK => by
    simp [f, ψt, hψ0 y hy.1 hyK]
  have hDf : ∀ y ∈ U', fderiv ℝ f y = ε y • fderiv ℝ ψt y := by
    intro y hy
    have hev : f =ᶠ[𝓝 y] fun z => ε y * ψt z := by
      filter_upwards [orientC_eventually_eq b hN hy.1] with z hz
      show ε z * ψt z = ε y * ψt z
      rw [show ε z = ε y from hz]
    rw [hev.fderiv_eq, fderiv_const_mul
      ((hψ.contDiffAt (ch.isOpen.mem_nhds hy.1)).differentiableAt one_ne_zero)]
  -- the three pieces of the flux
  set B1 := zFlux b ch N
  set B2 := colVec b (nuHor ch N) (fun _ => (eT : V × ℝ)) ch.φ
  set B3 := colVec2 b (nuHor ch N) (zHor ch N) (nuHor ch N) ch.φ
  have hB1 : ContDiffOn ℝ 1 B1 U' := contDiffOn_zFlux b hU' hU'U h1
  have hB2 : ContDiffOn ℝ 1 B2 U' := contDiffOn_colVec (b := b) hU' hφ2 h1 contDiffOn_const
  have hB3c : ContinuousOn B3 U' := by
    have hc := (continuousOn_colVec2J (b := b) hU' hφ2 h1.continuousOn hz1.continuousOn).comp
      (continuousOn_id.prodMk (h1.continuousOn_fderiv_of_isOpen hU' le_rfl))
      (fun y hy => (⟨hy, mem_univ _⟩ : (y, fderiv ℝ (nuHor ch N) y) ∈ U' ×ˢ univ))
    exact hc.congr fun y _ => rfl
  have hflux : ∀ y, codYFlux b ch N y = (2 * (Module.finrank ℂ V : ℝ) - 2) • B1 y - (B3 y + B2 y) :=
    fun y => rfl
  -- integration by parts
  have I1 := integral_mul_divB b μ hU' hK hKU' hf hf0 hB1
  have I2 := integral_mul_divB b μ hU' hK hKU' hf hf0 hB2
  have I3 := integral_mul_div_colVec2_C1 b μ hU' hK hKU' hf hf0 hφ2 h1 hz1 h1
  -- continuity and integrability
  have hDfc : ContinuousOn (fderiv ℝ f) U' := hf.continuousOn_fderiv_of_isOpen hU' le_rfl
  have hDf0 : ∀ y ∈ U', y ∉ K → fderiv ℝ f y = 0 := fun y hy hyK => by
    rw [hDf y hy, hψt0 y hy.1 hyK, smul_zero]
  have hdivc : ∀ {B : E → E}, ContDiffOn ℝ 1 B U' → ContinuousOn (divB b B) U' := fun hB =>
    continuousOn_finsetSum _ fun k _ =>
      (LinearMap.continuous_of_finiteDimensional (b.coord k)).comp_continuousOn
        ((hB.continuousOn_fderiv_of_isOpen hU' le_rfl).clm_apply continuousOn_const)
  have intg : ∀ {g : E → ℝ}, ContinuousOn g U' → (∀ y ∈ U', y ∉ K → g y = 0) →
      IntegrableOn g U' μ := fun hg hg0 =>
    integrableOn_of_continuousOn_zero_off μ hU' hK hKU' hg hg0
  have iD : ∀ {B : E → E}, ContinuousOn B U' → IntegrableOn (fun y => fderiv ℝ f y (B y)) U' μ :=
    fun hB => intg (hDfc.clm_apply hB) fun y hy hyK => by simp [hDf0 y hy hyK]
  have iM : ∀ {g : E → ℝ}, ContinuousOn g U' → IntegrableOn (fun y => f y * g y) U' μ :=
    fun hg => intg (hf.continuousOn.mul hg) fun y hy hyK => by simp [hf0 y hy hyK]
  have hd2c : ContinuousOn (fun y => div2J b (nuHor ch N) (zHor ch N) ch.φ y
      (fderiv ℝ (nuHor ch N) y)) U' := by
    have hc := (continuousOn_div2J (b := b) hU' hφ2 h1 hz1).comp
      (continuousOn_id.prodMk (h1.continuousOn_fderiv_of_isOpen hU' le_rfl))
      (fun y hy => (⟨hy, mem_univ _⟩ : (y, fderiv ℝ (nuHor ch N) y) ∈ U' ×ˢ univ))
    exact hc.congr fun y _ => rfl
  -- the weak divergence identity on `U'`
  have hW : ∫ y in U', fderiv ℝ f y (codYFlux b ch N y) ∂μ =
      -∫ y in U', f y * ((2 * (Module.finrank ℂ V : ℝ) - 2) * divB b B1 y -
        (div2J b (nuHor ch N) (zHor ch N) ch.φ y (fderiv ℝ (nuHor ch N) y) + divB b B2 y)) ∂μ := by
    have e1 : (fun y => fderiv ℝ f y (codYFlux b ch N y)) = fun y =>
        (2 * (Module.finrank ℂ V : ℝ) - 2) * fderiv ℝ f y (B1 y) -
          (fderiv ℝ f y (B3 y) + fderiv ℝ f y (B2 y)) := by
      funext y; rw [hflux, map_sub, map_smul, map_add, smul_eq_mul]
    have e2 : (fun y => f y * ((2 * (Module.finrank ℂ V : ℝ) - 2) * divB b B1 y -
        (div2J b (nuHor ch N) (zHor ch N) ch.φ y (fderiv ℝ (nuHor ch N) y) + divB b B2 y))) =
        fun y => (2 * (Module.finrank ℂ V : ℝ) - 2) * (f y * divB b B1 y) -
          (f y * div2J b (nuHor ch N) (zHor ch N) ch.φ y (fderiv ℝ (nuHor ch N) y) +
            f y * divB b B2 y) := by
      funext y; ring
    have j1 : IntegrableOn (fun y => (2 * (Module.finrank ℂ V : ℝ) - 2) * fderiv ℝ f y (B1 y))
        U' μ := (iD hB1.continuousOn).const_mul _
    have j2 : IntegrableOn (fun y => fderiv ℝ f y (B3 y) + fderiv ℝ f y (B2 y)) U' μ :=
      (iD hB3c).add (iD hB2.continuousOn)
    have k1 : IntegrableOn (fun y => (2 * (Module.finrank ℂ V : ℝ) - 2) * (f y * divB b B1 y))
        U' μ := (iM (hdivc hB1)).const_mul _
    have k2 : IntegrableOn (fun y => f y * div2J b (nuHor ch N) (zHor ch N) ch.φ y
        (fderiv ℝ (nuHor ch N) y) + f y * divB b B2 y) U' μ := (iM hd2c).add (iM (hdivc hB2))
    rw [e1, e2, integral_sub j1 j2, integral_sub k1 k2,
      integral_add (iD hB3c) (iD hB2.continuousOn), integral_add (iM hd2c) (iM (hdivc hB2)),
      integral_const_mul, integral_const_mul, I1, I2, I3]
    ring
  -- the pointwise value of the weak divergence
  have hdivA : ∀ y ∈ U', f y * ((2 * (Module.finrank ℂ V : ℝ) - 2) * divB b B1 y -
      (div2J b (nuHor ch N) (zHor ch N) ch.φ y (fderiv ℝ (nuHor ch N) y) + divB b B2 y)) =
      -(2 * (Module.finrank ℂ V : ℝ) - 2) * (sigmaHDensity ch N b y *
        (alphaC ch N y * (H0C ch N y - 2 * (Module.finrank ℂ V : ℝ)) * ψ (ch.φ y))) := by
    intro y hy
    have hφ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy.1)
    have hνd : DifferentiableAt ℝ (nuHor ch N) y :=
      (h1.contDiffAt (hU'.mem_nhds hy)).differentiableAt one_ne_zero
    have e1 := divB_zFlux b hE hN hU' hU'U h1 hy hy.2
    have e2 : divB b B2 y = _ := divB_colVec hφ hνd (differentiableAt_const _)
    have e3 := codDiv_eq b hE hN hy.1 hy.2
    rw [e1, e2, e3, show sigmaHDensity ch N b y * (alphaC ch N y *
        (H0C ch N y - 2 * (Module.finrank ℂ V : ℝ)) * ψ (ch.φ y)) =
        (sigmaHDensity ch N b y * alphaC ch N y) * (H0C ch N y - 2 * (Module.finrank ℂ V : ℝ)) *
          ψ (ch.φ y) by ring, sigmaH_mul_alphaC b hN hy.1 hy.2]
    simp only [f, ψt, ε, orientC]
    rw [← sign_mul_self (chartDet ch N b y)]
    ring
  -- move both sides to `U'`
  have hDf0' : ∀ y ∈ ch.U, y ∉ K → fderiv ℝ f y = 0 := by
    intro y hy hyK
    have hev : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(hK.isClosed.isOpen_compl.inter ch.isOpen).mem_nhds ⟨hyK, hy⟩] with z hz
      simp [f, ψt, hψ0 z hz.2 hz.1]
    rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  have hL : ∫ y in ch.U, sigmaHDensity ch N b y * codazziPair ch N ψ y ∂μ =
      ∫ y in U', fderiv ℝ f y (codYFlux b ch N y) ∂μ := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ch.isOpen.measurableSet hU'U
      (fun y hy => ?_)]
    · refine setIntegral_congr_fun ch.isOpen.measurableSet fun y hy => ?_
      by_cases hr : (N (ch.φ y)).1 = 0
      · have hyK : y ∉ K := fun h => hKreg y h hr
        simp only [hDf0' y hy hyK, zero_apply, sigmaHDensity_eq_zero _ hr,
          zero_mul]
      · rw [sigmaH_mul_codazziPair b hE hN hy hr, hDf y ⟨hy, hr⟩, smul_apply,
          smul_eq_mul]
    · have hyK : y ∉ K := fun h => hy.2 (hKU' h)
      simp only [hDf0' y hy.1 hyK, zero_apply]
  have hR : ∫ y in ch.U, sigmaHDensity ch N b y *
      (alphaC ch N y * (H0C ch N y - 2 * (Module.finrank ℂ V : ℝ)) * ψ (ch.φ y)) ∂μ =
      ∫ y in U', sigmaHDensity ch N b y *
        (alphaC ch N y * (H0C ch N y - 2 * (Module.finrank ℂ V : ℝ)) * ψ (ch.φ y)) ∂μ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ch.isOpen.measurableSet hU'U
      (fun y hy => ?_)
    have hyK : y ∉ K := fun h => hy.2 (hKU' h)
    simp only [hψ0 y hy.1 hyK, mul_zero]
  rw [hL, hR, hW, setIntegral_congr_fun hU'm hdivA, integral_const_mul]
  ring

end OneChart

/-! ### Chart independence, additivity, regularity -/

section Global

variable [FiniteDimensional ℝ E] {ch ch' : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- `⟨Y, ∇ψ⟩` does not depend on the chart. -/
lemma codazziPair_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E}
    (hy : y ∈ overlap ch ch') (hreg : (N (ch.φ y)).1 ≠ 0) {ψ : V × ℝ → ℝ}
    (hψ : DifferentiableAt ℝ (fun z => ψ (ch'.φ z)) (trans ch ch' y)) :
    codazziPair ch N ψ y = codazziPair ch' N ψ (trans ch ch' y) := by
  have hφx : ch'.φ (trans ch ch' y) = ch.φ y := φ_trans hy
  have hν : nuC ch' N (trans ch ch' y) = nuC ch N y := by simp only [nuC, hφx]
  have hZ : I • nuC ch N y ∈ horSpace (N (ch.φ y)) := mem_horSpace.mpr (I_nuC_mem hreg)
  have hH : H0C ch N y = H0C ch' N (trans ch ch' y) := H0C_trans hE hN hN' hinj' hy hreg
  simp only [codazziPair, codazziY]
  rw [hφx, hν, ← hH]
  unfold frameSum
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := (hframe (N (ch.φ y)) k).2
  dsimp only
  rw [shapeForm_trans hE hN' hinj' hy hreg hZ hk, horDer_trans hE hN' hinj' hy hψ hk]

lemma codazziPair_congr {ψ ψ' : V × ℝ → ℝ} (h : ∀ p ∈ S, ψ p = ψ' p) {y : E} (hy : y ∈ ch.U) :
    codazziPair ch N ψ y = codazziPair ch N ψ' y := by
  have hev : (fun z => ψ (ch.φ z)) =ᶠ[𝓝 y] fun z => ψ' (ch.φ z) := by
    filter_upwards [ch.isOpen.mem_nhds hy] with z hz
    exact h _ (ch.mapsTo hz)
  simp only [codazziPair, horDer, hev.fderiv_eq]

lemma codazziPair_sum {κ : Type*} (t : Finset κ) {f : κ → V × ℝ → ℝ} {y : E}
    (hf : ∀ k ∈ t, DifferentiableAt ℝ (fun z => f k (ch.φ z)) y) :
    codazziPair ch N (fun p => ∑ k ∈ t, f k p) y = ∑ k ∈ t, codazziPair ch N (f k) y := by
  have hX : ∀ X, horDer ch (fun p => ∑ k ∈ t, f k p) y X = ∑ k ∈ t, horDer ch (f k) y X := by
    intro X
    simp only [horDer]
    rw [fderiv_fun_sum fun k hk => hf k hk, sum_apply]
  simp only [codazziPair, frameSum, hX, Finset.mul_sum]
  exact Finset.sum_comm

lemma codazziPair_eq_zero_of_eventually {ψ : V × ℝ → ℝ} {y : E}
    (h : (fun z => ψ (ch.φ z)) =ᶠ[𝓝 y] fun _ => 0) : codazziPair ch N ψ y = 0 := by
  simp only [codazziPair, frameSum, horDer_eq_zero_of_eventually h, mul_zero,
    Finset.sum_const_zero]

/-- `ν̃∘φ` is `C²` on `Σ_reg` when `N∘φ` is. -/
lemma contDiffOn_nuHor_reg (hN : ChartNormal ch N)
    (h2N : ContDiffOn ℝ 2 (fun y => N (ch.φ y)) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0}) :
    ContDiffOn ℝ 2 (nuHor ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  set U' := {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0}
  have hU' : IsOpen U' := isOpen_reg hN
  have hν : ContDiffOn ℝ 2 (nuC ch N) U' := by
    intro y hy
    have hNφ : ContDiffAt ℝ 2 (fun z => (N (ch.φ z)).1) y :=
      (h2N.contDiffAt (hU'.mem_nhds hy)).fst
    have hn : ContDiffAt ℝ 2 (fun z => ‖(N (ch.φ z)).1‖) y :=
      (contDiffAt_norm ℝ hy.2).comp y hNφ
    have : nuC ch N = fun z => ‖(N (ch.φ z)).1‖⁻¹ • (N (ch.φ z)).1 := by
      funext z; rw [nuC, nuOf_eq_smul]
    rw [this]
    exact ((hn.inv (norm_ne_zero_iff.mpr hy.2)).smul hNφ).contDiffWithinAt
  have hφ : ContDiffOn ℝ 2 ch.φ U' := ch.contDiff.mono fun y hy => hy.1
  have : nuHor ch N = fun z => ((nuC ch N z), -inner ℝ (I • (ch.φ z).1) (nuC ch N z)) := by
    funext z; simp [nuHor, hor, rip_eq_real_inner]
  rw [this]
  exact hν.prodMk ((hφ.fst.const_smul I).inner ℝ hν).neg

end Global

namespace HPerimeterData

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- **A partition integral of an intrinsic density supported in one chart is one chart integral**
(basis `σ.cbasis`): `f` transforms as a function on `Σ` and vanishes off `φ_k(K)`. -/
theorem integral_eq_chart_of_trans (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {k : ι} (hk : k ∈ σ.s) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ (c k).U) {f : ι → E → ℝ}
    (htrans : ∀ i ∈ σ.s, ∀ y ∈ overlap (c i) (c k), (c i).φ y ∈ (c k).φ '' K →
      f i y = f k (trans (c i) (c k) y))
    (hzero : ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∉ (c k).φ '' K → f i y = 0)
    (hint : IntegrableOn (fun y => sigmaHDensity (c k) N (σ.cbasis h) y * f k y) K
      (σ.cbasis h).addHaar) :
    σ.integral N f = ∫ y in (c k).U, sigmaHDensity (c k) N (σ.cbasis h) y * f k y
      ∂(σ.cbasis h).addHaar := by
  set cb := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis cb
  set μ := cb.addHaar
  have hinj : ∀ i ∈ σ.s, InjOn (c i).φ (c i).U := σ.injOn
  set F : ι → E → ℝ := fun i y => ‖cofG cb (c i).φ y‖ * f i y
  have hF0 : ∀ y ∈ (c k).U, y ∉ K → F k y = 0 := fun y hy hyK => by
    simp only [F, hzero k y hy (σ.not_mem_image_of_not_mem hk hKU hy hyK), mul_zero]
  have hFK : IntegrableOn (F k) K μ :=
    hint.congr_fun (fun y hy => by simp only [F, norm_cofG_chart (hN.chart k) cb (hKU hy)])
      hK.measurableSet
  have htr : ∀ i ∈ σ.s, ∀ y ∈ overlap (c i) (c k),
      F i y = |LinearMap.det (fderiv ℝ (trans (c i) (c k)) y : E →ₗ[ℝ] E)| *
        F k (trans (c i) (c k) y) := by
    intro i hi y hy
    have hx := trans_mem hy
    have hφ := φ_trans hy
    have hG : ‖cofG cb (c i).φ y‖ = |LinearMap.det (fderiv ℝ (trans (c i) (c k)) y : E →ₗ[ℝ] E)| *
        ‖cofG cb (c k).φ (trans (c i) (c k) y)‖ := by
      obtain ⟨h0, -⟩ := gdot_trans cb hE (hinj k hk) hy
        (W := 0) (by simpa using differentiableAt_const (0 : V × ℝ))
        (by simpa using differentiableAt_const (0 : V × ℝ))
      rw [← gdens0_eq_cofG cb hy.1, ← gdens0_eq_cofG cb hx, h0, norm_smul, Real.norm_eq_abs]
    by_cases hm : (c i).φ y ∈ (c k).φ '' K
    · simp only [F, hG, htrans i hi y hy hm]
      ring
    · have h1 := hzero i y hy.1 hm
      have h2 := hzero k (trans (c i) (c k) y) hx (by rwa [hφ])
      simp only [F, h1, h2, mul_zero]
  have hsupp : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, F i y ≠ 0 → y ∈ overlap (c i) (c k) := by
    intro i _ y hy hne
    by_contra hov
    exact hne (by simp only [F, hzero i y hy fun hm => hov (chart_point_mem_overlap hKU hy hm),
      mul_zero])
  rw [σ.integral_eq_cbasis hV h hN]
  rw [sum_integral_eq_single hE μ σ.isChartPartition hinj hk htr hsupp hK hKU hF0 hFK]
  refine setIntegral_congr_fun (c k).isOpen.measurableSet fun y hy => ?_
  simp only [F, norm_cofG_chart (hN.chart k) cb hy]

/-- `∫` is additive over finite sums of integrable densities. -/
lemma integral_finset_sum {κ : Type*} (t : Finset κ) {f : κ → ι → E → ℝ}
    (hf : ∀ k ∈ t, σ.Integrable N (f k)) :
    σ.integral N (fun i y => ∑ k ∈ t, f k i y) = ∑ k ∈ t, σ.integral N (f k) := by
  simp only [HPerimeterData.integral]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← integral_finsetSum _ fun k hk => hf k hk i hi]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y _ => ?_
  rw [Finset.mul_sum]

/-- A chart density continuous on `Σ_reg`, vanishing where `χ_i = 0` and near `{|N_H| < τ}`, is
integrable on the chart. -/
lemma integrableOn_of_reg_vanish (hV : 0 < Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : IsUnitNormal S c N) {i : ι}
    (hi : i ∈ σ.s) {F : E → ℝ}
    (hFc : ContinuousOn F {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0})
    (hF0 : ∀ y ∈ (c i).U, σ.χ i ((c i).φ y) = 0 → F y = 0)
    {τ : ℝ} (hτ : 0 < τ) (hFτ : ∀ y ∈ (c i).U, ‖(N ((c i).φ y)).1‖ < τ → F y = 0) :
    IntegrableOn F (c i).U σ.basis.addHaar := by
  refine σ.integrableOn_of_reg hV hE hN hi hFc hF0 fun K hK hKU => ?_
  set K' := K ∩ (fun y => ‖(N ((c i).φ y)).1‖) ⁻¹' Ici τ
  have hc : ContinuousOn (fun y => ‖(N ((c i).φ y)).1‖) (c i).U := fun y hy =>
    (continuousAt_normN (hN.chart i) hy).continuousWithinAt
  have hK'c : IsClosed K' :=
    ContinuousOn.preimage_isClosed_of_isClosed (hc.mono hKU) hK.isClosed isClosed_Ici
  have hK' : IsCompact K' := hK.of_isClosed_subset hK'c inter_subset_left
  have hK'r : K' ⊆ {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} := by
    intro y hy
    refine ⟨hKU hy.1, fun h0 => ?_⟩
    have : τ ≤ ‖(N ((c i).φ y)).1‖ := hy.2
    rw [h0, norm_zero] at this
    linarith
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (hFc.mono hK'r)
  refine ⟨max C 0, fun y hy _ => ?_⟩
  by_cases hlt : ‖(N ((c i).φ y)).1‖ < τ
  · rw [hFτ y (hKU hy) hlt, abs_zero]
    exact le_max_right _ _
  · rw [← Real.norm_eq_abs]
    exact (hC y ⟨hy, not_lt.mp hlt⟩).trans (le_max_left _ _)

end HPerimeterData

/-! ### CKL-RIG Lemma 4.2 -/

section Main

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}

/-- `σ_H ⟨Y, ∇ψ⟩` is continuous on `Σ_reg` (through the flux identity). -/
lemma continuousOn_sigmaH_codazziPair (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    (hN : IsUnitNormal S c N) {ψ : V × ℝ → ℝ} (hψ : IsChartC1 c ψ) (i : ι) :
    ContinuousOn (fun y => sigmaHDensity (c i) N b y * codazziPair (c i) N ψ y)
      {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} := by
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  set U' := {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0}
  have hU' : IsOpen U' := isOpen_reg (hN.chart i)
  have h1 : ContDiffOn ℝ 1 (nuHor (c i) N) U' := fun y hy =>
    (contDiffAt_nuHor (hN.chart i) hy.1 hy.2).contDiffWithinAt
  have hfl : ContinuousOn (codYFlux b (c i) N) U' :=
    continuousOn_codYFlux_C1 b hU' (fun y hy => hy.1) h1
  have hDψ : ContinuousOn (fderiv ℝ (fun z => ψ ((c i).φ z))) U' :=
    ((hψ i).continuousOn_fderiv_of_isOpen (c i).isOpen le_rfl).mono fun y hy => hy.1
  have ho : ContinuousOn (orientC (c i) N b) U' :=
    (continuousOn_orientC (hN.chart i) b).mono fun y hy => hy.1
  refine (ho.mul (hDψ.clm_apply hfl)).congr fun y hy => ?_
  exact sigmaH_mul_codazziPair b hE (hN.chart i) hy.1 hy.2 ψ

namespace HPerimeterData

variable (σ : HPerimeterData S c)

lemma weight_eq_cbasis (h : Module.finrank ℝ E = 𝔪) (i : ι) (y : E) :
    σ.weight N i y = σ.χ i ((c i).φ y) * sigmaHDensity (c i) N (σ.cbasis h) y := by
  rw [weight, cbasis, sigmaHDensity_reindex]

/-- `⟨Y, ∇ψ⟩ ∈ L¹(σ_H)` for `ψ ∈ C¹_c(Σ_reg)`. -/
lemma integrable_codazziPair (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {ψ : V × ℝ → ℝ} (hψ : IsRegTest c N ψ) :
    σ.Integrable N fun i y => codazziPair (c i) N ψ y := by
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis (σ.cbasis h)
  obtain ⟨τ, hτ, hz⟩ := hψ.eventually_zero hN
  intro i hi
  refine σ.integrableOn_of_reg_vanish hV hE hN hi ?_ (fun y _ h0 => by simp [weight, h0]) hτ
    (fun y hy hlt => by beta_reduce; rw [codazziPair_eq_zero_of_eventually (hz i y hy hlt), mul_zero])
  have hc := continuousOn_sigmaH_codazziPair (σ.cbasis h) hN hψ.1 i
  have hχ : ContinuousOn (fun y => σ.χ i ((c i).φ y)) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} :=
    ((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mono fun y hy => hy.1
  refine (hχ.mul hc).congr fun y _ => ?_
  simp only [Pi.mul_apply, weight_eq_cbasis σ h]
  ring

/-- `α(H₀ − 2n)ψ ∈ L¹(σ_H)` for `ψ ∈ C¹_c(Σ_reg)`. -/
lemma integrable_alpha_H0_test (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {ψ : V × ℝ → ℝ} (hψ : IsRegTest c N ψ) :
    σ.Integrable N fun i y => alphaC (c i) N y * (H0C (c i) N y - 2 * (Module.finrank ℂ V : ℝ)) *
      ψ ((c i).φ y) := by
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis (σ.cbasis h)
  obtain ⟨τ, hτ, hψ0⟩ := hψ.2
  intro i hi
  refine σ.integrableOn_of_reg_vanish hV hE hN hi ?_ (fun y _ h0 => by simp [weight, h0]) hτ
    (fun y hy hlt => by beta_reduce; rw [hψ0 _ ((c i).mapsTo hy) hlt.le, mul_zero, mul_zero])
  have hreg : {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} ⊆ (c i).U := fun y hy => hy.1
  exact ((σ.continuousOn_weight hN i).mono hreg).mul
    ((((continuousOn_alphaC (hN.chart i)).mul ((continuousOn_H0C hE (hN.chart i)).sub
      continuousOn_const))).mul ((hψ.1 i).continuousOn.mono hreg))

/-- **CKL-RIG Lemma 4.2** (`C²` hypersurfaces). On `Σ_reg` the field
`Y = (E_𝔖 − (H₀ − 2n)Id)Z` satisfies `div^H_Σ Y = −(2n − 2)α(H₀ − 2n)` weakly:
`∫_Σ ⟨Y, ∇^H_Σ ψ⟩ dσ_H = (2n − 2) ∫_Σ α(H₀ − 2n) ψ dσ_H` for every `ψ ∈ C¹_c(Σ_reg)`.

The source's proof mollifies the chart and invokes the Codazzi contraction for C³ hypersurfaces (the symmetrized Codazzi identity, arXiv:2409.20359v2, Cor. 3.15); here the identity is
proved in chart form (`integral_codazzi_chart`) with only the column field `ν̃` approximated in `C¹`. -/
theorem weak_codazzi (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {ψ : V × ℝ → ℝ} (hψ : IsRegTest c N ψ) :
    σ.integral N (fun i y => codazziPair (c i) N ψ y) =
      (2 * (Module.finrank ℂ V : ℝ) - 2) * σ.integral N (fun i y => alphaC (c i) N y *
        (H0C (c i) N y - 2 * (Module.finrank ℂ V : ℝ)) * ψ ((c i).φ y)) := by
  classical
  set cb := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis cb
  set n2 : ℝ := 2 * (Module.finrank ℂ V : ℝ)
  obtain ⟨ρ, hρ⟩ := σ.exists_smoothChartPartition
  obtain ⟨τ, hτ, hψ0⟩ := hψ.2
  set ψk : ι → V × ℝ → ℝ := fun k p => ρ k p * ψ p
  have hψkC : ∀ k, IsChartC1 c (ψk k) := fun k i =>
    ((hρ.smooth k).comp_contDiffOn ((c i).contDiff.of_le (by norm_num))).mul (hψ.1 i)
  have htest : ∀ k, IsRegTest c N (ψk k) := fun k =>
    ⟨hψkC k, τ, hτ, fun p hp hle => by simp [ψk, hψ0 p hp hle]⟩
  have hsumS : ∀ p ∈ S, (∑ k ∈ σ.s, ψk k p) = ψ p := fun p hp => by
    simp only [ψk, ← Finset.sum_mul, hρ.sum_eq_one p hp, one_mul]
  -- the left side splits
  have hL : σ.integral N (fun i y => codazziPair (c i) N ψ y) =
      ∑ k ∈ σ.s, σ.integral N (fun i y => codazziPair (c i) N (ψk k) y) := by
    rw [← σ.integral_finset_sum σ.s fun k _ => σ.integrable_codazziPair hV h hN (htest k)]
    simp only [HPerimeterData.integral]
    refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
      fun y hy => ?_
    rw [codazziPair_congr (fun p hp => (hsumS p hp).symm) hy, codazziPair_sum σ.s fun k _ =>
      ((hψkC k i).contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt one_ne_zero]
  -- the right side splits
  have hR : σ.integral N (fun i y => alphaC (c i) N y * (H0C (c i) N y - n2) * ψ ((c i).φ y)) =
      ∑ k ∈ σ.s, σ.integral N (fun i y => alphaC (c i) N y * (H0C (c i) N y - n2) *
        ψk k ((c i).φ y)) := by
    rw [← σ.integral_finset_sum σ.s fun k _ => σ.integrable_alpha_H0_test hV h hN (htest k)]
    simp only [HPerimeterData.integral]
    refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
      fun y hy => ?_
    rw [← Finset.mul_sum, hsumS _ ((c i).mapsTo hy)]
  -- each piece is a one-chart identity
  have hpiece : ∀ k ∈ σ.s, σ.integral N (fun i y => codazziPair (c i) N (ψk k) y) =
      (n2 - 2) * σ.integral N (fun i y => alphaC (c i) N y * (H0C (c i) N y - n2) *
        ψk k ((c i).φ y)) := by
    intro k hk
    obtain ⟨L, hL, hLU, hLρ⟩ := hρ.tsupp k hk
    set K' := L ∩ (fun y => ‖(N ((c k).φ y)).1‖) ⁻¹' Ici τ
    have hc : ContinuousOn (fun y => ‖(N ((c k).φ y)).1‖) (c k).U := fun y hy =>
      (continuousAt_normN (hN.chart k) hy).continuousWithinAt
    have hK'c : IsClosed K' :=
      ContinuousOn.preimage_isClosed_of_isClosed (hc.mono hLU) hL.isClosed isClosed_Ici
    have hK' : IsCompact K' := hL.of_isClosed_subset hK'c inter_subset_left
    have hK'U : K' ⊆ (c k).U := fun y hy => hLU hy.1
    have hK'reg : ∀ y ∈ K', (N ((c k).φ y)).1 ≠ 0 := by
      intro y hy h0
      have : τ ≤ ‖(N ((c k).φ y)).1‖ := hy.2
      rw [h0, norm_zero] at this
      linarith
    -- `ψ_k` vanishes on `S` off `φ_k(K')`
    have hψk0 : ∀ p ∈ S, p ∉ (c k).φ '' K' → ψk k p = 0 := by
      intro p hp hpK
      by_cases hρ0 : ρ k p = 0
      · simp [ψk, hρ0]
      · obtain ⟨y, hyL, rfl⟩ := hLρ p (subset_tsupport _ hρ0) hp
        by_cases hlt : ‖(N ((c k).φ y)).1‖ < τ
        · simp [ψk, hψ0 _ hp hlt.le]
        · exact absurd ⟨y, ⟨hyL, not_lt.mp hlt⟩, rfl⟩ hpK
    have hK'img : IsClosed ((c k).φ '' K') :=
      (hK'.image_of_continuousOn ((c k).contDiff.continuousOn.mono hK'U)).isClosed
    have hev0 : ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∉ (c k).φ '' K' →
        (fun z => ψk k ((c i).φ z)) =ᶠ[𝓝 y] fun _ => 0 :=
      fun i y hy hyK => eventually_zero_of_support hK'img hψk0 hy hyK
    have hψk0' : ∀ y ∈ (c k).U, y ∉ K' → ψk k ((c k).φ y) = 0 := fun y hy hyK =>
      hψk0 _ ((c k).mapsTo hy) (σ.not_mem_image_of_not_mem hk hK'U hy hyK)
    have hreg_of : ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∈ (c k).φ '' K' → (N ((c i).φ y)).1 ≠ 0 := by
      rintro i y - ⟨x, hx, hxy⟩
      rw [← hxy]; exact hK'reg x hx
    -- the left side in chart `k`
    have hLk : σ.integral N (fun i y => codazziPair (c i) N (ψk k) y) =
        ∫ y in (c k).U, sigmaHDensity (c k) N cb y * codazziPair (c k) N (ψk k) y ∂cb.addHaar := by
      refine σ.integral_eq_chart_of_trans hV h hN hk hK' hK'U ?_ ?_ ?_
      · intro i _ y hy hm
        exact codazziPair_trans hE (hN.chart i) (hN.chart k) (σ.injOn k hk) hy
          (hreg_of i y hy.1 hm)
          (((hψkC k k).contDiffAt ((c k).isOpen.mem_nhds (trans_mem hy))).differentiableAt
            one_ne_zero)
      · intro i y hy hyK
        exact codazziPair_eq_zero_of_eventually (hev0 i y hy hyK)
      · exact ((continuousOn_sigmaH_codazziPair cb hN (hψkC k) k).mono
          fun y hy => ⟨hK'U hy, hK'reg y hy⟩).integrableOn_compact hK'
    -- the right side in chart `k`
    have hRk : σ.integral N (fun i y => alphaC (c i) N y * (H0C (c i) N y - n2) *
        ψk k ((c i).φ y)) = ∫ y in (c k).U, sigmaHDensity (c k) N cb y *
          (alphaC (c k) N y * (H0C (c k) N y - n2) * ψk k ((c k).φ y)) ∂cb.addHaar := by
      refine σ.integral_eq_chart_of_trans hV h hN hk hK' hK'U ?_ ?_ ?_
      · intro i _ y hy hm
        have hφ := φ_trans hy
        rw [alphaC_trans hy, H0C_trans hE (hN.chart i) (hN.chart k) (σ.injOn k hk) hy
          (hreg_of i y hy.1 hm), hφ]
      · intro i y hy hyK
        rw [show ψk k ((c i).φ y) = 0 from (hev0 i y hy hyK).self_of_nhds, mul_zero]
      · have hr : K' ⊆ {y | y ∈ (c k).U ∧ (N ((c k).φ y)).1 ≠ 0} :=
          fun y hy => ⟨hK'U hy, hK'reg y hy⟩
        exact ((((continuousOn_sigmaHDensity (hN.chart k) cb).mono fun y hy => hy.1).mul
          (((continuousOn_alphaC (hN.chart k)).mul ((continuousOn_H0C hE (hN.chart k)).sub
            continuousOn_const)).mul ((hψkC k k).continuousOn.mono fun y hy => hy.1))).mono
          hr).integrableOn_compact hK'
    rw [hLk, hRk]
    exact integral_codazzi_chart cb cb.addHaar hE (hN.chart k)
      hK' hK'U hK'reg (hψkC k k) hψk0'
  rw [hL, hR, Finset.mul_sum]
  exact Finset.sum_congr rfl hpiece

end HPerimeterData

end Main

end PansuC2
