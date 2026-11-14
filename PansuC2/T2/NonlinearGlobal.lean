/-
T2, step R5 (part 4): **the chart functionals `P_c`, `V_c` along a nonlinear family** (sum over the
charts of `NonlinearChart.lean`).

For a jointly smooth `F : ℝ × (V × ℝ) → V × ℝ` with `F(0, ·) = Id`, `Φ_τ = F(τ, ·)`,
`W = ∂_τΦ|₀ = velF F`, `A = ∂_τ²Φ|₀ = accF F`, and an atlas with `HPerimeterData` and `C¹` unit
normal:
* `τ ↦ P_c(Φ_τ)` is differentiable near `0` and its derivative is differentiable at `0` (`n ≥ 2`),
  `P'(0) = δP[W]`, `P''(0) = d²/ds²|₀ P_c(Id + sW) + δP[A]`;
* `τ ↦ V_c(Φ_τ)` is differentiable everywhere and its derivative is differentiable at `0`,
  `V'(0) = δV[W]`, `V''(0) = d²/ds²|₀ V_c(Id + sW) + δV[A]`.
These generalize `eventually_hasDerivAt_Pc_affFam`, `hasDerivAt_deriv_Pc_affFam`,
`hasDerivAt_Vc_affFam`, `hasDerivAt_deriv_Vc_affFam` from affine to nonlinear families
(CKL-JS Proposition 2.6).
-/
module

public import PansuC2.ChartVariationChar
public import PansuC2.T2.NonlinearChart

@[expose] public section

open Complex Filter Topology Set MeasureTheory Function Module
open scoped ENNReal ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

namespace NL

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set (V × ℝ)}
  {F : ℝ × (V × ℝ) → V × ℝ} {ch : C2Chart E S} (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-! ### Volume densities in jet form -/

lemma vdens_eq_volJ {W : V × ℝ → V × ℝ} (hW : Differentiable ℝ W) (s : ℝ) {y : E}
    (hy : y ∈ ch.U) : vdens ch W b s y = volJ (Jet.jetA W (s, ξ ch b y)) := by
  rw [← cofV_affFam b hW hy, cofV_affFam_jet b hW s hy]

lemma vdensDeriv_eq {W : V × ℝ → V × ℝ} (hW : Differentiable ℝ W) (s : ℝ) {y : E}
    (hy : y ∈ ch.U) :
    vdensDeriv ch W b s y =
      fderiv ℝ volJ (Jet.jetA W (s, ξ ch b y)) (Jet.dir W (ξ ch b y).1 (ξ ch b y).2) := by
  have h1 := hasDerivAt_vdens (ch := ch) (U := W) b s y
  have h2 := Jet.hasDerivAt_jetA_density contDiff_volJ W s (ξ ch b y).1 (ξ ch b y).2
  have e : (fun s => vdens ch W b s y) = fun s => volJ (Jet.jetA W (s, ξ ch b y)) :=
    funext fun s => vdens_eq_volJ b hW s hy
  rw [e] at h1
  exact h1.unique h2

lemma vdensDeriv2_eq {W : V × ℝ → V × ℝ} (hW : Differentiable ℝ W) (s : ℝ) {y : E}
    (hy : y ∈ ch.U) :
    vdensDeriv2 ch W b s y =
      fderiv ℝ (fderiv ℝ volJ) (Jet.jetA W (s, ξ ch b y)) (Jet.dir W (ξ ch b y).1 (ξ ch b y).2)
        (Jet.dir W (ξ ch b y).1 (ξ ch b y).2) := by
  have h1 := hasDerivAt_vdensDeriv (ch := ch) (U := W) b s y
  have h2 := Jet.hasDerivAt_jetA_density' contDiff_volJ W s (ξ ch b y).1 (ξ ch b y).2
  have e : (fun s => vdensDeriv ch W b s y) = fun s =>
      fderiv ℝ volJ (Jet.jetA W (s, ξ ch b y)) (Jet.dir W (ξ ch b y).1 (ξ ch b y).2) :=
    funext fun s => vdensDeriv_eq b hW s hy
  rw [e] at h1
  exact h1.unique h2

/-- At `τ = 0`: `∂_τ v = ∂_s v_{(Id+sW)∘φ}|₀`, `∂_τ² v = ∂_s² v_{(Id+sW)∘φ}|₀ + ∂_s v_{(Id+sA)∘φ}|₀`. -/
lemma volJ_zero_eq (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) {y : E} (hy : y ∈ ch.U) :
    Jet.G1 volJ F (0, ξ ch b y) = vdensDeriv ch (velF F) b 0 y ∧
    Jet.G2 volJ F (0, ξ ch b y) = vdensDeriv2 ch (velF F) b 0 y + vdensDeriv ch (accF F) b 0 y := by
  have hW : Differentiable ℝ (velF F) := (contDiff_velF hF).differentiable (by simp)
  have hA : Differentiable ℝ (accF F) := (contDiff_accF hF).differentiable (by simp)
  obtain ⟨-, e1, e2⟩ := Jet.G_zero (𝒢 := volJ) hF hF0 (ξ ch b y).1 (ξ ch b y).2
  refine ⟨?_, ?_⟩
  · rw [e1, vdensDeriv_eq b hW 0 hy, Jet.jetA_zero]; rfl
  · rw [e2, vdensDeriv2_eq b hW 0 hy, vdensDeriv_eq b hA 0 hy, Jet.jetA_zero, Jet.jetA_zero]; rfl

lemma continuousOn_G {G : ℝ × ((V × ℝ) × (Fin (Module.finrank ℝ V) → V × ℝ)) → ℝ} (hG : Continuous G) :
    ContinuousOn (fun q : ℝ × E => G (q.1, ξ ch b q.2)) (univ ×ˢ ch.U) :=
  hG.comp_continuousOn (continuousOn_fst.prodMk
    ((continuousOn_ξ ch b).comp continuousOn_snd fun _ hq => hq.2))

end NL

namespace HPerimeterData

open NL

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S}
  (σ : HPerimeterData S c) {F : ℝ × (V × ℝ) → V × ℝ}

/-! ### Perimeter -/

/-- **(V1), perimeter, nonlinear family, near `τ = 0`** (`n ≥ 1`). -/
theorem eventually_hasDerivAt_Pc_family (hV : 0 < Module.finrank ℂ V)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {N : V × ℝ → V × ℝ}
    (hN : IsUnitNormal S c N) (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) :
    ∀ᶠ τ₀ in 𝓝 (0 : ℝ), HasDerivAt (fun τ => σ.Pc b (fun p => F (τ, p)))
      (∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) *
        ParamNorm.pd (gF F (c i) b) (gF1 F (c i) b) τ₀ y ∂b.addHaar) τ₀ := by
  have hK : ∀ i ∈ σ.s, ∀ᶠ τ₀ in 𝓝 (0 : ℝ), HasDerivAt
      (fun τ => ∫ y in (c i).U, σ.χ i ((c i).φ y) *
        ‖cofG b ((fun p => F (τ, p)) ∘ (c i).φ) y‖ ∂b.addHaar)
      (∫ y in (c i).U, σ.χ i ((c i).φ y) *
        ParamNorm.pd (gF F (c i) b) (gF1 F (c i) b) τ₀ y ∂b.addHaar) τ₀ := by
    intro i hi
    obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
    exact chart_eventually_hasDerivAt b hV hF hF0 (hN.chart i) (σ.continuous i) (σ.nonneg i) hKc
      hKU hK0
  filter_upwards [(Filter.eventually_all_finset σ.s).mpr hK] with τ₀ hτ₀
  exact HasDerivAt.fun_sum fun i hi => hτ₀ i hi

/-- **(V1)–(V2), perimeter, nonlinear family, second derivative at `0`** (`n ≥ 2`). -/
theorem hasDerivAt_deriv_Pc_family (hn : 2 ≤ Module.finrank ℂ V)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {N : V × ℝ → V × ℝ}
    (hN : IsUnitNormal S c N) (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) :
    HasDerivAt (deriv fun τ => σ.Pc b (fun p => F (τ, p)))
      (∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) *
        (pdens2 (c i) (velF F) b 0 y + pdensDeriv (c i) (accF F) b 0 y) ∂b.addHaar) 0 := by
  have hev := σ.eventually_hasDerivAt_Pc_family (by omega) b hN hF hF0
  have hderiv : (deriv fun τ => σ.Pc b (fun p => F (τ, p))) =ᶠ[𝓝 0] fun τ₀ => ∑ i ∈ σ.s,
      ∫ y in (c i).U, σ.χ i ((c i).φ y) *
        ParamNorm.pd (gF F (c i) b) (gF1 F (c i) b) τ₀ y ∂b.addHaar := by
    filter_upwards [hev] with τ₀ h using h.deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hderiv
  refine HasDerivAt.fun_sum fun i hi => ?_
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  exact chart_hasDerivAt_deriv b hn hF hF0 (hN.chart i) (σ.continuous i) hKc hKU hK0

/-- `P'(0) = δP[W]`. -/
theorem deriv_Pc_family (hV : 0 < Module.finrank ℂ V)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {N : V × ℝ → V × ℝ}
    (hN : IsUnitNormal S c N) (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) :
    HasDerivAt (fun τ => σ.Pc b (fun p => F (τ, p))) (σ.deltaP b (velF F)) 0 := by
  have h0 := (σ.eventually_hasDerivAt_Pc_family hV b hN hF hF0).self_of_nhds
  have hW := σ.hasDerivAt_Pc_affFam hV b hN ((contDiff_velF hF).of_le (by simp))
  rw [deltaP, hW.deriv]
  convert h0 using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  rw [pd_zero_eq b hF hF0 hy]

/-- **`P''(0) = Hess_P(W, W) + δP[A]`** in chart form: the second derivative of `P_c(Φ_τ)` at `0` is
the second derivative along the affine family `Id + sW` plus the first variation along `A`. -/
theorem deriv2_Pc_family (hn : 2 ≤ Module.finrank ℂ V)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {N : V × ℝ → V × ℝ}
    (hN : IsUnitNormal S c N) (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) :
    deriv (deriv fun τ => σ.Pc b (fun p => F (τ, p))) 0 =
      deriv (deriv fun s => σ.Pc b (affFam (velF F) s)) 0 + σ.deltaP b (accF F) := by
  have hV : 0 < Module.finrank ℂ V := by omega
  have hW2 : ContDiff ℝ 2 (velF F) := (contDiff_velF hF).of_le (by simp)
  have hA2 : ContDiff ℝ 2 (accF F) := (contDiff_accF hF).of_le (by simp)
  rw [(σ.hasDerivAt_deriv_Pc_family hn b hN hF hF0).deriv,
    (σ.hasDerivAt_deriv_Pc_affFam hn b hN hW2).deriv, deltaP,
    (σ.hasDerivAt_Pc_affFam hV b hN (hA2.of_le (by norm_num))).deriv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hw : ContinuousOn (fun y => σ.χ i ((c i).φ y)) K :=
    ((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mono hKU
  have hext : ∀ G : E → ℝ, IntegrableOn (fun y => σ.χ i ((c i).φ y) * G y) K b.addHaar →
      IntegrableOn (fun y => σ.χ i ((c i).φ y) * G y) (c i).U b.addHaar := fun G hG =>
    hG.of_forall_sdiff_eq_zero (c i).isOpen.measurableSet fun y hy => by
      rw [hK0 y hy.1 hy.2, zero_mul]
  have h1 : IntegrableOn (fun y => σ.χ i ((c i).φ y) * pdens2 (c i) (velF F) b 0 y)
      (c i).U b.addHaar := by
    refine hext _ ?_
    have hinv := integrableOn_inv_norm_gdens hn (hN.chart i) b hW2 hKc hKU
    have := (family_gdens (ch := c i) b (hW2.of_le (by norm_num)) hKU).integrableOn_p2
      (μ := b.addHaar) hKc hw hinv
    refine this.congr_fun (fun y _ => ?_) hKm
    simp only [ParamNorm.p2, pdens2, rip_eq_real_inner]
  have h2 : IntegrableOn (fun y => σ.χ i ((c i).φ y) * pdensDeriv (c i) (accF F) b 0 y)
      (c i).U b.addHaar := by
    refine hext _ ?_
    have := (family_gdens (ch := c i) b (hA2.of_le (by norm_num)) hKU).integrableOn_pd
      (μ := b.addHaar) hKc hw 0
    refine this.congr_fun (fun y _ => ?_) hKm
    simp only [ParamNorm.pd, pdensDeriv, rip_eq_real_inner]
  rw [← integral_add h1 h2]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y _ => ?_
  ring

/-! ### Volume -/

/-- **(V1), volume, nonlinear family**: `τ ↦ V_c(Φ_τ)` is differentiable everywhere. -/
theorem hasDerivAt_Vc_family (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (hF : ContDiff ℝ ∞ F) (τ₀ : ℝ) :
    HasDerivAt (fun τ => σ.Vc b N (fun p => F (τ, p)))
      (∑ i ∈ σ.s, ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) *
        Jet.G1 volJ F (τ₀, ξ (c i) b y) ∂b.addHaar) τ₀ := by
  have hfun : (fun τ => σ.Vc b N (fun p => F (τ, p))) = fun τ => ∑ i ∈ σ.s, ∫ y in (c i).U,
      (σ.χ i ((c i).φ y) * orientC (c i) N b y) * Jet.G0 volJ F (τ, ξ (c i) b y) ∂b.addHaar := by
    funext τ
    refine Finset.sum_congr rfl fun i _ => ?_
    refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
    rw [cofV_family b hF τ hy]
  rw [hfun]
  refine HasDerivAt.fun_sum fun i hi => ?_
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  have hw : ContinuousOn (fun y => σ.χ i ((c i).φ y) * orientC (c i) N b y) K :=
    (((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mul
      (continuousOn_orientC (hN.chart i) b)).mono hKU
  have hG0 := continuousOn_G (ch := c i) b
    (Jet.contDiff_G0 (m := Module.finrank ℝ V) contDiff_volJ hF).continuous
  have hG1 := continuousOn_G (ch := c i) b
    (Jet.contDiff_G1 (m := Module.finrank ℝ V) contDiff_volJ hF).continuous
  refine hasDerivAt_setIntegral_of_compact (c i).isOpen.measurableSet hKc hKU hw
    (fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]) one_pos
    (fun s _ => ?_) (fun s _ y _ => Jet.hasDerivAt_G0 contDiff_volJ hF s _ _) ?_
  · have h1 : ContinuousOn (fun y : E => ((s, y) : ℝ × E)) K :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (hG0.mono (prod_mono subset_rfl hKU)).comp h1
      (fun y hy => (⟨mem_univ _, hy⟩ : (s, y) ∈ univ ×ˢ K))
  · exact hG1.mono (prod_mono (subset_univ _) hKU)

/-- **(V1)–(V2), volume, nonlinear family, second derivative at `0`.** -/
theorem hasDerivAt_deriv_Vc_family (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (hF : ContDiff ℝ ∞ F) :
    HasDerivAt (deriv fun τ => σ.Vc b N (fun p => F (τ, p)))
      (∑ i ∈ σ.s, ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) *
        Jet.G2 volJ F (0, ξ (c i) b y) ∂b.addHaar) 0 := by
  have hderiv : (deriv fun τ => σ.Vc b N (fun p => F (τ, p))) = fun τ₀ => ∑ i ∈ σ.s,
      ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) *
        Jet.G1 volJ F (τ₀, ξ (c i) b y) ∂b.addHaar := by
    funext τ₀; exact (σ.hasDerivAt_Vc_family b hN hF τ₀).deriv
  rw [hderiv]
  refine HasDerivAt.fun_sum fun i hi => ?_
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  have hw : ContinuousOn (fun y => σ.χ i ((c i).φ y) * orientC (c i) N b y) K :=
    (((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mul
      (continuousOn_orientC (hN.chart i) b)).mono hKU
  have hG1 := continuousOn_G (ch := c i) b
    (Jet.contDiff_G1 (m := Module.finrank ℝ V) contDiff_volJ hF).continuous
  have hG2 := continuousOn_G (ch := c i) b
    (Jet.contDiff_G2 (m := Module.finrank ℝ V) contDiff_volJ hF).continuous
  refine hasDerivAt_setIntegral_of_compact (c i).isOpen.measurableSet hKc hKU hw
    (fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]) one_pos
    (fun s _ => ?_) (fun s _ y _ => Jet.hasDerivAt_G1 contDiff_volJ hF s _ _) ?_
  · have h1 : ContinuousOn (fun y : E => ((s, y) : ℝ × E)) K :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (hG1.mono (prod_mono subset_rfl hKU)).comp h1
      (fun y hy => (⟨mem_univ _, hy⟩ : (s, y) ∈ univ ×ˢ K))
  · exact hG2.mono (prod_mono (subset_univ _) hKU)

/-- `V'(0) = δV[W]`. -/
theorem deriv_Vc_family (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (hF : ContDiff ℝ ∞ F)
    (hF0 : ∀ p, F (0, p) = p) :
    HasDerivAt (fun τ => σ.Vc b N (fun p => F (τ, p))) (σ.deltaV b N (velF F)) 0 := by
  have h0 := σ.hasDerivAt_Vc_family b hN hF 0
  rw [σ.deltaV_eq b hN ((contDiff_velF hF).of_le (by simp))]
  convert h0 using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  rw [(volJ_zero_eq b hF hF0 hy).1]

/-- **`V''(0) = Hess_V(W, W) + δV[A]`** in chart form. -/
theorem deriv2_Vc_family (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (hF : ContDiff ℝ ∞ F)
    (hF0 : ∀ p, F (0, p) = p) :
    deriv (deriv fun τ => σ.Vc b N (fun p => F (τ, p))) 0 =
      deriv (deriv fun s => σ.Vc b N (affFam (velF F) s)) 0 + σ.deltaV b N (accF F) := by
  have hW1 : ContDiff ℝ 1 (velF F) := (contDiff_velF hF).of_le (by simp)
  have hA1 : ContDiff ℝ 1 (accF F) := (contDiff_accF hF).of_le (by simp)
  rw [(σ.hasDerivAt_deriv_Vc_family b hN hF).deriv,
    (σ.hasDerivAt_deriv_Vc_affFam b hN hW1 0).deriv, σ.deltaV_eq b hN hA1,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hw : ContinuousOn (fun y => σ.χ i ((c i).φ y) * orientC (c i) N b y) K :=
    (((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mul
      (continuousOn_orientC (hN.chart i) b)).mono hKU
  have hext : ∀ G : E → ℝ, ContinuousOn G K →
      IntegrableOn (fun y => (σ.χ i ((c i).φ y) * orientC (c i) N b y) * G y)
        (c i).U b.addHaar := fun G hG =>
    ((hw.mul hG).integrableOn_compact hKc).of_forall_sdiff_eq_zero
      (c i).isOpen.measurableSet fun y hy => by
        show σ.χ i ((c i).φ y) * orientC (c i) N b y * G y = 0
        rw [hK0 y hy.1 hy.2, zero_mul, zero_mul]
  have hslice : ∀ s : ℝ, ContinuousOn (fun y : E => ((s, y) : ℝ × E)) K := fun s =>
    (continuous_const.prodMk continuous_id).continuousOn
  have h1 : IntegrableOn (fun y => (σ.χ i ((c i).φ y) * orientC (c i) N b y) *
      vdensDeriv2 (c i) (velF F) b 0 y) (c i).U b.addHaar :=
    hext _ (((continuousOn_vdensDeriv2 (ch := c i) b hW1).mono
      (prod_mono (subset_univ _) hKU)).comp (hslice 0)
      (fun y hy => (⟨mem_univ _, hy⟩ : ((0 : ℝ), y) ∈ univ ×ˢ K)))
  have h2 : IntegrableOn (fun y => (σ.χ i ((c i).φ y) * orientC (c i) N b y) *
      vdensDeriv (c i) (accF F) b 0 y) (c i).U b.addHaar :=
    hext _ (((continuousOn_vdensDeriv (ch := c i) b hA1).mono
      (prod_mono (subset_univ _) hKU)).comp (hslice 0)
      (fun y hy => (⟨mem_univ _, hy⟩ : ((0 : ℝ), y) ∈ univ ×ˢ K)))
  rw [← integral_add h1 h2]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  rw [(volJ_zero_eq b hF hF0 hy).2]
  ring

end HPerimeterData

end PansuC2
