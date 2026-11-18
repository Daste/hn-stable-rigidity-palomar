/-
T2, step R4b: **the second variation of the unit Pansu sphere along fields vanishing near the
poles is the model Jacobi form, and it is nonnegative on the volume constraint.**

For `n ≥ 2`, a global defining function `ρ` of the unit Pansu ball `𝔅` (normal `N = unitN ρ`) and a
`C¹` field `U` vanishing on `∂𝔅 ∩ {|z| < 2δ}`, with the partition `ballPart δ`:
* `hessF_eq_Qmodel`: `Hess_{2n}(U, U) = Q(φ̃)` and `δV[U] = ∫∫ cos^{2n}u φ̃`, where
  `φ̃(u, ζ) = φ_U(ι(u, ζ))` (`pullφ`, jointly `C¹`) is the normal speed in the coordinates `(u, ζ)`
  (CKL-JS Corollary 1.2 on `C¹_c(𝒮_reg)`, CKL-JS (3.6); proof: the local pairing
  (`HPerimeterData.localPairing`, CKL-JS Proposition 2.9), the first variation formula, and the
  meridian chart densities);
* `hessF_nonneg_of_vanishing`: for smooth `U` vanishing on `{|z| < ε}` with `δV[U] = 0`,
  `Hess_{2n}(U, U) ≥ 0` for every atlas and basis (chart independence `Var.hessF_indep`, then
  `Slice.pansu_model_stability`).

The statement in terms of the surface definitions (`perimeterAlong`, `JacobiSpectrum.jacobiForm`)
is `PansuC2.Spectrum.hasDerivAt_energyAlong` (`PansuC2/Spectrum/Bridge.lean`).
-/
module

public import PansuC2.PairingApprox
public import PansuC2.PairingGlobal
public import PansuC2.T1.GaussGreenAux
public import PansuC2.T2.BallPartition
public import PansuC2.T2.CRPoincare
public import PansuC2.T2.HessIndep
public import PansuC2.T2.Invariance
public import PansuC2.T2.MeridArea
public import PansuC2.T2.MeridExt
public import PansuC2.T2.MeridForms
public import PansuC2.T2.MeridIntegral
public import PansuC2.T2.Slice
public import PansuC2.WeakCalculus

@[expose] public section

open Complex Filter Topology Set Function MeasureTheory
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

namespace MB

/-! ### The densities depend on the normal only through its values on `S` -/

section Congr

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (V × ℝ)}

attribute [local instance] InnerProductSpace.complexToReal

lemma jacDens_congr_N {ι : Type*} {c : ι → C2Chart E S} {N N' : V × ℝ → V × ℝ}
    (h : ∀ p ∈ S, N p = N' p) (f g : V × ℝ → ℝ) {i : ι} {y : E} (hy : y ∈ (c i).U) :
    jacDens c N f g i y = jacDens c N' f g i y := by
  have h1 : N ((c i).φ y) = N' ((c i).φ y) := h _ ((c i).mapsTo hy)
  have hν : nuC (c i) N =ᶠ[𝓝 y] nuC (c i) N' := by
    filter_upwards [(c i).isOpen.mem_nhds hy] with x hx
    simp only [nuC, h _ ((c i).mapsTo hx)]
  have ht : tiltC (c i) N =ᶠ[𝓝 y] tiltC (c i) N' := by
    filter_upwards [(c i).isOpen.mem_nhds hy] with x hx
    simp only [tiltC, h _ ((c i).mapsTo hx)]
  simp only [jacDens, gradPair, qC, shapeSqC, shapeForm, ZalphaC, ZuC, uDer, alphaC,
    hν.fderiv_eq, ht.fderiv_eq, hν.eq_of_nhds, ht.eq_of_nhds, h1]

lemma sigmaHDensity_congr_N {ch : C2Chart E S} {N N' : V × ℝ → V × ℝ} {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] (b : Module.Basis ι' ℝ E) {y : E} (h : N (ch.φ y) = N' (ch.φ y)) :
    sigmaHDensity ch N b y = sigmaHDensity ch N' b y := by
  simp only [sigmaHDensity, h]

end Congr

/-! ### Integrals over `∂𝔅` with the partition `ballPart` -/

section Ball

variable {n : ℕ}

attribute [local instance] InnerProductSpace.complexToReal

/-- With `ballPart δ`, an integrand vanishing on `{|z| < 2δ}` is integrated in the meridian chart
alone, with weight `σ_H`. -/
lemma integral_ballPart {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (N : StableRigidity.Heis n → StableRigidity.Heis n)
    (F : Option Bool → EuclideanSpace ℂ (Fin n) → ℝ)
    (hF : ∀ i, ∀ y ∈ (ballAtlas n i).U, ‖((ballAtlas n i).φ y).1‖ < 2 * δ → F i y = 0) :
    (ballPart hδ hδ').integral N F =
      ∫ w in bigDom, sigmaHDensity (ballAtlas n none) N (ballONB n).toBasis w * F none w
        ∂(ballONB n).toBasis.addHaar := by
  simp only [HPerimeterData.integral, HPerimeterData.weight]
  change ∑ i ∈ (Finset.univ : Finset (Option Bool)), _ = _
  rw [Fintype.sum_option, Fintype.sum_bool]
  have hcap : ∀ b : Bool, ∫ y in (ballAtlas n (some b)).U,
      (ballPart hδ hδ').χ (some b) ((ballAtlas n (some b)).φ y) *
        sigmaHDensity (ballAtlas n (some b)) N (ballPart hδ hδ').basis y * F (some b) y
        ∂(ballPart hδ hδ').basis.addHaar = 0 := by
    intro b
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    by_cases hz : ‖((ballAtlas n (some b)).φ y).1‖ < 2 * δ
    · simp [hF _ y hy hz]
    · have : (ballPart hδ hδ').χ (some b) ((ballAtlas n (some b)).φ y) = 0 :=
        ballChi_cap_eq_zero hδ (not_lt.mp hz) b
      simp [this]
  rw [hcap, hcap, add_zero, add_zero]
  refine setIntegral_congr_fun isOpen_bigDom.measurableSet fun w hw => ?_
  by_cases hz : ‖((ballAtlas n none).φ w).1‖ < 2 * δ
  · simp [hF _ w hw hz]
  · have : (ballPart hδ hδ').χ none ((ballAtlas n none).φ w) = 1 :=
      ballChi_none_eq_one hδ (not_lt.mp hz)
    rw [this, one_mul]
    rfl

lemma ballAtlas_none_φ (w : EuclideanSpace ℂ (Fin n)) : (ballAtlas n none).φ w = meridB w :=
  meridChartP_φ w

variable {ρ : StableRigidity.Heis n → ℝ} {O : Set (StableRigidity.Heis n)}

/-- The `σ_H` density of the meridian chart of `∂𝔅` with the normal `unitN ρ`. -/
lemma sigmaH_ball (hD : IsDefFun (StableRigidity.pansuBall n) ρ O) {w : EuclideanSpace ℂ (Fin n)}
    (hw : w ∈ bigDom) :
    sigmaHDensity (ballAtlas n none) (unitN ρ) (ballONB n).toBasis w =
      Real.cos (polarB w).1 ^ (2 * n) / ‖w‖ ^ (2 * n - 1) := by
  rw [sigmaHDensity_congr_N _ (unitN_eq_Nmod hD _ ((ballAtlas n none).mapsTo hw))]
  have h := sigmaH_merid (ballONB n) hw
  rw [finrank_euclideanSpace_fin] at h
  exact h

/-- The Jacobi density in the meridian chart of `∂𝔅`. -/
lemma jacDens_ball (hD : IsDefFun (StableRigidity.pansuBall n) ρ O) {f : StableRigidity.Heis n → ℝ}
    {φ : ℝ → EuclideanSpace ℂ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 (uncurry φ))
    (hf : ∀ w' ∈ bigDom, f (meridB w') = φ (polarB w').1 (polarB w').2)
    {w : EuclideanSpace ℂ (Fin n)} (hw : w ∈ bigDom) :
    jacDens (ballAtlas n) (unitN ρ) f f none w =
      Slice.dU φ (polarB w).1 (polarB w).2 ^ 2 +
        ‖CR.horGrad (φ (polarB w).1) (polarB w).2‖ ^ 2 / Real.cos (polarB w).1 ^ 2 -
        (2 * n - 2) / Real.cos (polarB w).1 ^ 2 * φ (polarB w).1 (polarB w).2 ^ 2 := by
  rw [jacDens_congr_N (unitN_eq_Nmod hD) f f hw]
  have hf' : ∀ w' ∈ bigDom, f ((meridChart (1 : Heis (EuclideanSpace ℂ (Fin n)))).φ w') =
      φ (polarB w').1 (polarB w').2 := fun w' hw' => by
    rw [meridChart_φ, ltr_one]; exact hf w' hw'
  have hg := gradPair_merid (1 : Heis (EuclideanSpace ℂ (Fin n))) hw hφ hf'
  have hq := model_qC_merid (1 : Heis (EuclideanSpace ℂ (Fin n))) hw
  rw [modelNormal_one] at hg hq
  rw [finrank_euclideanSpace_fin] at hq
  have hfw : f ((ballAtlas n none).φ w) = φ (polarB w).1 (polarB w).2 := by
    rw [ballAtlas_none_φ]; exact hf w hw
  simp only [jacDens]
  rw [hfw]
  change gradPair (meridChart 1) Nmod f f w - qC (meridChart 1) Nmod w * _ * _ = _
  rw [hg, hq]
  ring

lemma speedFn_eq_zero_of {N W : StableRigidity.Heis n → StableRigidity.Heis n}
    {p : StableRigidity.Heis n} (h : W p = 0) : speedFn N W p = 0 := by
  simp [speedFn, h, g1pair, Θ, rip]

/-- The first variation formula with `H₀ ≡ 2n`: `δV[U] = ∫_Σ φ_U dσ_H`. -/
lemma deltaV_eq_integral_speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
    {c : ι → C2Chart E (frontier (StableRigidity.pansuBall n))} (σ : HPerimeterData _ c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    {N : StableRigidity.Heis n → StableRigidity.Heis n} (hFV : σ.FirstVariation b N)
    (hH : HZeroEq c N (2 * n)) {U : StableRigidity.Heis n → StableRigidity.Heis n}
    (hU : ContDiff ℝ 1 U) :
    σ.deltaV b N U = σ.integral N (fun i y => speedC (c i) N U y) := by
  have hI : ∀ h : ℝ, σ.integral N (fun i y => (H0C (c i) N y - h) * speedC (c i) N U y) =
      (2 * n - h) * σ.integral N (fun i y => speedC (c i) N U y) := by
    intro h
    simp only [HPerimeterData.integral, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
    by_cases h0 : (N ((c i).φ y)).1 = 0
    · simp [HPerimeterData.weight_eq_zero h0]
    · rw [hH i y hy h0]; ring
  obtain ⟨-, e1⟩ := hFV U hU (2 * n)
  obtain ⟨-, e2⟩ := hFV U hU (2 * n + 1)
  rw [hI] at e1 e2
  linear_combination e1 - e2

/-- `φ̃` vanishes with its derivatives near `(u, ζ)`; hence so does the Jacobi density. -/
lemma jacobiDensity_eq_zero_of_eventually {φ : ℝ → EuclideanSpace ℂ (Fin n) → ℝ} {u : ℝ}
    {ζ : EuclideanSpace ℂ (Fin n)} (h : uncurry φ =ᶠ[𝓝 (u, ζ)] fun _ => 0) (k : ℕ) :
    Slice.jacobiDensity k φ u ζ = 0 := by
  have h0 : φ u ζ = 0 := h.self_of_nhds
  have hu : (fun t => φ t ζ) =ᶠ[𝓝 u] fun _ => 0 :=
    ((Continuous.prodMk_left ζ).tendsto u).eventually h
  have hz : φ u =ᶠ[𝓝 ζ] fun _ => 0 :=
    ((Continuous.prodMk_right u).tendsto ζ).eventually h
  have hd : Slice.dU φ u ζ = 0 := by
    rw [Slice.dU, hu.deriv_eq, deriv_const]
  have hg : gradient (φ u) ζ = 0 := by
    rw [gradient, hz.fderiv_eq, fderiv_const_apply, map_zero]
  simp [Slice.jacobiDensity, CR.horGrad, hd, hg, h0]

variable {ρ : StableRigidity.Heis n → ℝ} {O : Set (StableRigidity.Heis n)}

/-- **R4b, the identity** (CKL-JS Corollary 1.2 on fields vanishing near the poles, with CKL-JS
(3.6) and Corollary 3.2): for `n ≥ 2`, a `C¹` field `U` vanishing on `∂𝔅 ∩ {|z| < 2δ}` has, with the
partition `ballPart δ`, `Hess_{2n}(U, U) = Q(φ̃)` and `δV[U] = ∫_I∫_S cos^{2n}u φ̃`, where
`φ̃ = pullφ φ_U` (jointly `C¹`) is the normal speed `φ_U = speedFn (unitN ρ) U` in the coordinates
`(u, ζ)`. -/
theorem hessF_eq_Qmodel (hn : 2 ≤ n) (hD : IsDefFun (StableRigidity.pansuBall n) ρ O)
    {U : StableRigidity.Heis n → StableRigidity.Heis n} (hU1 : ContDiff ℝ 1 U)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hU0 : ∀ p ∈ frontier (StableRigidity.pansuBall n), ‖p.1‖ < 2 * δ → U p = 0) :
    (ballPart hδ hδ').hessF ((ballPart hδ hδ').cbasis rfl) (unitN ρ) (2 * n) U U =
        Slice.Qmodel (ballONB n).toBasis.addHaar (pullφ (speedFn (unitN ρ) U)) ∧
      (ballPart hδ hδ').deltaV ((ballPart hδ hδ').cbasis rfl) (unitN ρ) U =
        Slice.volModel (ballONB n).toBasis.addHaar (pullφ (speedFn (unitN ρ) U)) ∧
      ContDiff ℝ 1 (uncurry (pullφ (speedFn (unitN ρ) U))) := by
  have hn' : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  haveI : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  set N := unitN ρ with hNdef
  set ε := 2 * δ with hεdef
  have hε : 0 < ε := by positivity
  set σ' := ballPart (n := n) hδ hδ'
  have hfr : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) =
      Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) := rfl
  set b' := σ'.cbasis hfr
  have hN : IsUnitNormal (frontier (StableRigidity.pansuBall n)) (ballAtlas n) N :=
    isUnitNormal_unitN hD _
  have hNS := unitN_eq_Nmod hD
  have hHZ := ballAtlas_HZeroEq_unitN hD
  set f := speedFn N U with hfdef
  -- the local pairing
  set K := frontier (StableRigidity.pansuBall n) ∩ {p : StableRigidity.Heis n | ε ≤ ‖p.1‖}
  have hK : IsCompact K := (isCompact_frontier_pansuBall n).inter_right
    (isClosed_le continuous_const continuous_fst.norm)
  have hKreg : ∀ p ∈ K, (N p).1 ≠ 0 := by
    intro p hp h0
    have h1 : ‖(Nmod p).1‖ = ‖p.1‖ := by simp [Nmod, norm_eJ_smul]
    rw [← hNS p hp.1, h0, norm_zero] at h1
    have := hp.2
    simp only [mem_setOf_eq] at this
    linarith
  have hUK : ∀ p ∈ frontier (StableRigidity.pansuBall n), p ∉ K → U p = 0 := fun p hp hpK =>
    hU0 p hp (by by_contra h; exact hpK ⟨hp, not_lt.mp h⟩)
  have hJ : σ'.hessF b' N (2 * n) U U = σ'.jacobiForm N f f :=
    σ'.localPairing hn' (finrank_real_of_complex _) hfr (isCompact_frontier_pansuBall n) hN
      K hK inter_subset_left hKreg _
      ⟨univ, isOpen_univ, subset_univ _, fun i y hy _ hreg => hHZ i y hy hreg⟩
      U U hU1 hU1 hUK hUK
  -- the volume constraint as an integral
  have hFV := σ'.firstVariation hn' hfr hN
  have hVI := deltaV_eq_integral_speed σ' b' hFV hHZ hU1
  -- `f` near the poles
  have hf0 : ∀ p ∈ (surfP : Set (StableRigidity.Heis n)), ‖p.1‖ < ε → f p = 0 :=
    fun p hp hp' => speedFn_eq_zero_of (hU0 p (by rwa [← surfP_eq_frontier]) hp')
  have hFz : ∀ i, ∀ y ∈ (ballAtlas n i).U, ‖((ballAtlas n i).φ y).1‖ < 2 * δ →
      (fun z => f ((ballAtlas n i).φ z)) =ᶠ[𝓝 y] fun _ => 0 := by
    intro i y hy hz
    have hc : ContinuousAt (fun z => ‖((ballAtlas n i).φ z).1‖) y :=
      ((ballAtlas n i).contDiff.continuousOn.continuousAt
        ((ballAtlas n i).isOpen.mem_nhds hy)).fst.norm
    filter_upwards [hc.eventually (gt_mem_nhds hz), (ballAtlas n i).isOpen.mem_nhds hy]
      with z hz' hzU
    exact speedFn_eq_zero_of (hU0 _ ((ballAtlas n i).mapsTo hzU) hz')
  -- reduction to the meridian chart
  have hint1 := integral_ballPart hδ hδ' N (fun i y => speedC (ballAtlas n i) N U y)
    (fun i y hy hz => (hFz i y hy hz).self_of_nhds)
  have hint2 := integral_ballPart hδ hδ' N (jacDens (ballAtlas n) N f f)
    (fun i y hy hz => jacDens_eq_zero_of_eventually (hFz i y hy hz))
  -- the pull-back
  have hfm : ContDiffOn ℝ 1 (fun w => f (meridB w)) bigDom := by
    have h := contDiffOn_speed_reg (chartNormal_unitN hD (ballAtlas n none)) hU1
    refine (h.mono fun w hw => ⟨hw, ?_⟩).congr fun w _ => by rw [ballAtlas_none_φ]
    rw [hNS _ ((ballAtlas n none).mapsTo hw), ballAtlas_none_φ, Nmod_meridB hw]
    exact Nm_H_ne_zero (abs_polarB_fst_lt hw) (norm_polarB_snd (ne_zero_of_mem_bigDom hw))
  set φ := pullφ f
  have hφ : ContDiff ℝ 1 (uncurry φ) := contDiff_pullφ hε (by linarith) hf0 hfm
  have hfφ : ∀ w ∈ bigDom, f (meridB w) = φ (polarB w).1 (polarB w).2 := fun w hw =>
    (pullφ_polarB hw).symm
  set μ := (ballONB n).toBasis.addHaar
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) - 1 = 2 * n - 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  set a := Real.arccos ε
  have ha : a < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hε
  set δ₀ := (Real.pi / 2 - a) / 2
  have hδ₀ : 0 < δ₀ := by simp only [δ₀]; linarith
  have hzero : ∀ u ζ, ‖ζ‖ = 1 → -(Real.pi / 2) < u → Real.pi / 2 - δ₀ ≤ |u| →
      uncurry φ =ᶠ[𝓝 (u, ζ)] fun _ => 0 := fun u ζ hζ hu hua =>
    pullφ_eventually_zero hε (by linarith) hf0 hζ hu (by simp only [δ₀] at hua; linarith)
  refine ⟨?_, ?_, hφ⟩
  · -- the Jacobi form in `(u, ζ)`
    have e1 := integral_bigDom_polar μ (fun u ζ => Slice.jacobiDensity n φ u ζ)
      (Slice.continuous_jacobiDensity n hφ) hδ₀
      (fun u ζ hζ hu hua => jacobiDensity_eq_zero_of_eventually (hzero u ζ hζ hu hua) n)
    rw [hdim] at e1
    rw [hJ, Slice.Qmodel, finrank_euclideanSpace_fin, ← e1, HPerimeterData.jacobiForm, hint2]
    refine setIntegral_congr_fun isOpen_bigDom.measurableSet fun w hw => ?_
    rw [sigmaH_ball hD hw, jacDens_ball hD hφ hfφ hw]
    have hc := (cos_pos_of_abs_lt (abs_polarB_fst_lt hw)).ne'
    have hpow : Real.cos (polarB w).1 ^ (2 * n) =
        Real.cos (polarB w).1 ^ (2 * n - 2) * Real.cos (polarB w).1 ^ 2 := by
      rw [← pow_add]; congr 1; omega
    simp only [Slice.jacobiDensity]
    rw [hpow]
    field_simp
    ring
  · -- the volume constraint in `(u, ζ)`
    have e1 := integral_bigDom_polar μ (fun u ζ => Real.cos u ^ (2 * n) * φ u ζ)
      ((Real.continuous_cos.comp continuous_fst).pow _ |>.mul hφ.continuous) hδ₀
      (fun u ζ hζ hu hua => by
        rw [show φ u ζ = 0 from (hzero u ζ hζ hu hua).self_of_nhds, mul_zero])
    rw [hdim] at e1
    rw [hVI, hint1, Slice.volModel, finrank_euclideanSpace_fin, ← e1]
    refine setIntegral_congr_fun isOpen_bigDom.measurableSet fun w hw => ?_
    rw [sigmaH_ball hD hw, ← speedFn_comp, ballAtlas_none_φ, ← hfdef, hfφ w hw]
    ring

/-- **R4b**: for `n ≥ 2`, a smooth field `U` vanishing on `{|z| < ε}` with `δV[U] = 0` has
`Hess_{2n}(U, U) ≥ 0`, for every atlas of `∂𝔅` with a partition of unity and every basis
(normal `unitN ρ` of a defining function of `𝔅`). -/
theorem hessF_nonneg_of_vanishing (hn : 2 ≤ n) (hD : IsDefFun (StableRigidity.pansuBall n) ρ O)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*}
    {c : ι → C2Chart E (frontier (StableRigidity.pansuBall n))}
    (σ : HPerimeterData (frontier (StableRigidity.pansuBall n)) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    {U : StableRigidity.Heis n → StableRigidity.Heis n} (hU : ContDiff ℝ ∞ U)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hU0 : ∀ p : StableRigidity.Heis n, ‖p.1‖ < ε → U p = 0)
    (hV : σ.deltaV b (unitN ρ) U = 0) :
    0 ≤ σ.hessF b (unitN ρ) (2 * n) U U := by
  have hn' : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδ' : δ ≤ 1 / 4 := by linarith
  set σ' := ballPart (n := n) hδ hδ'
  set b' := σ'.cbasis rfl
  have hΩ := Inv.isOpen_pansuBall (n := n)
  have hb := Inv.isBounded_pansuBall (n := n)
  -- chart independence
  have hH : σ.hessF b (unitN ρ) (2 * n) U U = σ'.hessF b' (unitN ρ) (2 * n) U U :=
    Var.hessF_indep hn hΩ hb hD σ σ' b b' hU _
  have hV' : σ'.deltaV b' (unitN ρ) U = 0 :=
    (Var.deltaV_indep hΩ hb hD σ' σ b' b hU).trans hV
  obtain ⟨hQ, hvol, hφ⟩ := hessF_eq_Qmodel hn hD (hU.of_le (by simp)) hδ hδ'
    (fun p _ hp => hU0 p (by rw [hδdef] at hp; linarith))
  rw [hV'] at hvol
  rw [hH, hQ]
  exact Slice.pansu_model_stability _ hn' hφ hvol.symm

end Ball

end MB

end PansuC2
