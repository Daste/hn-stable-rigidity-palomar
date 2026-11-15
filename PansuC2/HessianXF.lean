/-
**CKL-RIG Proposition 4.6** for `C²` hypersurfaces:

  `F·LF ∈ L¹(σ_H)` and `Hess(X_F, X_F) = ∫_Σ F LF dσ_H` (`hessF_testField`),

for every `C¹` field `X_F` with normalized speed `F(α)` on `Σ_reg`, `LF = −cos²u q − 2|∇^H_Σ u|²`
(CKL-RIG Proposition 3.3). Proof as in the source:
* tangential invariance of Hess_h (`hessF_congr_normal`) replaces `X_F` by `V_F` (`fieldV`), which has the same normal
  component on `Σ` (`g1pair_fieldV`, `g1pair_XFExt` / the speed hypothesis, density of `Σ_reg`);
* the partition `V_F = υV_F + (1 − υ)V_F`, `υ = 1` on `{|N_H| ≤ 1/8}`, `υ = 0` on `{|N_H| ≥ 1/4}`
  (the source's partition subordinate to characteristic and noncharacteristic charts, done with cut-offs
  in `|N_H|` instead of charts);
* `υV_F = υ a T` near `Σ_char` (`a = 𝖦(N_T)`): the Hessian of vertical fields gives
  `Hess(υ a T, κ a T) = ∫ α²⟨∇(υa), ∇a⟩`, and CKL-RIG Lemma B.1, with the weak identity
  `div(α²∇a) = −α LF` on `Σ_reg` (from `𝒥(αa, αψ) − 𝒥(α, aαψ) = ∫α²⟨∇a,∇ψ⟩`, CKL-RIG Proposition 3.3 and CKL-RIG Proposition 3.3),
  turns it into `∫ υ F LF` (`hessF_vertical_part`);
* `(1 − υ)V_F` is supported in `Σ_reg`: CKL-JS Proposition 2.9 and CKL-RIG Proposition 3.3 give `∫ (1 − υ) F LF`
  (`hessF_regular_part`).
-/
module

public import PansuC2.DivergenceChartwise
public import PansuC2.HessianXFField
public import PansuC2.NormalExtension
public import PansuC2.PairingApprox
public import PansuC2.PairingGlobal
public import PansuC2.TangentialGlobal
public import PansuC2.TranslationC3
public import PansuC2.WeakLF

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-- `υ = 1 − ψ(8|N̄_H|)`: `1` on `{|N̄_H| ≤ 1/8}`, `0` on `{|N̄_H| ≥ 1/4}`. -/
def upsF (Nb : V × ℝ → V × ℝ) (p : V × ℝ) : ℝ := 1 - ambCut Nb (1 / 8) p

lemma contDiff_upsF {Nb : V × ℝ → V × ℝ} (hNb : ContDiff ℝ 1 Nb) : ContDiff ℝ 1 (upsF Nb) :=
  contDiff_const.sub (contDiff_ambCut hNb (by norm_num))

/-- Germs along a chart determine `⟨∇f, ∇g⟩` (second slot). -/
lemma gradPair_congr_right {ch : C2Chart E S} {N : V × ℝ → V × ℝ} {f g g' : V × ℝ → ℝ} {y : E}
    (h : (fun z => g (ch.φ z)) =ᶠ[𝓝 y] fun z => g' (ch.φ z)) :
    gradPair ch N f g y = gradPair ch N f g' y := by
  simp only [gradPair, horDer, h.fderiv_eq]

lemma IsRegC1.mul {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ} {f g : V × ℝ → ℝ}
    (hf : IsRegC1 c N f) (hg : IsRegC1 c N g) : IsRegC1 c N (fun p => f p * g p) :=
  fun i => (hf i).mul (hg i)

lemma isRegC1_of_contDiff {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ} {f : V × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) : IsRegC1 c N f := fun i =>
  (hf.comp_contDiffOn ((c i).contDiff.of_le (by norm_num))).mono fun _ hy => hy.1

lemma continuous_gradH {a : V × ℝ → ℝ} (ha : ContDiff ℝ 1 a) : Continuous (gradH a) := by
  have hh : ∀ X : V, Continuous fun p : V × ℝ => hor p X := fun X =>
    continuous_const.prodMk ((Complex.continuous_re.comp
      ((continuous_fst.const_smul I).inner continuous_const)).neg)
  exact continuous_finsetSum _ fun k _ =>
    ((ha.continuous_fderiv one_ne_zero).clm_apply (hh _)).smul continuous_const

lemma norm_projH_le (M : V × ℝ) (x : V) : ‖(projH M x : V)‖ ≤ 2 * ‖x‖ := by
  rw [projH_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖M.1‖)]
  by_cases h0 : ‖M.1‖ = 0
  · rw [h0]; simp; linarith [norm_nonneg x]
  · have hp : 0 < ‖M.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hcs := abs_rip_le x M.1
    have : |rip x M.1| / ‖M.1‖ ^ 2 * ‖M.1‖ ≤ ‖x‖ := by
      rw [div_mul_eq_mul_div, pow_two, ← div_div, mul_div_assoc,
        div_self h0, mul_one, div_le_iff₀ hp]
      exact hcs
    linarith

lemma norm_hor_le' (p : V × ℝ) (X : V) : ‖hor p X‖ ≤ (1 + ‖p.1‖) * ‖X‖ := by
  rw [hor, Prod.norm_def]
  refine max_le (by linear_combination mul_nonneg (norm_nonneg p.1) (norm_nonneg X)) ?_
  rw [Real.norm_eq_abs, abs_neg]
  have := abs_rip_le (I • p.1) X
  rw [norm_smul, norm_I, one_mul] at this
  linarith [norm_nonneg p.1, norm_nonneg X]

namespace HPerimeterData

variable {ι : Type*} {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma integral_neg (f : ι → E → ℝ) :
    σ.integral N (fun i y => -f i y) = -σ.integral N f := by
  simp only [integral, mul_neg, MeasureTheory.integral_neg, Finset.sum_neg_distrib]

/-- `υ V_F = υ a T` on `Σ`. -/
lemma ups_fieldV_eq {Nb : V × ℝ → V × ℝ} (hNbS : ∀ p ∈ S, Nb p = N p) {p : V × ℝ} (hp : p ∈ S) :
    upsF Nb p • fieldV Nb p = vertF (fun q => upsF Nb q * aF Nb q) p := by
  by_cases h0 : upsF Nb p = 0
  · simp [vertF, h0]
  · have hlt : ‖(Nb p).1‖ < 1 / 4 := by
      by_contra hge
      push Not at hge
      exact h0 (by rw [upsF, ambCut_eq_one (by norm_num) (by linarith), sub_self])
    have hz : ambCut Nb (1 / 3) p = 0 := ambCut_eq_zero (by norm_num) (by linarith)
    simp only [fieldV, vertF, fieldB, kapF, hz, sub_zero, one_mul, Pi.add_apply]
    rw [zero_smul, add_zero, smul_smul]

/-- **The vertical part** of CKL-RIG Proposition 4.6: `Hess(υ V_F, V_F) = ∫ υ F LF dσ_H`. -/
theorem hessF_vertical_part (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) {hh : ℝ}
    (hH : HZeroEq c N hh) {Nb : V × ℝ → V × ℝ} (hNb : ContDiff ℝ 1 Nb)
    (hNbS : ∀ p ∈ S, Nb p = N p) :
    σ.hessF (σ.cbasis h) N hh (fun p => upsF Nb p • fieldV Nb p) (fieldV Nb) =
      σ.integral N fun i y => upsF Nb ((c i).φ y) * (FC (c i) N y * LFC (c i) N y) := by
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  have hV : 0 < Module.finrank ℂ V := by omega
  have hNbc : Continuous Nb := hNb.continuous
  set a := aF Nb
  set υ := upsF Nb
  have ha : ContDiff ℝ 1 a := contDiff_aF hNb
  have hυ : ContDiff ℝ 1 υ := contDiff_upsF hNb
  have hυa : ContDiff ℝ 1 (fun p => υ p * a p) := hυ.mul ha
  have hκa : ContDiff ℝ 1 (fun p => kapF Nb p * a p) := (contDiff_kapF hNb).mul ha
  have hφc : ∀ i, ∀ y ∈ (c i).U, ContinuousAt (c i).φ y := fun i y hy =>
    (c i).contDiff.continuousOn.continuousAt ((c i).isOpen.mem_nhds hy)
  -- `Nb` along a chart
  have hNbφ : ∀ i, ∀ y ∈ (c i).U, ∀ᶠ z in 𝓝 y, Nb ((c i).φ z) = N ((c i).φ z) := by
    intro i y hy
    filter_upwards [(c i).isOpen.mem_nhds hy] with z hz
    exact hNbS _ ((c i).mapsTo hz)
  -- `υ = 0` near chart points with `|N_H| > 1/4`, `ambCut (1/3) = 0` near points with `|N_H| < 1/3`
  have hυ0 : ∀ i, ∀ y ∈ (c i).U, 1 / 4 < ‖(Nb ((c i).φ y)).1‖ →
      ∀ᶠ z in 𝓝 y, υ ((c i).φ z) = 0 := by
    intro i y hy hlt
    have := (hφc i y hy).eventually (ambCut_eventually_one hNbc (τ := 1 / 8) (by norm_num)
      (by linarith))
    filter_upwards [this] with z hz
    simp only [υ, upsF, hz, sub_self]
  have hB0 : ∀ i, ∀ y ∈ (c i).U, ‖(Nb ((c i).φ y)).1‖ < 1 / 3 →
      ∀ᶠ z in 𝓝 y, ambCut Nb (1 / 3) ((c i).φ z) = 0 := fun i y hy hlt =>
    (hφc i y hy).eventually (ambCut_eventually_zero hNbc (by norm_num) hlt)
  -- Step 1: `Hess(υV, V) = Hess(υ a T, κ a T)`
  have e1 : σ.hessF b N hh (fun p => υ p • fieldV Nb p) (fieldV Nb) =
      σ.hessF b N hh (vertF fun p => υ p * a p) (fieldV Nb) := by
    refine σ.hessF_congr_left_chart hh fun i y hy => Or.inl ?_
    filter_upwards [(c i).isOpen.mem_nhds hy] with z hz
    exact ups_fieldV_eq hNbS ((c i).mapsTo hz)
  have e2 : σ.hessF b N hh (vertF fun p => υ p * a p) (fieldV Nb) =
      σ.hessF b N hh (vertF fun p => υ p * a p) (vertF fun p => kapF Nb p * a p) := by
    refine σ.hessF_congr_right_chart hh fun i y hy => ?_
    by_cases hlt : ‖(Nb ((c i).φ y)).1‖ < 1 / 3
    · left
      filter_upwards [hB0 i y hy hlt] with z hz
      simp only [fieldV, fieldB, Pi.add_apply, Function.comp_apply, hz, zero_smul, add_zero]
      rfl
    · right
      filter_upwards [hυ0 i y hy (by linarith [not_lt.mp hlt])] with z hz
      simp [vertF, hz]
  -- Step 2: the Hessian of vertical fields and the field `Y = α² ∇a`
  set Y := alphaGradField N a
  have e3 : σ.hessF b N hh (vertF fun p => υ p * a p) (vertF fun p => kapF Nb p * a p) =
      σ.integral N fun i y => dirDer (c i) Y (fun p => υ p * a p) y := by
    rw [σ.hessF_vertical h hN hh hυa hκa]
    refine σ.integral_congr_reg fun i _ y hy hreg => ?_
    rw [dirDer_alphaGradField hE (hN.chart i) hy (ha.differentiable one_ne_zero _), alphaFn_comp]
    congr 1
    rw [gradPair_comm]
    by_cases hlt : ‖(Nb ((c i).φ y)).1‖ < 1 / 3
    · rw [gradPair_comm, gradPair_comm a]
      refine gradPair_congr_right ?_
      filter_upwards [hB0 i y hy hlt] with z hz
      simp only [kapF, hz, sub_zero, one_mul]
    · have h0 : (fun z => (fun p => υ p * a p) ((c i).φ z)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hυ0 i y hy (by linarith [not_lt.mp hlt])] with z hz
        simp [hz]
      rw [gradPair_eq_zero_of_eventually h0, gradPair_eq_zero_of_eventually h0]
  -- Step 3: the weak divergence of `Y` and CKL-RIG Lemma B.1
  set Fd : ι → E → ℝ := fun i y =>
    -((υ ((c i).φ y) * a ((c i).φ y)) * (alphaFn N ((c i).φ y) * LFC (c i) N y))
  have hFLF := σ.integrable_FLF hV h hN
  -- `a α = F` where `υ ≠ 0`
  have haF : ∀ i, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 → ‖(N ((c i).φ y)).1‖ < 2 / 3 →
      a ((c i).φ y) * alphaFn N ((c i).φ y) = FC (c i) N y := by
    intro i y hy hreg hlt
    have hu := hN.unit _ ((c i).mapsTo hy)
    have hn : ‖(N ((c i).φ y)).1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    have h1 := snd_mul_aF hu hlt
    rw [← FFn_comp (hN.chart i) hy hreg, FFn, alphaFn, tan_tiltOf_eq hu, ← tan_tiltOf_eq hu,
      ← PhiN_div hu hreg, ← h1, tan_tiltOf_eq hu]
    simp only [a, aF, hNbS _ ((c i).mapsTo hy)]
    field_simp
  have hFd : σ.Integrable N Fd := by
    have hm := Integrable.mul_comp σ hS hFLF (w := fun p => -υ p) hυ.continuous.neg
    refine Integrable.congr_reg σ hm fun i _ y hy hreg => ?_
    simp only [Fd]
    by_cases h0 : υ ((c i).φ y) = 0
    · simp [h0]
    · have hlt : ‖(N ((c i).φ y)).1‖ < 2 / 3 := by
        by_contra hge
        push Not at hge
        refine h0 ?_
        simp only [υ, upsF]
        rw [ambCut_eq_one (by norm_num) (by rw [hNbS _ ((c i).mapsTo hy)]; linarith), sub_self]
      rw [← haF i y hy hreg hlt]
      ring
  have hYb : ∃ C, ∀ p ∈ S, ‖Y p‖ * ‖(N p).1‖ ≤ C := by
    obtain ⟨BN, hBN⟩ := hS.exists_bound_of_continuousOn (hNb.continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn continuous_fst.continuousOn
    obtain ⟨Cg, hCg0, hCg⟩ := exists_deriv_gVc_bound
    set m : ℝ := (Module.finrank ℝ V : ℝ)
    set C := 2 * m * Cg * max BN 0 * (1 + max R 0)
    refine ⟨C, fun p hp => ?_⟩
    have hu := hN.unit p hp
    have hNp := hNbS p hp
    have hT1 : |(N p).2| ≤ 1 := by
      exact (sq_le_one_iff_abs_le_one _).mp (by linarith [sq_nonneg ‖(N p).1‖])
    have hsq : Real.sqrt (1 - (N p).2 ^ 2) = ‖(N p).1‖ := by
      rw [show 1 - (N p).2 ^ 2 = ‖(N p).1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
    -- the derivative of `a`
    have hda : ∀ v, fderiv ℝ a p v = dgVc (Nb p).2 * (fderiv ℝ Nb p v).2 := by
      intro v
      have h1 : HasFDerivAt (fun q => (Nb q).2) ((ContinuousLinearMap.snd ℝ V ℝ).comp
          (fderiv ℝ Nb p)) p :=
        (hasFDerivAt_snd).comp p ((hNb.differentiable one_ne_zero p).hasFDerivAt)
      have h2 := (hasDerivAt_gVc (Nb p).2).comp_hasFDerivAt p h1
      rw [show a = gVc ∘ fun q => (Nb q).2 from rfl, h2.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul]
    have hBNp : ‖fderiv ℝ Nb p‖ ≤ max BN 0 := (hBN p hp).trans (le_max_left _ _)
    have hRp : ‖p.1‖ ≤ max R 0 := (hR p hp).trans (le_max_left _ _)
    have hgr : ‖gradH a p‖ ≤ m * (Cg * ‖(N p).1‖ * max BN 0 * (1 + max R 0)) := by
      have hk : ∀ k, ‖fderiv ℝ a p (hor p (eV k)) • (eV k : V)‖ ≤
          Cg * ‖(N p).1‖ * max BN 0 * (1 + max R 0) := by
        intro k
        rw [norm_smul, norm_eV, mul_one, hda, Real.norm_eq_abs, abs_mul]
        have e1 : |dgVc (Nb p).2| ≤ Cg * ‖(N p).1‖ := by
          rw [hNp, ← hsq]; exact hCg _ hT1
        have e2 : |(fderiv ℝ Nb p (hor p (eV k))).2| ≤ max BN 0 * (1 + max R 0) := by
          rw [← Real.norm_eq_abs]
          refine (norm_snd_le _).trans (((fderiv ℝ Nb p).le_opNorm _).trans ?_)
          refine mul_le_mul hBNp ((norm_hor_le' p _).trans ?_) (norm_nonneg _) (le_max_right _ _)
          rw [norm_eV, mul_one]; linarith
        calc |dgVc (Nb p).2| * |(fderiv ℝ Nb p (hor p (eV k))).2| ≤
            (Cg * ‖(N p).1‖) * (max BN 0 * (1 + max R 0)) :=
              mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      calc ‖gradH a p‖ ≤ ∑ k, ‖fderiv ℝ a p (hor p (eV k)) • (eV k : V)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (Module.finrank ℝ V), Cg * ‖(N p).1‖ * max BN 0 * (1 + max R 0) :=
            Finset.sum_le_sum fun k _ => hk k
        _ = _ := by simp [m]
    by_cases h0 : (N p).1 = 0
    · rw [h0, norm_zero, mul_zero]; positivity
    · have hn : 0 < ‖(N p).1‖ := norm_pos_iff.mpr h0
      have hα : alphaFn N p ^ 2 = (N p).2 ^ 2 / ‖(N p).1‖ ^ 2 := by
        rw [alphaFn, tan_tiltOf_eq hu, div_pow]
      have hY : ‖Y p‖ ≤ (N p).2 ^ 2 / ‖(N p).1‖ ^ 2 *
          (2 * (m * (Cg * ‖(N p).1‖ * max BN 0 * (1 + max R 0)))) := by
        simp only [Y, alphaGradField]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hα]
        exact mul_le_mul_of_nonneg_left ((norm_projH_le _ _).trans (by linarith)) (by positivity)
      have hT2 : (N p).2 ^ 2 ≤ 1 := by linarith [sq_nonneg ‖(N p).1‖]
      calc ‖Y p‖ * ‖(N p).1‖ ≤ (N p).2 ^ 2 / ‖(N p).1‖ ^ 2 *
            (2 * (m * (Cg * ‖(N p).1‖ * max BN 0 * (1 + max R 0)))) * ‖(N p).1‖ :=
            mul_le_mul_of_nonneg_right hY (norm_nonneg _)
        _ = (N p).2 ^ 2 * C := by simp only [C]; field_simp
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right hT2 (by positivity)
        _ = C := one_mul C
  have hYc : ∀ i, ContinuousOn (fun y => Y ((c i).φ y))
      {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} := by
    intro i y hy
    have hop := (isOpen_reg (hN.chart i)).mem_nhds hy
    have h1 : ContinuousAt (fun y => alphaFn N ((c i).φ y)) y :=
      (continuousOn_alphaC (hN.chart i)).continuousAt hop
    have hM : ContinuousAt (fun y => N ((c i).φ y)) y :=
      (hN.contDiff i).continuousOn.continuousAt ((c i).isOpen.mem_nhds hy.1)
    have hg : ContinuousAt (fun y => gradH a ((c i).φ y)) y :=
      (continuous_gradH ha).continuousAt.comp (hφc i y hy.1)
    have hn0 : ‖(N ((c i).φ y)).1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy.2)
    have hr : ContinuousAt (fun y => rip (gradH a ((c i).φ y)) (N ((c i).φ y)).1) y :=
      Complex.continuous_re.continuousAt.comp (hg.inner hM.fst)
    refine ContinuousAt.continuousWithinAt ?_
    have e : (fun y => Y ((c i).φ y)) = fun y => alphaFn N ((c i).φ y) ^ 2 •
        (gradH a ((c i).φ y) - (rip (gradH a ((c i).φ y)) (N ((c i).φ y)).1 /
          ‖(N ((c i).φ y)).1‖ ^ 2) • (N ((c i).φ y)).1) := by
      funext z; simp only [Y, alphaGradField, projH_apply]
    rw [e]
    exact (h1.pow 2).smul (hg.sub ((hr.div (hM.fst.norm.pow 2) hn0).smul hM.fst))
  have hdiv : ∀ τ > 0, σ.integral N (fun i y => dirDer (c i) Y
      (fun p => (υ p * a p) * cutoff N τ p) y) =
      -σ.integral N (fun i y => cutoff N τ ((c i).φ y) * Fd i y) := by
    intro τ hτ
    set ψ' : V × ℝ → ℝ := fun p => (υ p * a p) * cutoff N τ p
    have hψ' : IsRegTest c N ψ' := by
      refine ⟨fun i y hy => ?_, τ, hτ, fun p _ hle => ?_⟩
      · exact (((hυa.contDiffAt).comp y ((((c i).contDiff.of_le (by norm_num)).contDiffAt
          ((c i).isOpen.mem_nhds hy)))).mul (contDiffAt_cutoff (hN.chart i) hτ hy)).contDiffWithinAt
      · simp [ψ', cutoff_eq_zero hτ hle]
    have hg₁ : IsRegTest c N (fun p => alphaFn N p * ψ' p) := hψ'.mul_left hN (isRegC1_alphaFn hN)
    have hg₂ : IsRegTest c N (fun p => a p * (alphaFn N p * ψ' p)) :=
      hg₁.mul_left hN (isRegC1_of_contDiff ha)
    have hf₁ : IsRegC1 c N (fun p => alphaFn N p * a p) :=
      (isRegC1_alphaFn hN).mul (isRegC1_of_contDiff ha)
    have i1 := σ.integrable_jacDens hV hE hN hf₁ hg₁
    have i2 := σ.integrable_jacDens hV hE hN (isRegC1_alphaFn hN) hg₂
    have hlin := σ.integral_lincomb (N := N) (k := fun i y => dirDer (c i) Y ψ' y) 1 (-1) 0 i1 i2 i1
      fun i _ y hy hreg => by
        have hψd : DifferentiableAt ℝ (fun z => ψ' ((c i).φ z)) y :=
          ((hψ'.1 i).contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt one_ne_zero
        have had : DifferentiableAt ℝ (fun z => a ((c i).φ z)) y :=
          (ha.differentiable one_ne_zero _).comp y
            (((c i).contDiff.contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt (by norm_num))
        have e1 := jacDens_alpha_mul_sub hN hy hreg had hψd
        rw [dirDer_alphaGradField hE (hN.chart i) hy (ha.differentiable one_ne_zero _)]
        linarith
    have hα0 := σ.jacobiForm_alpha_eq_zero_C3 hn hE hS hN hH hg₂
    have hF : σ.jacobiForm N (fun p => alphaFn N p * a p) (fun p => alphaFn N p * ψ' p) =
        σ.jacobiForm N (FFn N) (fun p => alphaFn N p * ψ' p) := by
      refine σ.integral_congr_reg fun i _ y hy hreg => ?_
      by_cases hlt : ‖(N ((c i).φ y)).1‖ < 2 / 3
      · refine jacDens_congr_left ?_
        have hc : ContinuousAt (fun z => ‖(N ((c i).φ z)).1‖) y := continuousAt_normN (hN.chart i) hy
        filter_upwards [(isOpen_reg (hN.chart i)).mem_nhds ⟨hy, hreg⟩,
          hc.eventually (gt_mem_nhds hlt)] with z hz hz'
        rw [mul_comm, haF i z hz.1 hz.2 hz', FFn_comp (hN.chart i) hz.1 hz.2]
      · have h0 : (fun z => (fun p => alphaFn N p * ψ' p) ((c i).φ z)) =ᶠ[𝓝 y] fun _ => 0 := by
          have hgt : 1 / 4 < ‖(Nb ((c i).φ y)).1‖ := by
            rw [hNbS _ ((c i).mapsTo hy)]; linarith [not_lt.mp hlt]
          filter_upwards [hυ0 i y hy hgt] with z hz
          simp [ψ', hz]
        rw [jacDens_eq_zero_of_eventually h0, jacDens_eq_zero_of_eventually h0]
    have hLF := σ.jacobiForm_FFn hn hE hS hN hH hg₁
    rw [hlin]
    simp only [jacobiForm] at hα0 hF hLF ⊢
    rw [hα0, hF, hLF, ← integral_neg]
    have e : σ.integral N (fun i y => LFC (c i) N y * (alphaFn N ((c i).φ y) * ψ' ((c i).φ y))) =
        σ.integral N (fun i y => -(cutoff N τ ((c i).φ y) * Fd i y)) :=
      σ.integral_congr_reg fun i _ y _ _ => by simp only [ψ', Fd]; ring
    rw [← e]
    ring
  have e4 := σ.divergence_extension_cut_chart hn h hN (Y := Y) (fun p _ => alphaGradField_mem a p)
    hYc hYb (ψ := fun p => υ p * a p) (fun i => hυa.comp_contDiffOn
      ((c i).contDiff.of_le (by norm_num))) hFd hdiv
  rw [e1, e2, e3, e4]
  have hneg := σ.integral_lincomb (N := N) (k := fun i y => υ ((c i).φ y) * (FC (c i) N y *
    LFC (c i) N y)) (-1) 0 0 hFd hFd hFd fun i _ y hy hreg => by
      simp only [Fd]
      by_cases h0 : υ ((c i).φ y) = 0
      · simp [h0]
      · have hlt : ‖(N ((c i).φ y)).1‖ < 2 / 3 := by
          by_contra hge
          push Not at hge
          refine h0 ?_
          simp only [υ, upsF]
          rw [ambCut_eq_one (by norm_num) (by rw [hNbS _ ((c i).mapsTo hy)]; linarith), sub_self]
        rw [← haF i y hy hreg hlt]
        ring
  rw [hneg]
  ring

/-- **The regular part** of CKL-RIG Proposition 4.6: `(1 − υ)V_F` is supported in `Σ_reg`, and
CKL-JS Proposition 2.9 with CKL-RIG Proposition 3.3 gives `Hess((1 − υ)V_F, V_F) = ∫ (1 − υ) F LF dσ_H`. -/
theorem hessF_regular_part (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) {hh : ℝ}
    (hH : HZeroEq c N hh) {Nb : V × ℝ → V × ℝ} (hNb : ContDiff ℝ 1 Nb)
    (hNbS : ∀ p ∈ S, Nb p = N p) :
    σ.hessF (σ.cbasis h) N hh (fun p => ambCut Nb (1 / 8) p • fieldV Nb p) (fieldV Nb) =
      σ.integral N fun i y => LFC (c i) N y * (FFn N ((c i).φ y) * ambCut Nb (1 / 8) ((c i).φ y)) := by
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  have hNbc : Continuous Nb := hNb.continuous
  set V' := fieldV Nb
  have hV' : ContDiff ℝ 1 V' := contDiff_fieldV hNb
  set W₁ : V × ℝ → V × ℝ := fun p => ambCut Nb (1 / 8) p • V' p
  set W₂ : V × ℝ → V × ℝ := fun p => ambCut Nb (1 / 20) p • V' p
  have hW₁ : ContDiff ℝ 1 W₁ := (contDiff_ambCut hNb (by norm_num)).smul hV'
  have hW₂ : ContDiff ℝ 1 W₂ := (contDiff_ambCut hNb (by norm_num)).smul hV'
  have hφc : ∀ i, ∀ y ∈ (c i).U, ContinuousAt (c i).φ y := fun i y hy =>
    (c i).contDiff.continuousOn.continuousAt ((c i).isOpen.mem_nhds hy)
  have hcut0 : ∀ i, ∀ y ∈ (c i).U, ‖(Nb ((c i).φ y)).1‖ < 1 / 8 →
      ∀ᶠ z in 𝓝 y, ambCut Nb (1 / 8) ((c i).φ z) = 0 := fun i y hy hlt =>
    (hφc i y hy).eventually (ambCut_eventually_zero hNbc (by norm_num) hlt)
  have hζ1 : ∀ i, ∀ y ∈ (c i).U, 1 / 8 ≤ ‖(Nb ((c i).φ y)).1‖ →
      ∀ᶠ z in 𝓝 y, ambCut Nb (1 / 20) ((c i).φ z) = 1 := fun i y hy hle =>
    (hφc i y hy).eventually (ambCut_eventually_one hNbc (by norm_num) (by linarith))
  -- Step 1: `Hess(W₁, V) = Hess(W₁, W₂)`
  have e1 : σ.hessF b N hh W₁ V' = σ.hessF b N hh W₁ W₂ := by
    refine σ.hessF_congr_right_chart hh fun i y hy => ?_
    by_cases hlt : ‖(Nb ((c i).φ y)).1‖ < 1 / 8
    · right
      filter_upwards [hcut0 i y hy hlt] with z hz
      simp only [Function.comp_apply, W₁, hz, zero_smul, Pi.zero_apply]
    · left
      filter_upwards [hζ1 i y hy (not_lt.mp hlt)] with z hz
      simp only [Function.comp_apply, W₂, hz, one_smul]
  -- Step 2: CKL-JS Proposition 2.9 on `𝒦 = Σ ∩ {|N̄_H| ≥ 1/20}`
  set K : Set (V × ℝ) := S ∩ {p | 1 / 20 ≤ ‖(Nb p).1‖}
  have hK : IsCompact K := hS.inter_right (isClosed_le continuous_const hNbc.fst.norm)
  have hKS : K ⊆ S := inter_subset_left
  have hKreg : ∀ p ∈ K, (N p).1 ≠ 0 := by
    intro p hp h0
    have := hp.2
    simp only [mem_ofPred_eq, hNbS p hp.1, h0, norm_zero] at this
    norm_num at this
  have hW₁0 : ∀ p ∈ S, p ∉ K → W₁ p = 0 := by
    intro p hp hpK
    have hlt : ‖(Nb p).1‖ < 1 / 20 := by by_contra hc; exact hpK ⟨hp, not_lt.mp hc⟩
    simp only [W₁, ambCut_eq_zero (show (0 : ℝ) < 1 / 8 by norm_num)
      (by linarith : ‖(Nb p).1‖ ≤ 1 / 8), zero_smul]
  have hW₂0 : ∀ p ∈ S, p ∉ K → W₂ p = 0 := by
    intro p hp hpK
    have hlt : ‖(Nb p).1‖ < 1 / 20 := by by_contra hc; exact hpK ⟨hp, not_lt.mp hc⟩
    simp only [W₂, ambCut_eq_zero (show (0 : ℝ) < 1 / 20 by norm_num) hlt.le, zero_smul]
  have hO : ∃ O : Set (V × ℝ), IsOpen O ∧ K ⊆ O ∧
      ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∈ O → (N ((c i).φ y)).1 ≠ 0 → H0C (c i) N y = hh :=
    ⟨univ, isOpen_univ, subset_univ _, fun i y hy _ hreg => hH i y hy hreg⟩
  have e2 := σ.localPairing hn hE h hS hN K hK hKS hKreg hh hO W₁ W₂ hW₁ hW₂ hW₁0 hW₂0
  -- Step 3: the speeds
  have hsp : ∀ (w : V × ℝ → ℝ) {τ : ℝ}, 0 < τ → (∀ p, ‖(Nb p).1‖ ≤ τ → w p = 0) →
      ∀ p ∈ S, speedFn N (fun q => w q • V' q) p = FFn N p * w p := by
    intro w τ hτ hw0 p hp
    by_cases h0 : (N p).1 = 0
    · have : w p = 0 := hw0 p (by rw [hNbS p hp, h0, norm_zero]; exact hτ.le)
      simp [speedFn, h0, this]
    · have hV := speedFn_eq_FFn_of_normal (hN.unit p hp) h0
        (g1pair_fieldV hNbS hN.unit hp)
      rw [← hV]
      simp only [speedFn]
      rw [← g1Lin_apply, map_smul, g1Lin_apply, smul_eq_mul]
      ring
  have e3 : σ.jacobiForm N (speedFn N W₁) (speedFn N W₂) =
      σ.jacobiForm N (fun p => FFn N p * ambCut Nb (1 / 8) p)
        (fun p => FFn N p * ambCut Nb (1 / 20) p) := by
    rw [σ.jacobiForm_congr_left (hsp _ (by norm_num) fun p hp => ambCut_eq_zero (by norm_num) hp),
      σ.jacobiForm_comm, σ.jacobiForm_congr_left
        (hsp _ (by norm_num) fun p hp => ambCut_eq_zero (by norm_num) hp), σ.jacobiForm_comm]
  have e4 : σ.jacobiForm N (fun p => FFn N p * ambCut Nb (1 / 8) p)
      (fun p => FFn N p * ambCut Nb (1 / 20) p) =
      σ.jacobiForm N (fun p => FFn N p * ambCut Nb (1 / 8) p) (FFn N) := by
    refine σ.integral_congr_reg fun i _ y hy _ => ?_
    by_cases hlt : ‖(Nb ((c i).φ y)).1‖ < 1 / 8
    · have h0 : (fun z => (fun p => FFn N p * ambCut Nb (1 / 8) p) ((c i).φ z)) =ᶠ[𝓝 y]
          fun _ => 0 := by
        filter_upwards [hcut0 i y hy hlt] with z hz
        simp only [hz, mul_zero]
      rw [jacDens_comm, jacDens_eq_zero_of_eventually h0, jacDens_comm,
        jacDens_eq_zero_of_eventually h0]
    · refine jacDens_congr_right ?_
      filter_upwards [hζ1 i y hy (not_lt.mp hlt)] with z hz
      simp only [hz, mul_one]
  -- Step 4: CKL-RIG Proposition 3.3
  have htest : IsRegTest c N (fun p => FFn N p * ambCut Nb (1 / 8) p) := by
    refine IsRegTest.mul_left hN (isRegC1_FFn hN) ⟨fun i => (contDiff_ambCut hNb
      (by norm_num)).comp_contDiffOn ((c i).contDiff.of_le (by norm_num)), 1 / 8, by norm_num,
      fun p hp hle => ambCut_eq_zero (by norm_num) (by rw [hNbS p hp]; exact hle)⟩
  rw [e1, e2, e3, e4, σ.jacobiForm_comm, σ.jacobiForm_FFn hn hE hS hN hH htest]

/-- **CKL-RIG Proposition 4.6** for `C²` hypersurfaces (`n ≥ 2`, `Σ` compact with `C¹` unit normal,
`H₀ ≡ h` on `Σ_reg`): for every `C¹` field `X` whose normalized speed is `F(α)` on `Σ_reg` (for
instance the test field of CKL-RIG Lemma 3.4), `F·LF ∈ L¹(σ_H)` and `Hess_h(X, X) = ∫_Σ F LF dσ_H`, with
`LF = −cos²u q − 2|∇^H_Σ u|²` (CKL-RIG Proposition 3.3). -/
theorem hessF_testField (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) {hh : ℝ}
    (hH : HZeroEq c N hh) {X : V × ℝ → V × ℝ} (hX : ContDiff ℝ 1 X)
    (hXF : ∀ p ∈ S, (N p).1 ≠ 0 → speedFn N X p = FFn N p) :
    σ.Integrable N (fun i y => FC (c i) N y * LFC (c i) N y) ∧
      σ.hessF (σ.cbasis h) N hh X X = σ.integral N fun i y => FC (c i) N y * LFC (c i) N y := by
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  have hV : 0 < Module.finrank ℂ V := by omega
  have hFLF := σ.integrable_FLF hV h hN
  refine ⟨hFLF, ?_⟩
  have hcov : ∀ p ∈ S, ∃ i, p ∈ (c i).φ '' (c i).U := fun p hp => σ.exists_chart hp
  obtain ⟨Nb, hNb, hNbS⟩ := exists_contDiff_extension hE hS c hcov hN.contDiff
  set V' := fieldV Nb
  have hV' : ContDiff ℝ 1 V' := contDiff_fieldV hNb
  -- the normal component of `X` on `Σ` (density of `Σ_reg`)
  have hPhi : Continuous (fun M : V × ℝ => PhiN M) :=
    continuous_fst.norm.add (continuous_snd.mul (Real.continuous_arcsin.comp continuous_snd))
  have hnX : ∀ p ∈ S, g1pair (ofProd p) (N p) (X p) = PhiN (N p) := by
    refine eq_of_reg hV hE hN hcov (fun i => ?_) (fun i => hPhi.comp_continuousOn (hN.contDiff i).continuousOn)
      fun p hp h0 => normal_of_speedFn (hN.unit p hp) h0 (hXF p hp h0)
    have hNc := (hN.contDiff i).continuousOn
    have hφ := (c i).contDiff.continuousOn
    have hXc : ContinuousOn (fun y => X ((c i).φ y)) (c i).U := hX.continuous.comp_continuousOn hφ
    have e : (fun y => g1pair (ofProd ((c i).φ y)) (N ((c i).φ y)) (X ((c i).φ y))) = fun y =>
        rip (N ((c i).φ y)).1 (X ((c i).φ y)).1 + (N ((c i).φ y)).2 *
          ((X ((c i).φ y)).2 + rip (I • ((c i).φ y).1) (X ((c i).φ y)).1) := by
      funext y; rw [g1pair_eq]; rfl
    rw [e]
    exact (ContinuousOn.rip_left hNc.fst hXc.fst).add (hNc.snd.mul (hXc.snd.add
      (ContinuousOn.rip_left (hφ.fst.const_smul I) hXc.fst)))
  have hnV : ∀ p ∈ S, g1pair (ofProd p) (N p) (X p) = g1pair (ofProd p) (N p) (V' p) :=
    fun p hp => by rw [hnX p hp, g1pair_fieldV hNbS hN.unit hp]
  have e0 : σ.hessF b N hh X X = σ.hessF b N hh V' V' :=
    σ.hessF_congr_normal hn h hS hN hH hX hV' hX hV' hnV hnV
  -- the partition `V = υV + (1 − υ)V`
  have hsplit : V' = (fun p => upsF Nb p • V' p) + (fun p => ambCut Nb (1 / 8) p • V' p) := by
    funext p; simp only [Pi.add_apply, upsF, ← add_smul, sub_add_cancel, one_smul]
  have h1 : ContDiff ℝ 1 (fun p => upsF Nb p • V' p) := (contDiff_upsF hNb).smul hV'
  have h2 : ContDiff ℝ 1 (fun p => ambCut Nb (1 / 8) p • V' p) :=
    (contDiff_ambCut hNb (by norm_num)).smul hV'
  rw [e0]
  conv_lhs => arg 5; rw [hsplit]
  rw [σ.hessF_add_left hn hN hh h1 h2 hV', σ.hessF_vertical_part hn h hS hN hH hNb hNbS,
    σ.hessF_regular_part hn h hS hN hH hNb hNbS]
  -- the sum
  have i1 := Integrable.mul_comp σ hS hFLF (contDiff_upsF hNb).continuous
  have i2 : σ.Integrable N fun i y => LFC (c i) N y * (FFn N ((c i).φ y) *
      ambCut Nb (1 / 8) ((c i).φ y)) := by
    refine Integrable.congr_reg σ (Integrable.mul_comp σ hS hFLF
      (contDiff_ambCut hNb (show (0 : ℝ) < 1 / 8 by norm_num)).continuous) fun i _ y hy hreg => ?_
    rw [FFn_comp (hN.chart i) hy hreg]; ring
  have hlin := σ.integral_lincomb (N := N) (k := fun i y => FC (c i) N y * LFC (c i) N y) 1 1 0
    i1 i2 i1 fun i _ y hy hreg => by
      rw [FFn_comp (hN.chart i) hy hreg]; simp only [upsF]; ring
  rw [hlin]; ring

end HPerimeterData

end PansuC2
