/-
T1, step 5c: **surface stability implies chart stability** (`vpStable_of_stable`).

For a smooth compactly supported field `U`, the chart-model volume-preserving family
`Ψ_s = δ_{λ(s)} ∘ (Id + sU)`, `λ(s) = (V_c(Id)/V_c(Id + sU))^{1/(2n+2)}`, agrees for small `|s|` with the
globally smooth variation `Ψ̃_τ = δ_{Λ(τ)} ∘ (Id + β(τ)U)`, `β(τ) = τ θ(τ)` (`θ` a bump equal to `1`
near `0`), `Λ(τ) = (g(0)/g(β τ))^{1/(2n+2)}`, `g(s) = |(Id + sU)Ω|`; `Ψ̃` is an exactly
volume-preserving smooth variation in the sense of `IsVolumePreservingVariation`, and
`P_c(Ψ_s) = P_H(Ψ̃_s Ω)` near `s = 0` (`P_c = P_H` and `V_c = |·|` by Gauss–Green). Hence the first
and second derivatives at `0` coincide.
-/
module

public import PansuC2.ChartStability
public import PansuC2.T1.AffVolume
public import PansuC2.T1.DefiningFunction
public import PansuC2.T1.Diffeo
public import PansuC2.T1.Volume

@[expose] public section

open Complex Filter Topology Set MeasureTheory Function
open scoped NNReal ContDiff ENNReal

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)}

lemma volume_pos_toReal (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    0 < (volume Ω).toReal := by
  haveI : (volume : Measure (StableRigidity.Heis n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact ENNReal.toReal_pos (hΩ.measure_pos volume hne).ne' hb.measure_lt_top.ne

lemma volume_dilL_image (r : ℝ) (A : Set (StableRigidity.Heis n)) :
    volume ((dilL r : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n) '' A) =
      ENNReal.ofReal |r ^ (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) + 2)| * volume A := by
  haveI : (volume : Measure (StableRigidity.Heis n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have := MeasureTheory.Measure.addHaar_image_linearMap volume
    ((dilL r : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n) :
      StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) A
  rw [det_dilL] at this
  exact this

/-- **Surface stability implies stability for the chart functionals.** -/
theorem vpStable_of_stable (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hD : IsDefFun Ω ρ O) {ι : Type*} {c : ι → C2Chart E (frontier Ω)}
    (σ : HPerimeterData (frontier Ω) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (hst : StableRigidity.IsVolumePreservingStable Ω) : σ.VPStable b (unitN ρ) := by
  intro U hU hUc _
  obtain ⟨L, hL⟩ := exists_lipschitz_field (hU.of_le (by simp)) hUc
  set m : ℝ := (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) : ℝ) + 2 with hm
  have hmpos : 0 < m := by positivity
  set g := gVol U Ω
  have hg : ContDiff ℝ ∞ g := contDiff_gVol hU hUc hΩ
  have hvol0 := volume_pos_toReal hΩ hb hne
  have hg0 : g 0 = (volume Ω).toReal := gVol_zero
  -- the radius of smallness
  set s0 : ℝ := 1 / ((L : ℝ) + 1)
  have hs0 : 0 < s0 := by positivity
  have hsmall : ∀ s : ℝ, |s| < s0 → |s| * L < 1 := by
    intro s hs
    have hL0 : (0 : ℝ) ≤ L := L.2
    calc |s| * L ≤ s0 * L := mul_le_mul_of_nonneg_right hs.le hL0
      _ = L / (L + 1) := by simp [s0]; ring
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.mp
    ((hg.continuous.continuousAt (x := 0)).eventually (lt_mem_nhds (show g 0 / 2 < g 0 by
      rw [hg0]; linarith)))
  set s1 := min δ s0
  have hs1 : 0 < s1 := lt_min hδ hs0
  have hgpos : ∀ s : ℝ, |s| < s1 → 0 < g s := by
    intro s hs
    have := hδg (show dist s 0 < δ by
      rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hs (min_le_left _ _))
    rw [hg0] at this
    linarith
  have hsm1 : ∀ s : ℝ, |s| < s1 → |s| * L < 1 := fun s hs =>
    hsmall s (lt_of_lt_of_le hs (min_le_right _ _))
  -- the reparametrization `β`
  let θ : ContDiffBump (0 : ℝ) := ⟨s1 / 4, s1 / 2, by positivity, by linarith⟩
  set β : ℝ → ℝ := fun τ => τ * θ τ
  have hβ : ContDiff ℝ ∞ β := contDiff_id.mul θ.contDiff
  have hβ0 : β 0 = 0 := by simp [β]
  have hβsmall : ∀ τ, |β τ| < s1 := by
    intro τ
    by_cases hτ : |τ| < s1 / 2
    · calc |β τ| = |τ| * θ τ := by
            simp only [β, abs_mul, abs_of_nonneg (θ.nonneg (x := τ))]
        _ ≤ |τ| * 1 := mul_le_mul_of_nonneg_left θ.le_one (abs_nonneg _)
        _ < s1 := by linarith
    · have : θ τ = 0 := θ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]; push Not at hτ; exact hτ)
      simp [β, this, hs1]
  have hβid : ∀ τ, |τ| < s1 / 4 → β τ = τ := by
    intro τ hτ
    have : θ τ = 1 := θ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hτ.le)
    simp [β, this]
  -- the dilation factor `Λ`
  set Λ : ℝ → ℝ := fun τ => (g 0 / g (β τ)) ^ (1 / m)
  have hgβ : ∀ τ, 0 < g (β τ) := fun τ => hgpos _ (hβsmall τ)
  have hΛpos : ∀ τ, 0 < Λ τ := fun τ => Real.rpow_pos_of_pos (div_pos (by linarith) (hgβ τ)) _
  have hΛ : ContDiff ℝ ∞ Λ := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    have h1 : ContDiffAt ℝ ∞ (fun τ => g 0 / g (β τ)) τ :=
      contDiffAt_const.div (hg.comp hβ).contDiffAt (hgβ τ).ne'
    exact (Real.contDiffAt_rpow_const_of_ne (div_pos (by linarith) (hgβ τ)).ne').comp τ h1
  have hΛpow : ∀ τ, Λ τ ^ (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) + 2) * g (β τ) = g 0 := by
    intro τ
    have hq : 0 ≤ g 0 / g (β τ) := (div_pos (by linarith) (hgβ τ)).le
    simp only [Λ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
    have : 1 / m * ((Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) + 2 : ℕ) : ℝ) = 1 := by
      rw [hm]; push_cast; field_simp
    rw [this, Real.rpow_one, div_mul_cancel₀ _ (hgβ τ).ne']
  -- the variation
  set Ψ : ℝ → StableRigidity.Heis n → StableRigidity.Heis n :=
    fun τ p => dilL (Λ τ) (affFam U (β τ) p)
  have hvar : StableRigidity.IsVolumePreservingVariation Ω Ψ := by
    refine ⟨?_, ?_, Eventually.of_forall fun τ => ?_⟩
    · have he : uncurry Ψ = fun q : ℝ × StableRigidity.Heis n =>
          (Λ q.1 • (q.2 + β q.1 • U q.2).1, Λ q.1 ^ 2 * (q.2 + β q.1 • U q.2).2) := by
        funext q; simp [Ψ, uncurry, affFam, dilL_apply]
      rw [he]
      have hin : ContDiff ℝ ∞ fun q : ℝ × StableRigidity.Heis n => q.2 + β q.1 • U q.2 :=
        contDiff_snd.add ((hβ.comp contDiff_fst).smul (hU.comp contDiff_snd))
      exact ((hΛ.comp contDiff_fst).smul hin.fst).prodMk
        (((hΛ.comp contDiff_fst).pow 2).mul hin.snd)
    · funext p
      simp only [Ψ, Λ, hβ0, div_self (show g 0 ≠ 0 by linarith), Real.one_rpow, affFam_zero]
      simp [dilL_apply]
    · have hsτ := hsm1 _ (hβsmall τ)
      have himg : Ψ τ '' Ω =
          (dilL (Λ τ) : StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n) ''
            (affFam U (β τ) '' Ω) := by
        rw [image_image]
      rw [himg, volume_dilL_image, volume_affFam_image hU hUc hΩ hb hL hsτ,
        abs_of_pos (pow_pos (hΛpos τ) _), ← ENNReal.ofReal_mul (pow_pos (hΛpos τ) _).le,
        hΛpow, hg0, ENNReal.ofReal_toReal hb.measure_lt_top.ne]
  -- comparison with the chart-model family near `0`
  have hVid : σ.Vc b (unitN ρ) id = g 0 := by
    rw [hg0, volume_eq_Vc hΩ hb hD σ]
  have hev : (fun s => σ.Pc b (σ.vpFamily b (unitN ρ) U s)) =ᶠ[𝓝 0]
      StableRigidity.perimeterAlong Ω Ψ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < s1 / 4 by positivity)] with τ hτ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
    have hτ1 : |τ| < s1 := by linarith
    have hsτ := hsm1 τ hτ1
    have hVτ : σ.Vc b (unitN ρ) (affFam U τ) = g τ := by
      have h := (isPosDiffeo_affHomeo hU hUc hL hsτ).1.volume_eq b hΩ hb hD σ
      rw [coe_affHomeo] at h
      rw [h, volume_affFam_image hU hUc hΩ hb hL hsτ,
        ENNReal.toReal_ofReal (hgpos τ hτ1).le]
    have hcorr : σ.volCorr b (unitN ρ) U τ = Λ τ := by
      simp only [HPerimeterData.volCorr, Λ, hβid τ hτ, hVτ, hVid, hm]
    have hfam : σ.vpFamily b (unitN ρ) U τ = Ψ τ := by
      funext p
      simp only [HPerimeterData.vpFamily, Function.comp_apply, hcorr, Ψ, hβid τ hτ]
    have hrpos : 0 < σ.volCorr b (unitN ρ) U τ := by rw [hcorr]; exact hΛpos τ
    have hP := (isPosDiffeo_vpHomeo hU hUc hL hsτ hrpos).perimeter_eq b hΩ hb hD σ
    rw [coe_vpHomeo] at hP
    show σ.Pc b (σ.vpFamily b (unitN ρ) U τ) = (StableRigidity.horizontalPerimeter (Ψ τ '' Ω)).toReal
    rw [← hfam]
    exact hP
  obtain ⟨-, -, h1, h2⟩ := hst Ψ hvar
  exact ⟨hev.deriv_eq.trans h1, hev.deriv.deriv_eq ▸ h2⟩

end PansuC2
