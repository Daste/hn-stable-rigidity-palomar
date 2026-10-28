/-
Non-vacuity of the `C³` route: the model `𝒮_a` with its atlas `modelAtlas a` and outward normal
`modelNormal a` is `C³` on its noncharacteristic part (`IsC3Reg`).

On `𝒮_reg` the polar charts are `z ↦ a·(z, ±g(|z|))` over `0 < |z| < 1` (the characteristic points are the
poles `z = 0`), where `g(r) = (arccos r + r√(1−r²))/2` is smooth; the equatorial chart is smooth on its whole
domain. The normal is smooth there as well (`(|z|z ∓ √(1−|z|²) Jz, ±√(1−|z|²))` on the caps, `Nm` on the
equator). (At the poles the charts are only `C²`, which is why `IsC3Reg` asks for `C³` on `Σ_reg` only.)
-/
module

public import PansuC2.ModelAtlas
public import PansuC2.RigidityC3

@[expose] public section

open Complex Filter Topology Set

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

omit [FiniteDimensional ℂ V] in
lemma contDiffAt_gprof {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ContDiffAt ℝ ⊤ gprof r := by
  have hs : ContDiffAt ℝ ⊤ (fun r : ℝ => Real.sqrt (1 - r ^ 2)) r :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by simp only [id]; nlinarith)
  have ha : ContDiffAt ℝ ⊤ Real.arccos r :=
    Real.contDiffAt_arccos (by linarith) (by linarith)
  have : gprof = fun r => (Real.arccos r + r * Real.sqrt (1 - r ^ 2)) / 2 := rfl
  rw [this]
  exact (ha.add (contDiffAt_id.mul hs)).div_const 2

omit [FiniteDimensional ℂ V] in
/-- The cap map is smooth off the pole. -/
lemma contDiffAt_capMap (σ : ℝ) {z : V} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ⊤ (fun z : V => (z, σ * gprof ‖z‖)) z := by
  have hn : ContDiffAt ℝ ⊤ (fun x : V => ‖x‖) z := contDiffAt_norm ℝ hz0
  have hg := (contDiffAt_gprof (norm_pos_iff.mpr hz0) hz).comp z hn
  exact contDiffAt_id.prodMk (contDiffAt_const.mul hg)

omit [FiniteDimensional ℂ V] in
lemma contDiffAt_capNormal (σ : ℝ) {z : V} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ⊤ (capNormal (V := V) σ) z := by
  have hn : ContDiffAt ℝ ⊤ (fun x : V => ‖x‖) z := contDiffAt_norm ℝ hz0
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hs : ContDiffAt ℝ ⊤ (fun x : V => σ * Real.sqrt (1 - ‖x‖ ^ 2)) z :=
    contDiffAt_const.mul ((contDiffAt_const.sub (hn.pow 2)).sqrt hpos.ne')
  have hnS : ContDiffAt ℝ ⊤ (normSmul (V := V)) z := hn.smul contDiffAt_id
  exact (hnS.sub (hs.smul (contDiffAt_id.const_smul I))).prodMk hs

/-- **`𝒮_a` is `C³` on its noncharacteristic part** (charts `C^∞` and normal `C^∞` there). -/
theorem modelAtlas_isC3Reg (a : Heis V) : IsC3Reg (modelAtlas a) (modelNormal a) := by
  have hltr := contDiff_ltr_top a
  -- along the polar charts the normal is `capNormal σ`
  have hcapN : ∀ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (z : V), ‖z‖ < 1 →
      modelNormal a ((polarChart a σ hσ).φ z) = capNormal σ z := fun σ hσ z hz => by
    show modelNormal a (ltr a (z, σ * gprof ‖z‖)) = _
    rw [modelNormal_ltr, Nmod_cap hσ hz]
  have hreg0 : ∀ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (z : V), z ∈ (polarChart a σ hσ).U →
      (modelNormal a ((polarChart a σ hσ).φ z)).1 ≠ 0 → z ≠ 0 := by
    intro σ hσ z hz hr h0
    apply hr
    rw [hcapN σ hσ z (mem_ball_zero_iff.mp hz), h0]
    simp [capNormal, normSmul]
  have hpolar : ∀ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1),
      ContDiffOn ℝ 3 (polarChart a σ hσ).φ
        {y | y ∈ (polarChart a σ hσ).U ∧ (modelNormal a ((polarChart a σ hσ).φ y)).1 ≠ 0} ∧
      ContDiffOn ℝ 2 (fun y => modelNormal a ((polarChart a σ hσ).φ y))
        {y | y ∈ (polarChart a σ hσ).U ∧ (modelNormal a ((polarChart a σ hσ).φ y)).1 ≠ 0} := by
    intro σ hσ
    constructor
    · intro z hz
      have hz1 := mem_ball_zero_iff.mp hz.1
      have h0 := hreg0 σ hσ z hz.1 hz.2
      exact ((hltr.contDiffAt.comp z (contDiffAt_capMap σ h0 hz1)).of_le
        (by exact_mod_cast le_top)).contDiffWithinAt
    · intro z hz
      have hz1 := mem_ball_zero_iff.mp hz.1
      have h0 := hreg0 σ hσ z hz.1 hz.2
      have hev : (fun y => modelNormal a ((polarChart a σ hσ).φ y)) =ᶠ[𝓝 z] capNormal σ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz.1] with y hy
        exact hcapN σ hσ y (mem_ball_zero_iff.mp hy)
      exact (((contDiffAt_capNormal σ h0 hz1).of_le (by exact_mod_cast le_top)).congr_of_eventuallyEq
        hev).contDiffWithinAt
  have hNm : ContDiff ℝ ⊤ (fun x : ℝ × V => Nm x.1 x.2) := by
    have e : (fun x : ℝ × V => Nm x.1 x.2) =
        fun x => ((Real.cos x.1 : ℂ) • eJ (-(2 * x.1)) • x.2, Real.sin x.1) := rfl
    rw [e]
    refine ContDiff.prodMk ?_ (Real.contDiff_sin.comp contDiff_fst)
    refine ContDiff.smul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_fst)) ?_
    exact ContDiff.smul (contDiff_eJ.comp (contDiff_fst.const_smul (2 : ℝ)).neg) contDiff_snd
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases i with _ | _ | _
    · intro w hw
      have hw0 := ne_zero_of_mem_annulus hw.1
      exact ((hltr.contDiffAt.comp w (contDiff_merid.contDiffAt.comp w
        (contDiffAt_polarMap hw0))).of_le (by exact_mod_cast le_top)).contDiffWithinAt
    · exact (hpolar (-1) (Or.inr rfl)).1
    · exact (hpolar 1 (Or.inl rfl)).1
  · rcases i with _ | _ | _
    · intro w hw
      have hw0 := ne_zero_of_mem_annulus hw.1
      have hev : (fun y => modelNormal a ((modelAtlas a none).φ y)) =ᶠ[𝓝 w]
          fun y => Nm (polarMap y).1 (polarMap y).2 := by
        filter_upwards [isOpen_annulus.mem_nhds hw.1] with y hy
        show modelNormal a (ltr a (merid (polarMap y))) = _
        rw [modelNormal_ltr]
        exact Nmod_ι (abs_polarMap_fst_lt hy) (norm_polarMap_snd (ne_zero_of_mem_annulus hy))
      exact (((hNm.contDiffAt.comp w (contDiffAt_polarMap hw0)).of_le
        (by exact_mod_cast le_top)).congr_of_eventuallyEq hev).contDiffWithinAt
    · exact (hpolar (-1) (Or.inr rfl)).2
    · exact (hpolar 1 (Or.inl rfl)).2

end PansuC2
