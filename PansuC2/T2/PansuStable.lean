/-
T2, assembly: **every left translate of a dilate of the unit Pansu ball is volume-preserving
stable** (`n ≥ 2`; CKL-RIG Theorem 1.1, (i) ⇒ (ii); CKL-JS Cor. 1.4).

Proof (route R of `PLAN.md`):
* `vp_derivs_of_HZeroEq` (R5) with the atlas `ballAtlas n`, the partition `ballPart`, the normal
  `unitN ρ = Nmod` and `H₀ ≡ 2n` (A0): `P'(0) = 0`, `P''(0) = Hess_{2n}(W, W)`, `δV[W] = 0`,
  `W = ∂_τΨ|₀`;
* `hessF_nonneg_of_deltaV`: `Hess_{2n}(W, W) ≥ 0` for every smooth `W` with `δV[W] = 0`. With the
  pole cut-offs `χ_t W` (R4a: `Hess(χ_t W, χ_t W) → Hess(W, W)`, `δV[χ_t W] → 0`) and a fixed
  field `K₀ = χ_{t₁} D` (`D` the Euclidean dilation field, `δV[K₀] ≠ 0`), the fields
  `Y_t = χ_t W − c_t K₀`, `c_t = δV[χ_t W]/δV[K₀] → 0`, vanish near the poles and satisfy the
  volume constraint, so `Hess(Y_t, Y_t) ≥ 0` (R4b); expanding, and using locality
  `Hess(χ_t W, K₀) = Hess(W, K₀)` for small `t`, `Hess(χ_t W, χ_t W) ≥ 2c_t Hess(W, K₀) −
  c_t² Hess(K₀, K₀) → 0`;
* invariance under left translations and dilations (R6).
-/
module

public import PansuC2.ChartForms
public import PansuC2.LocalPairing
public import PansuC2.PansuBallBoundary
public import PansuC2.T1.GaussGreenAux
public import PansuC2.T2.BallPartition
public import PansuC2.T2.HessCutoff
public import PansuC2.T2.HessIndep
public import PansuC2.T2.Invariance
public import PansuC2.T2.ModelHessian

@[expose] public section

open Complex Filter Topology Set Function MeasureTheory
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

namespace MB

variable {n : ℕ}

variable {ρ : StableRigidity.Heis n → ℝ} {O : Set (StableRigidity.Heis n)}

lemma finrank_heis : Module.finrank ℝ (StableRigidity.Heis n) = 2 * n + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_real_of_complex, finrank_euclideanSpace_fin]

/-- `δV[D] = (2n+1)|𝔅| > 0` for the Euclidean dilation field `D(p) = p`. -/
lemma deltaV_id_pos (hD : IsDefFun (StableRigidity.pansuBall n) ρ O) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {ι : Type*} {c : ι → C2Chart E (frontier (StableRigidity.pansuBall n))}
    (σ : HPerimeterData (frontier (StableRigidity.pansuBall n)) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E) :
    0 < σ.deltaV b (unitN ρ) id := by
  haveI : (volume : Measure (StableRigidity.Heis n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  set Ω := StableRigidity.pansuBall n
  obtain ⟨-, h1, -⟩ := Var.hasDerivAt_volumeAlong Inv.isOpen_pansuBall Inv.isBounded_pansuBall hD σ b
    (Var.contDiff_affVar contDiff_id) (Var.affVar_zero id)
  rw [Var.vel_affVar] at h1
  set v := (volume Ω).toReal
  have hv : 0 < v := ENNReal.toReal_pos (Inv.volume_pansuBall_pos_lt_top.1.ne')
    Inv.volume_pansuBall_pos_lt_top.2.ne
  have hg : HasDerivAt (fun τ : ℝ => (1 + τ) ^ (2 * n + 1) * v)
      ((2 * n + 1 : ℕ) * (1 + 0) ^ (2 * n) * 1 * v) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow (2 * n + 1))).mul_const v
  have hev : (fun τ => (volume (Var.affVar id τ '' Ω)).toReal) =ᶠ[𝓝 0]
      fun τ : ℝ => (1 + τ) ^ (2 * n + 1) * v := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ
    have e : Var.affVar (n := n) id τ = fun p => (1 + τ) • p := by
      funext p; simp [Var.affVar, add_smul]
    have h1τ : 0 < 1 + τ := by linarith
    rw [e, Set.image_smul, Measure.addHaar_smul, finrank_heis, abs_of_pos (pow_pos h1τ _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have h2 := hg.congr_of_eventuallyEq hev
  rw [h1.unique h2]
  simp only [add_zero, one_pow, mul_one]
  positivity

/-- Expansion of `Hess(U + aK, U + aK)`. -/
lemma hessF_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*}
    {c : ι → C2Chart E (frontier (StableRigidity.pansuBall n))}
    (σ : HPerimeterData (frontier (StableRigidity.pansuBall n)) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (hn : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)))
    {N : StableRigidity.Heis n → StableRigidity.Heis n}
    (hN : IsUnitNormal (frontier (StableRigidity.pansuBall n)) c N) (h a : ℝ)
    {U K : StableRigidity.Heis n → StableRigidity.Heis n} (hU : ContDiff ℝ 1 U)
    (hK : ContDiff ℝ 1 K) :
    σ.hessF b N h (U + a • K) (U + a • K) =
      σ.hessF b N h U U + 2 * a * σ.hessF b N h U K + a ^ 2 * σ.hessF b N h K K := by
  have haK : ContDiff ℝ 1 (a • K) := by convert hK.const_smul a using 1
  have hUK : ContDiff ℝ 1 (U + a • K) := hU.add haK
  rw [σ.hessF_add_left hn hN h hU haK hUK, σ.hessF_smul_left h hK,
    σ.hessF_comm h U (U + a • K), σ.hessF_comm h K (U + a • K),
    σ.hessF_add_left hn hN h hU haK hU, σ.hessF_smul_left h hK,
    σ.hessF_add_left hn hN h hU haK hK, σ.hessF_smul_left h hK, σ.hessF_comm h K U]
  ring

/-- **The second variation of the unit Pansu sphere is nonnegative on the volume constraint**
(CKL-JS Cor. 1.4, for smooth ambient fields), in the chart form with the partition `ballPart`. -/
theorem hessF_nonneg (hn : 2 ≤ n) (hD : IsDefFun (StableRigidity.pansuBall n) ρ O)
    {W : StableRigidity.Heis n → StableRigidity.Heis n} (hW : ContDiff ℝ ∞ W)
    (hV : (ballPart (n := n) (by norm_num : (0 : ℝ) < 1 / 4) le_rfl).deltaV
      ((ballPart (n := n) (by norm_num : (0 : ℝ) < 1 / 4) le_rfl).cbasis rfl) (unitN ρ) W = 0) :
    0 ≤ (ballPart (n := n) (by norm_num : (0 : ℝ) < 1 / 4) le_rfl).hessF
      ((ballPart (n := n) (by norm_num : (0 : ℝ) < 1 / 4) le_rfl).cbasis rfl) (unitN ρ) (2 * n) W W := by
  set σ := ballPart (n := n) (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
  set b := σ.cbasis rfl
  set N := unitN ρ
  have hn' : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  have hN : IsUnitNormal (frontier (StableRigidity.pansuBall n)) (ballAtlas n) N :=
    isUnitNormal_unitN hD _
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by simp)
  -- the auxiliary field `K₀ = χ_{t₁} D`
  have hD0 := deltaV_id_pos hD σ b
  have hDlim := (tendsto_cut hn hD σ b (W := id) contDiff_id (2 * n)).2
  obtain ⟨t₁, ht₁pos, ht₁⟩ := ((hDlim.eventually (lt_mem_nhds hD0)).and
    self_mem_nhdsWithin).exists
  have ht₁0 : 0 < t₁ := ht₁
  set K₀ := cutField t₁ (id : StableRigidity.Heis n → StableRigidity.Heis n)
  have hK₀ : ContDiff ℝ ∞ K₀ := contDiff_cutField t₁ contDiff_id
  have hK₁ : ContDiff ℝ 1 K₀ := hK₀.of_le (by simp)
  set dK := σ.deltaV b N K₀
  have hdK : 0 < dK := ht₁pos
  -- the limits along `χ_t W`
  obtain ⟨hHlim, hVlim⟩ := tendsto_cut hn hD σ b hW (2 * n)
  set cT : ℝ → ℝ := fun t => σ.deltaV b N (cutField t W) / dK
  have hc : Tendsto cT (𝓝[>] 0) (𝓝 0) := by
    have := hVlim.div_const dK
    rwa [hV, zero_div] at this
  set H1 := σ.hessF b N (2 * n) W K₀
  set H2 := σ.hessF b N (2 * n) K₀ K₀
  have hlim : Tendsto (fun t => σ.hessF b N (2 * n) (cutField t W) (cutField t W) +
      2 * (-cT t) * H1 + (-cT t) ^ 2 * H2) (𝓝[>] 0)
      (𝓝 (σ.hessF b N (2 * n) W W + 2 * (-0) * H1 + (-0) ^ 2 * H2)) :=
    (hHlim.add ((hc.neg.const_mul 2).mul_const H1)).add ((hc.neg.pow 2).mul_const H2)
  simp only [neg_zero, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hlim
  refine ge_of_tendsto hlim ?_
  -- for small `t`, the corrected field is admissible for R4b
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ t₁ / 2 ∧ t ≤ 1 / 2 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), t < t₁ / 2 := gt_mem_nhds (by positivity)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 / 2 := gt_mem_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2]
      with t ht ht1 ht2
    exact ⟨ht, ht1.le, ht2.le⟩
  filter_upwards [hsmall] with t ⟨ht0, ht1, ht2⟩
  set U := cutField t W
  have hU : ContDiff ℝ ∞ U := contDiff_cutField t hW
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by simp)
  set Y := U + (-cT t) • K₀
  have hcK : ContDiff ℝ ∞ ((-cT t) • K₀) := by convert hK₀.const_smul (-cT t) using 1
  have hY : ContDiff ℝ ∞ Y := hU.add hcK
  have hY0 : ∀ p : StableRigidity.Heis n, ‖p.1‖ < t → Y p = 0 := by
    intro p hp
    simp only [Y, Pi.add_apply, Pi.smul_apply, U, K₀, cutField_eq_zero ht0 W hp,
      cutField_eq_zero ht₁0 id (show ‖p.1‖ < t₁ by linarith), smul_zero, add_zero]
  have hVY : σ.deltaV b N Y = 0 := by
    rw [σ.deltaV_add hN hU1 (by convert hK₁.const_smul (-cT t) using 1), σ.deltaV_smul hN hK₁]
    simp only [cT, U]
    field_simp
    ring
  have hpos := hessF_nonneg_of_vanishing hn hD σ b hY ht0 ht2 hY0 hVY
  rw [hessF_expand σ b hn' hN _ _ hU1 hK₁] at hpos
  -- locality: `Hess(χ_t W, K₀) = Hess(W, K₀)`
  have hloc : σ.hessF b N (2 * n) U K₀ = H1 := by
    refine σ.hessF_congr_left_chart _ fun i y hy => ?_
    set z := ((ballAtlas n i).φ y).1
    have hφ : ContinuousAt (ballAtlas n i).φ y :=
      (ballAtlas n i).contDiff.continuousOn.continuousAt ((ballAtlas n i).isOpen.mem_nhds hy)
    by_cases hz : 2 * t ^ 2 < ‖z‖ ^ 2
    · left
      exact (cutField_eventuallyEq ht0 W hz).comp_tendsto hφ
    · right
      push Not at hz
      have hzt : ‖z‖ < t₁ := by
        have : ‖z‖ ^ 2 < t₁ ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 ht₁0.le this
      have hc' : ContinuousAt (fun q : StableRigidity.Heis n => ‖q.1‖) ((ballAtlas n i).φ y) :=
        continuous_fst.norm.continuousAt
      have hev : ∀ᶠ q in 𝓝 ((ballAtlas n i).φ y), K₀ q = 0 := by
        filter_upwards [hc'.eventually (gt_mem_nhds hzt)] with q hq
        exact cutField_eq_zero ht₁0 id hq
      filter_upwards [hφ.eventually hev] with x hx
      simpa using hx
  rw [hloc] at hpos
  exact hpos

/-- **The unit Pansu ball is volume-preserving stable** (`n ≥ 2`): CKL-RIG Theorem 1.1,
(i) ⇒ (ii), for the unit Pansu sphere (CKL-JS Cor. 1.4 with Thm 1.1 (i)). -/
theorem pansuBall_stable (hn : 2 ≤ n) :
    StableRigidity.IsVolumePreservingStable (StableRigidity.pansuBall n) := by
  intro Ψ hΨ
  have hΩ := Inv.isOpen_pansuBall (n := n)
  have hb := Inv.isBounded_pansuBall (n := n)
  have hC2 := hasC2Boundary_pansuBall n
  obtain ⟨hd1, hd2⟩ := Var.differentiability_conjuncts hn hΩ hb hC2 hΨ
  obtain ⟨ρ, O, hD⟩ := exists_isDefFun hΩ hC2
  set σ := ballPart (n := n) (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
  set b := σ.cbasis rfl
  have hn' : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  have hN : IsUnitNormal (frontier (StableRigidity.pansuBall n)) (ballAtlas n) (unitN ρ) :=
    isUnitNormal_unitN hD _
  have hFV := σ.firstVariation hn' rfl hN
  obtain ⟨h1, h2⟩ := Var.vp_derivs_of_HZeroEq hn hΩ hb hD σ b hFV (ballAtlas_HZeroEq_unitN hD) hΨ
  -- `δV[W] = 0`
  obtain ⟨hs, h0, hv⟩ := hΨ
  obtain ⟨-, hV1, -⟩ := Var.hasDerivAt_volumeAlong hΩ hb hD σ b hs h0
  have hconst : (fun τ => (volume (Ψ τ '' StableRigidity.pansuBall n)).toReal) =ᶠ[𝓝 0]
      fun _ => (volume (StableRigidity.pansuBall n)).toReal := by
    filter_upwards [hv] with τ hτ; rw [hτ]
  have hV0 : σ.deltaV b (unitN ρ) (Var.vel Ψ) = 0 :=
    hV1.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq hconst)
  refine ⟨hd1, hd2, h1, ?_⟩
  rw [h2]
  exact hessF_nonneg hn hD (Var.contDiff_vel hs) hV0

/-- **Every left translate of a Heisenberg dilate of the unit Pansu ball is volume-preserving
stable** (`n ≥ 2`; CKL-RIG Theorem 1.1, (i) ⇒ (ii)). -/
theorem pansu_stable (hn : 2 ≤ n) (a : StableRigidity.Heis n) {r : ℝ} (hr : 0 < r) :
    StableRigidity.IsVolumePreservingStable
      ((fun q => StableRigidity.heisMul a (StableRigidity.heisDil r q)) ''
        StableRigidity.pansuBall n) :=
  (Inv.isVolumePreservingStable_transDil_iff a hr _).2 (pansuBall_stable hn)

/-- `q ↦ a · δ_r q` is a homeomorphism (`r ≠ 0`). -/
lemma exists_homeomorph_transDil (a : StableRigidity.Heis n) {r : ℝ} (hr : r ≠ 0) :
    ∃ G : StableRigidity.Heis n ≃ₜ StableRigidity.Heis n,
      ⇑G = fun q => StableRigidity.heisMul a (StableRigidity.heisDil r q) := by
  refine ⟨(Inv.affH (dilEquiv hr) 0).trans (Inv.affH (Inv.shearEquiv a) a), ?_⟩
  funext q
  simp only [Homeomorph.trans_apply, Inv.heisMul_eq_affH a, Inv.heisDil_eq_affH hr]

/-- **The translate-dilates of the unit Pansu ball satisfy every hypothesis of
`stable_rigidity`**: `a · δ_r 𝔅` is open, bounded, nonempty, has `C²` boundary and is
volume-preserving stable (`n ≥ 2`, `r > 0`). -/
theorem pansu_stable_hyps (hn : 2 ≤ n) (a : StableRigidity.Heis n) {r : ℝ} (hr : 0 < r) :
    IsOpen ((fun q => StableRigidity.heisMul a (StableRigidity.heisDil r q)) ''
        StableRigidity.pansuBall n) ∧
      Bornology.IsBounded ((fun q => StableRigidity.heisMul a (StableRigidity.heisDil r q)) ''
        StableRigidity.pansuBall n) ∧
      ((fun q => StableRigidity.heisMul a (StableRigidity.heisDil r q)) ''
        StableRigidity.pansuBall n).Nonempty ∧
      StableRigidity.HasC2Boundary ((fun q => StableRigidity.heisMul a (StableRigidity.heisDil r q)) ''
        StableRigidity.pansuBall n) ∧
      StableRigidity.IsVolumePreservingStable
        ((fun q => StableRigidity.heisMul a (StableRigidity.heisDil r q)) ''
          StableRigidity.pansuBall n) := by
  obtain ⟨G, hG⟩ := exists_homeomorph_transDil a hr.ne'
  rw [← hG]
  refine ⟨G.isOpenMap _ Inv.isOpen_pansuBall, ?_, ⟨G 0, 0, Inv.zero_mem_pansuBall, rfl⟩, ?_, ?_⟩
  · exact ((Inv.isBounded_pansuBall.isCompact_closure).image G.continuous).isBounded.subset
      (image_mono subset_closure)
  · rw [hG]; exact Inv.hasC2Boundary_transDil_pansuBall a hr
  · rw [hG]; exact pansu_stable hn a hr

/-- **The differentiability conjuncts of `IsVolumePreservingStable` are automatic** for bounded
open sets with `C²` boundary (`n ≥ 2`): stability is equivalent to `P'(0) = 0` and `P''(0) ≥ 0`
along every volume-preserving variation. -/
theorem isVolumePreservingStable_iff (hn : 2 ≤ n) {Ω : Set (StableRigidity.Heis n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC2 : StableRigidity.HasC2Boundary Ω) :
    StableRigidity.IsVolumePreservingStable Ω ↔
      ∀ Ψ, StableRigidity.IsVolumePreservingVariation Ω Ψ →
        deriv (StableRigidity.perimeterAlong Ω Ψ) 0 = 0 ∧
          0 ≤ deriv (deriv (StableRigidity.perimeterAlong Ω Ψ)) 0 := by
  constructor
  · intro h Ψ hΨ
    exact (h Ψ hΨ).2.2
  · intro h Ψ hΨ
    obtain ⟨h1, h2⟩ := Var.differentiability_conjuncts hn hΩ hb hC2 hΨ
    exact ⟨h1, h2, h Ψ hΨ⟩

end MB

end PansuC2
