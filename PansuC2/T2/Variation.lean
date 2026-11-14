/-
T2, step R5 (part 5): **the perimeter and the volume along an arbitrary smooth variation.**

For a bounded open `Ω ⊆ ℍⁿ` with `C²` boundary and a jointly smooth `Ψ : ℝ → ℍⁿ → ℍⁿ` with
`Ψ₀ = Id` (no compact support, no diffeomorphism assumption), the cut-off globalization
`Φ_τ = Id + χ(Ψ_τ − Id)` (`χ ∈ C^∞_c`, `χ = 1` near `Ω̄`) satisfies `Φ_τ Ω = Ψ_τ Ω`, and for small
`|τ|` it is a positive `C²` diffeomorphism of `ℍⁿ` (`affHomeo` with Lipschitz constant `1/2`). Hence
(T1 transport) `P_H(Ψ_τ Ω) = P_c(Φ_τ)` and `|Ψ_τ Ω| = V_c(Φ_τ)` for small `|τ|`, and the nonlinear
family theorems of `NonlinearGlobal.lean` give:

* `perimeterAlong_differentiable`: `τ ↦ P_H(Ψ_τ Ω)` is differentiable near `0` and its derivative
  is differentiable at `0` (`n ≥ 2`). This is the regularity half of CKL-JS Theorem 1.1 (i)
  (CKL-JS Theorem 1.1) / Prop. 2.6 for smooth families, and it turns the README's citation
  for the differentiability conjuncts of `IsVolumePreservingStable` into a theorem;
* `hasDerivAt_perimeterAlong`: `P'(0) = δP[W]`, `P''(0) = d²/ds²|₀ P_c(Id + sW) + δP[A]`,
  `W = ∂_τΨ|₀`, `A = ∂_τ²Ψ|₀` (any atlas of `∂Ω` with `HPerimeterData`);
* the same for the volume;
* `vp_derivs_of_HZeroEq`: along a volume-preserving variation of a boundary with `H₀ ≡ h` (with
  the first variation formula), `P'(0) = 0` and `P''(0) = Hess_h(W, W)`.
-/
module

public import PansuC2.ChartLocality
public import PansuC2.RigidityStable
public import PansuC2.T1.Atlas
public import PansuC2.T1.DefiningFunction
public import PansuC2.T1.Diffeo
public import PansuC2.T1.GaussGreenAux
public import PansuC2.T2.NonlinearChart
public import PansuC2.T2.NonlinearGlobal

@[expose] public section

open Complex Filter Topology Set MeasureTheory Function Module
open scoped ENNReal NNReal ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

namespace Var

variable {n : ℕ}

/-! ### Cut-off globalization -/

section Glob

variable (χ : StableRigidity.Heis n → ℝ) (Ψ : ℝ → StableRigidity.Heis n → StableRigidity.Heis n)

/-- The globalized family `Φ(τ, p) = p + χ(p) (Ψ_τ p − p)`. -/
def globF (q : ℝ × StableRigidity.Heis n) : StableRigidity.Heis n :=
  q.2 + χ q.2 • (Ψ q.1 q.2 - q.2)

/-- The field `U_τ = χ (Ψ_τ − Id)`, so that `Φ_τ = Id + U_τ`. -/
def fieldU (τ : ℝ) (p : StableRigidity.Heis n) : StableRigidity.Heis n := χ p • (Ψ τ p - p)

/-- The velocity `∂_τΨ|₀`. -/
def vel (p : StableRigidity.Heis n) : StableRigidity.Heis n := deriv (fun τ => Ψ τ p) 0

/-- The acceleration `∂_τ²Ψ|₀`. -/
def acc (p : StableRigidity.Heis n) : StableRigidity.Heis n :=
  deriv (fun τ => deriv (fun τ' => Ψ τ' p) τ) 0

variable {χ Ψ}

lemma globF_eq_affFam (τ : ℝ) : (fun p => globF χ Ψ (τ, p)) = affFam (fieldU χ Ψ τ) 1 := by
  funext p; simp [globF, fieldU, affFam]

variable (hχ : ContDiff ℝ ∞ χ) (hΨ : ContDiff ℝ ∞ (uncurry Ψ))
include hχ hΨ

lemma contDiff_globF : ContDiff ℝ ∞ (globF χ Ψ) :=
  contDiff_snd.add ((hχ.comp contDiff_snd).smul (hΨ.sub contDiff_snd))

lemma contDiff_fieldU_uncurry : ContDiff ℝ ∞ (fun q : ℝ × StableRigidity.Heis n =>
    fieldU χ Ψ q.1 q.2) :=
  (hχ.comp contDiff_snd).smul (hΨ.sub contDiff_snd)

lemma contDiff_fieldU (τ : ℝ) : ContDiff ℝ ∞ (fieldU χ Ψ τ) :=
  (contDiff_fieldU_uncurry hχ hΨ).comp (contDiff_const.prodMk contDiff_id)

omit hχ hΨ in
lemma hasCompactSupport_fieldU (hχc : HasCompactSupport χ) (τ : ℝ) :
    HasCompactSupport (fieldU χ Ψ τ) :=
  hχc.smul_right

omit hχ hΨ in
lemma globF_zero (hΨ0 : Ψ 0 = id) (p : StableRigidity.Heis n) : globF χ Ψ (0, p) = p := by
  simp [globF, hΨ0]

omit hχ hΨ in
lemma image_globF {Ω : Set (StableRigidity.Heis n)} (hχ1 : ∀ p ∈ Ω, χ p = 1) (τ : ℝ) :
    (fun p => globF χ Ψ (τ, p)) '' Ω = Ψ τ '' Ω :=
  image_congr fun p hp => by simp [globF, hχ1 p hp]

/-- For small `|τ|` the field `U_τ` is `1/2`-Lipschitz. -/
lemma eventually_lipschitz_fieldU (hχc : HasCompactSupport χ) (hΨ0 : Ψ 0 = id) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), LipschitzWith (1 / 2 : ℝ≥0) (fieldU χ Ψ τ) := by
  set G : ℝ × StableRigidity.Heis n → StableRigidity.Heis n := fun q => fieldU χ Ψ q.1 q.2
  have hG : ContDiff ℝ ∞ G := contDiff_fieldU_uncurry hχ hΨ
  have hpart : ∀ τ p, fderiv ℝ (fieldU χ Ψ τ) p =
      (fderiv ℝ G (τ, p)).comp (ContinuousLinearMap.inr ℝ ℝ (StableRigidity.Heis n)) := by
    intro τ p
    have h : HasFDerivAt (fun p : StableRigidity.Heis n => ((τ, p) : ℝ × StableRigidity.Heis n))
        (ContinuousLinearMap.inr ℝ ℝ (StableRigidity.Heis n)) p :=
      (hasFDerivAt_const τ p).prodMk (hasFDerivAt_id p)
    have e : fieldU χ Ψ τ = G ∘ (fun p => ((τ, p) : ℝ × StableRigidity.Heis n)) := rfl
    rw [e, (((hG.differentiable (by simp)) _).hasFDerivAt.comp p h).fderiv]
  have hcont : Continuous (fun q : ℝ × StableRigidity.Heis n =>
      ‖(fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ ℝ (StableRigidity.Heis n))‖) :=
    ((hG.continuous_fderiv (by simp)).clm_comp continuous_const).norm
  have h0 : ∀ p, (fderiv ℝ G (0, p)).comp (ContinuousLinearMap.inr ℝ ℝ (StableRigidity.Heis n))
      = 0 := by
    intro p
    rw [← hpart]
    have : fieldU χ Ψ 0 = fun _ => 0 := by funext q; simp [fieldU, hΨ0]
    rw [this]
    simp
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ p ∈ tsupport χ,
      ‖(fderiv ℝ G (τ, p)).comp (ContinuousLinearMap.inr ℝ ℝ (StableRigidity.Heis n))‖ < 1 / 2 := by
    refine hχc.isCompact.eventually_forall_of_forall_eventually fun p _ => ?_
    have hc := hcont.continuousAt (x := ((0 : ℝ), p))
    have hlt : ‖(fderiv ℝ G (0, p)).comp
        (ContinuousLinearMap.inr ℝ ℝ (StableRigidity.Heis n))‖ < 1 / 2 := by
      rw [h0, norm_zero]; norm_num
    exact hc.eventually (gt_mem_nhds hlt)
  filter_upwards [hev] with τ hτ
  refine lipschitzWith_of_nnnorm_fderiv_le ((contDiff_fieldU hχ hΨ τ).differentiable (by simp))
    fun p => ?_
  by_cases hp : p ∈ tsupport χ
  · rw [← NNReal.coe_le_coe, coe_nnnorm, hpart]
    have := (hτ p hp).le
    simpa using this
  · have hz : fieldU χ Ψ τ =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq).mp hp] with q hq
      simp [fieldU, hq]
    rw [hz.fderiv_eq]
    simp

end Glob

/-! ### Transport to the chart functionals -/

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)} {ι : Type*} {c : ι → C2Chart E (frontier Ω)}
  {χ : StableRigidity.Heis n → ℝ} {Ψ : ℝ → StableRigidity.Heis n → StableRigidity.Heis n}

/-- **`P_H(Ψ_τ Ω) = P_c(Φ_τ)` for small `|τ|`.** -/
theorem perimeterAlong_eventuallyEq (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDefFun Ω ρ O) (σ : HPerimeterData (frontier Ω) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ1 : ∀ p ∈ Ω, χ p = 1)
    (hΨ : ContDiff ℝ ∞ (uncurry Ψ)) (hΨ0 : Ψ 0 = id) :
    StableRigidity.perimeterAlong Ω Ψ =ᶠ[𝓝 0] fun τ => σ.Pc b (fun p => globF χ Ψ (τ, p)) := by
  filter_upwards [eventually_lipschitz_fieldU hχ hΨ hχc hΨ0] with τ hL
  have hs : |(1 : ℝ)| * ((1 / 2 : ℝ≥0) : ℝ) < 1 := by norm_num
  have hP := (isPosDiffeo_affHomeo (contDiff_fieldU hχ hΨ τ) (hasCompactSupport_fieldU hχc τ)
    hL hs).1
  have e := hP.perimeter_eq b hΩ hb hD σ
  rw [coe_affHomeo, ← globF_eq_affFam, image_globF hχ1] at e
  rw [StableRigidity.perimeterAlong, ← e]

/-- **`|Ψ_τ Ω| = V_c(Φ_τ)` for small `|τ|`.** -/
theorem volume_eventuallyEq (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDefFun Ω ρ O) (σ : HPerimeterData (frontier Ω) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ1 : ∀ p ∈ Ω, χ p = 1)
    (hΨ : ContDiff ℝ ∞ (uncurry Ψ)) (hΨ0 : Ψ 0 = id) :
    (fun τ => (volume (Ψ τ '' Ω)).toReal) =ᶠ[𝓝 0]
      fun τ => σ.Vc b (unitN ρ) (fun p => globF χ Ψ (τ, p)) := by
  filter_upwards [eventually_lipschitz_fieldU hχ hΨ hχc hΨ0] with τ hL
  have hs : |(1 : ℝ)| * ((1 / 2 : ℝ≥0) : ℝ) < 1 := by norm_num
  have hP := (isPosDiffeo_affHomeo (contDiff_fieldU hχ hΨ τ) (hasCompactSupport_fieldU hχc τ)
    hL hs).1
  have e := hP.volume_eq b hΩ hb hD σ
  rw [coe_affHomeo, ← globF_eq_affFam, image_globF hχ1] at e
  rw [← e]

end Transport

/-! ### Locality: the velocity and acceleration of `Φ` near `∂Ω` -/

section Locality

lemma dτ_eq_deriv {G : ℝ × StableRigidity.Heis n → StableRigidity.Heis n}
    (hG : Differentiable ℝ G) (τ : ℝ) (p : StableRigidity.Heis n) :
    Jet.dτ G (τ, p) = deriv (fun τ => G (τ, p)) τ := by
  have hc : HasDerivAt (fun τ : ℝ => ((τ, p) : ℝ × StableRigidity.Heis n)) (1, 0) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ p)
  exact (((hG (τ, p)).hasFDerivAt.comp_hasDerivAt τ hc).deriv).symm

variable {χ : StableRigidity.Heis n → ℝ} {Ψ : ℝ → StableRigidity.Heis n → StableRigidity.Heis n}

lemma vel_eq (hΨ : ContDiff ℝ ∞ (uncurry Ψ)) :
    vel Ψ = fun p => Jet.dτ (uncurry Ψ) (0, p) := by
  funext p
  rw [dτ_eq_deriv (hΨ.differentiable (by simp))]
  rfl

lemma acc_eq (hΨ : ContDiff ℝ ∞ (uncurry Ψ)) :
    acc Ψ = fun p => Jet.dτ (Jet.dτ (uncurry Ψ)) (0, p) := by
  funext p
  rw [dτ_eq_deriv ((Jet.contDiff_dτ hΨ).differentiable (by simp))]
  simp only [acc]
  congr 1
  funext τ
  rw [dτ_eq_deriv (hΨ.differentiable (by simp))]
  rfl

lemma contDiff_vel (hΨ : ContDiff ℝ ∞ (uncurry Ψ)) : ContDiff ℝ ∞ (vel Ψ) := by
  rw [vel_eq hΨ]
  exact (Jet.contDiff_dτ hΨ).comp (contDiff_const.prodMk contDiff_id)

lemma contDiff_acc (hΨ : ContDiff ℝ ∞ (uncurry Ψ)) : ContDiff ℝ ∞ (acc Ψ) := by
  rw [acc_eq hΨ]
  exact (Jet.contDiff_dτ (Jet.contDiff_dτ hΨ)).comp (contDiff_const.prodMk contDiff_id)

/-- Where `χ = 1`, the velocity and acceleration of `Φ` are those of `Ψ`. -/
lemma velF_accF_globF (hχ : ContDiff ℝ ∞ χ) (hΨ : ContDiff ℝ ∞ (uncurry Ψ))
    {p : StableRigidity.Heis n} (hp : χ p = 1) :
    NL.velF (globF χ Ψ) p = vel Ψ p ∧ NL.accF (globF χ Ψ) p = acc Ψ p := by
  have hF := contDiff_globF hχ hΨ
  have hfun : (fun τ => globF χ Ψ (τ, p)) = fun τ => Ψ τ p := by
    funext τ; simp [globF, hp]
  have h1 : ∀ τ, Jet.dτ (globF χ Ψ) (τ, p) = deriv (fun τ => Ψ τ p) τ := fun τ => by
    rw [dτ_eq_deriv (hF.differentiable (by simp)), hfun]
  refine ⟨?_, ?_⟩
  · simp only [NL.velF, vel]
    rw [h1]
  · simp only [NL.accF, acc]
    rw [dτ_eq_deriv ((Jet.contDiff_dτ hF).differentiable (by simp))]
    congr 1
    funext τ
    exact h1 τ

end Locality

/-! ### The main theorems -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)} {ι : Type*} {c : ι → C2Chart E (frontier Ω)}
  {Ψ : ℝ → StableRigidity.Heis n → StableRigidity.Heis n}

lemma finrank_complex : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n :=
  finrank_euclideanSpace_fin

/-- A cut-off `χ ∈ C^∞_c`, `χ = 1` near `Ω̄`. -/
lemma exists_cutoff_closure (hb : Bornology.IsBounded Ω) :
    ∃ χ : StableRigidity.Heis n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ p ∈ closure Ω, χ =ᶠ[𝓝 p] 1 :=
  exists_cutoff hb.isCompact_closure

/-- **The perimeter along an arbitrary smooth variation** (`n ≥ 2`, `Ω` bounded open with a global
`C²` defining function, any atlas of `∂Ω` with `HPerimeterData`): `τ ↦ P_H(Ψ_τ Ω)` is
differentiable near `0`, `P'(0) = δP[W]`, and its derivative is differentiable at `0` with
`P''(0) = d²/ds²|₀ P_c(Id + sW) + δP[A]` (`W = ∂_τΨ|₀`, `A = ∂_τ²Ψ|₀`). -/
theorem hasDerivAt_perimeterAlong (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDefFun Ω ρ O) (σ : HPerimeterData (frontier Ω) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (hΨ : ContDiff ℝ ∞ (uncurry Ψ)) (hΨ0 : Ψ 0 = id) :
    (∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ (StableRigidity.perimeterAlong Ω Ψ) τ) ∧
    HasDerivAt (StableRigidity.perimeterAlong Ω Ψ) (σ.deltaP b (vel Ψ)) 0 ∧
    HasDerivAt (deriv (StableRigidity.perimeterAlong Ω Ψ))
      (deriv (deriv fun s => σ.Pc b (affFam (vel Ψ) s)) 0 + σ.deltaP b (acc Ψ)) 0 := by
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_cutoff_closure hb
  have hχΩ : ∀ p ∈ Ω, χ p = 1 := fun p hp => (hχ1 p (subset_closure hp)).self_of_nhds
  set F := globF χ Ψ
  have hF : ContDiff ℝ ∞ F := contDiff_globF hχ hΨ
  have hF0 : ∀ p, F (0, p) = p := globF_zero hΨ0
  have hN := isUnitNormal_unitN hD c
  have hn' : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by rw [finrank_complex]; exact hn
  have hV : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by omega
  have heq := perimeterAlong_eventuallyEq hΩ hb hD σ b hχ hχc hχΩ hΨ hΨ0
  -- locality near `∂Ω`
  have hloc : ∀ p ∈ frontier Ω, NL.velF F =ᶠ[𝓝 p] vel Ψ := fun p hp => by
    filter_upwards [hχ1 p (frontier_subset_closure hp)] with q hq
    exact (velF_accF_globF hχ hΨ hq).1
  have hlocA : ∀ p ∈ frontier Ω, NL.accF F =ᶠ[𝓝 p] acc Ψ := fun p hp => by
    filter_upwards [hχ1 p (frontier_subset_closure hp)] with q hq
    exact (velF_accF_globF hχ hΨ hq).2
  have hPW : (fun s => σ.Pc b (affFam (NL.velF F) s)) = fun s => σ.Pc b (affFam (vel Ψ) s) :=
    funext fun s => σ.Pc_affFam_congr hloc s
  have hPA : σ.deltaP b (NL.accF F) = σ.deltaP b (acc Ψ) := by
    simp only [HPerimeterData.deltaP]
    rw [show (fun s => σ.Pc b (affFam (NL.accF F) s)) = fun s => σ.Pc b (affFam (acc Ψ) s) from
      funext fun s => σ.Pc_affFam_congr hlocA s]
  have hδW : σ.deltaP b (NL.velF F) = σ.deltaP b (vel Ψ) := by
    simp only [HPerimeterData.deltaP]; rw [hPW]
  have hA := σ.eventually_hasDerivAt_Pc_family hV b hN hF hF0
  have hB := σ.hasDerivAt_deriv_Pc_family hn' b hN hF hF0
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hA, heq.eventually_nhds] with τ hτ hτ'
    exact hτ.differentiableAt.congr_of_eventuallyEq hτ'
  · rw [← hδW]
    exact (σ.deriv_Pc_family hV b hN hF hF0).congr_of_eventuallyEq heq
  · have h2 := hB.differentiableAt.hasDerivAt
    rw [σ.deriv2_Pc_family hn' b hN hF hF0, hPW, hPA] at h2
    exact h2.congr_of_eventuallyEq heq.deriv

/-- **The volume along an arbitrary smooth variation**: `τ ↦ |Ψ_τ Ω|` is differentiable near `0`,
`V'(0) = δV[W]`, and its derivative is differentiable at `0` with
`V''(0) = d²/ds²|₀ V_c(Id + sW) + δV[A]`. -/
theorem hasDerivAt_volumeAlong (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDefFun Ω ρ O) (σ : HPerimeterData (frontier Ω) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (hΨ : ContDiff ℝ ∞ (uncurry Ψ)) (hΨ0 : Ψ 0 = id) :
    (∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ (fun τ => (volume (Ψ τ '' Ω)).toReal) τ) ∧
    HasDerivAt (fun τ => (volume (Ψ τ '' Ω)).toReal) (σ.deltaV b (unitN ρ) (vel Ψ)) 0 ∧
    HasDerivAt (deriv fun τ => (volume (Ψ τ '' Ω)).toReal)
      (deriv (deriv fun s => σ.Vc b (unitN ρ) (affFam (vel Ψ) s)) 0 +
        σ.deltaV b (unitN ρ) (acc Ψ)) 0 := by
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_cutoff_closure hb
  have hχΩ : ∀ p ∈ Ω, χ p = 1 := fun p hp => (hχ1 p (subset_closure hp)).self_of_nhds
  set F := globF χ Ψ
  have hF : ContDiff ℝ ∞ F := contDiff_globF hχ hΨ
  have hF0 : ∀ p, F (0, p) = p := globF_zero hΨ0
  have hN := isUnitNormal_unitN hD c
  have heq := volume_eventuallyEq hΩ hb hD σ b hχ hχc hχΩ hΨ hΨ0
  have hloc : ∀ p ∈ frontier Ω, NL.velF F =ᶠ[𝓝 p] vel Ψ := fun p hp => by
    filter_upwards [hχ1 p (frontier_subset_closure hp)] with q hq
    exact (velF_accF_globF hχ hΨ hq).1
  have hlocA : ∀ p ∈ frontier Ω, NL.accF F =ᶠ[𝓝 p] acc Ψ := fun p hp => by
    filter_upwards [hχ1 p (frontier_subset_closure hp)] with q hq
    exact (velF_accF_globF hχ hΨ hq).2
  have hVW : (fun s => σ.Vc b (unitN ρ) (affFam (NL.velF F) s)) =
      fun s => σ.Vc b (unitN ρ) (affFam (vel Ψ) s) :=
    funext fun s => σ.Vc_affFam_congr hloc s
  have hVA : σ.deltaV b (unitN ρ) (NL.accF F) = σ.deltaV b (unitN ρ) (acc Ψ) := by
    simp only [HPerimeterData.deltaV]
    rw [show (fun s => σ.Vc b (unitN ρ) (affFam (NL.accF F) s)) =
      fun s => σ.Vc b (unitN ρ) (affFam (acc Ψ) s) from funext fun s => σ.Vc_affFam_congr hlocA s]
  have hδW : σ.deltaV b (unitN ρ) (NL.velF F) = σ.deltaV b (unitN ρ) (vel Ψ) := by
    simp only [HPerimeterData.deltaV]; rw [hVW]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [heq.eventually_nhds] with τ hτ'
    exact (σ.hasDerivAt_Vc_family b hN hF τ).differentiableAt.congr_of_eventuallyEq hτ'
  · rw [← hδW]
    exact (σ.deriv_Vc_family b hN hF hF0).congr_of_eventuallyEq heq
  · have h2 := (σ.hasDerivAt_deriv_Vc_family b hN hF).differentiableAt.hasDerivAt
    rw [σ.deriv2_Vc_family b hN hF hF0, hVW, hVA] at h2
    exact h2.congr_of_eventuallyEq heq.deriv

/-- **CKL-JS Theorem 1.1 (i), regularity, for smooth variations** (CKL-JS Theorem 1.1,
CKL-JS Proposition 2.6): for `n ≥ 2`, a bounded open `Ω ⊆ ℍⁿ` with `C²` boundary and a
jointly smooth `Ψ` with `Ψ₀ = Id`, `τ ↦ P_H(Ψ_τ Ω)` is differentiable near `0` and its derivative
is differentiable at `0`; the same holds for `τ ↦ |Ψ_τ Ω|`. -/
theorem perimeterAlong_differentiable (hn : 2 ≤ n) {Ω : Set (StableRigidity.Heis n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC2 : StableRigidity.HasC2Boundary Ω)
    {Ψ : ℝ → StableRigidity.Heis n → StableRigidity.Heis n} (hΨ : ContDiff ℝ ∞ (uncurry Ψ))
    (hΨ0 : Ψ 0 = id) :
    ((∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ (StableRigidity.perimeterAlong Ω Ψ) τ) ∧
      DifferentiableAt ℝ (deriv (StableRigidity.perimeterAlong Ω Ψ)) 0) ∧
    ((∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ (fun τ => (volume (Ψ τ '' Ω)).toReal) τ) ∧
      DifferentiableAt ℝ (deriv fun τ => (volume (Ψ τ '' Ω)).toReal) 0) := by
  obtain ⟨ρ, O, hD⟩ := exists_isDefFun hΩ hC2
  have hEV : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) =
      Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin, finrank_real_of_complex, finrank_euclideanSpace_fin]
  set b0 := Module.finBasisOfFinrankEq ℝ (EuclideanSpace ℝ (Fin (2 * n))) hEV
  obtain ⟨σ⟩ := exists_graphAtlas b0 hΩ hb hD
  obtain ⟨h1, -, h3⟩ := hasDerivAt_perimeterAlong hn hΩ hb hD σ b0 hΨ hΨ0
  obtain ⟨g1, -, g3⟩ := hasDerivAt_volumeAlong hΩ hb hD σ b0 hΨ hΨ0
  exact ⟨⟨h1, h3.differentiableAt⟩, ⟨g1, g3.differentiableAt⟩⟩


/-- **The differentiability conjuncts of `IsVolumePreservingStable` hold for every bounded open set
with `C²` boundary** (`n ≥ 2`): along every volume-preserving variation, `τ ↦ P_H(Ψ_τ Ω)` is
differentiable near `0` and its derivative is differentiable at `0`. (Formerly justified in the
README by citing CKL-JS Theorem 1.1 (i).) -/
theorem differentiability_conjuncts (hn : 2 ≤ n) {Ω : Set (StableRigidity.Heis n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC2 : StableRigidity.HasC2Boundary Ω)
    {Ψ : ℝ → StableRigidity.Heis n → StableRigidity.Heis n}
    (hΨ : StableRigidity.IsVolumePreservingVariation Ω Ψ) :
    (∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ (StableRigidity.perimeterAlong Ω Ψ) τ) ∧
      DifferentiableAt ℝ (deriv (StableRigidity.perimeterAlong Ω Ψ)) 0 :=
  (perimeterAlong_differentiable hn hΩ hb hC2 hΨ.1 hΨ.2.1).1

/-- **Volume-preserving variations of a boundary with constant `H₀ = h`**: given the first
variation formula (`FirstVariation`, proved for `σ.cbasis`) and `H₀ ≡ h` on `Σ_reg`, along every
volume-preserving variation `P'(0) = 0` and `P''(0) = Hess_h(W, W)`, `W = ∂_τΨ|₀`. -/
theorem vp_derivs_of_HZeroEq (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDefFun Ω ρ O) (σ : HPerimeterData (frontier Ω) c)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E)
    (hFV : σ.FirstVariation b (unitN ρ)) {h : ℝ} (hH : HZeroEq c (unitN ρ) h)
    (hΨ : StableRigidity.IsVolumePreservingVariation Ω Ψ) :
    deriv (StableRigidity.perimeterAlong Ω Ψ) 0 = 0 ∧
      deriv (deriv (StableRigidity.perimeterAlong Ω Ψ)) 0 = σ.hessF b (unitN ρ) h (vel Ψ) (vel Ψ) := by
  obtain ⟨hs, h0, hv⟩ := hΨ
  have hN := isUnitNormal_unitN hD c
  have hn' : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by rw [finrank_complex]; exact hn
  obtain ⟨-, hP1, hP2⟩ := hasDerivAt_perimeterAlong hn hΩ hb hD σ b hs h0
  obtain ⟨-, hV1, hV2⟩ := hasDerivAt_volumeAlong hΩ hb hD σ b hs h0
  -- the volume is constant near `0`
  have hconst : (fun τ => (volume (Ψ τ '' Ω)).toReal) =ᶠ[𝓝 0] fun _ => (volume Ω).toReal := by
    filter_upwards [hv] with τ hτ; rw [hτ]
  have hV1' : σ.deltaV b (unitN ρ) (vel Ψ) = 0 :=
    hV1.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq hconst)
  have hV2' : deriv (deriv fun s => σ.Vc b (unitN ρ) (affFam (vel Ψ) s)) 0 +
      σ.deltaV b (unitN ρ) (acc Ψ) = 0 := by
    have hd : (deriv fun τ => (volume (Ψ τ '' Ω)).toReal) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hconst.eventually_nhds] with τ hτ
      have hτ' : (fun τ => (volume (Ψ τ '' Ω)).toReal) =ᶠ[𝓝 τ] fun _ => (volume Ω).toReal := hτ
      rw [hτ'.deriv_eq, deriv_const]
    exact hV2.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq hd)
  have hW1 : ContDiff ℝ 1 (vel Ψ) := (contDiff_vel hs).of_le (by simp)
  have hW2 : ContDiff ℝ 2 (vel Ψ) := (contDiff_vel hs).of_le (by simp)
  have hA1 : ContDiff ℝ 1 (acc Ψ) := (contDiff_acc hs).of_le (by simp)
  refine ⟨?_, ?_⟩
  · rw [hP1.deriv, hFV.deltaP_eq hH hW1, hV1', mul_zero]
  · rw [hP2.deriv, hFV.deltaP_eq hH hA1, σ.hessF_self hn' hN h hW2]
    linear_combination h * hV2'

end Main

end Var

end PansuC2
