/-
**CKL-JS Proposition 2.9** (statement) and **CKL-RIG Proposition 3.3** (proof from it).

* `HPerimeterData.LocalPairing`: for every compact `𝒦 ⊂ Σ_reg` with `H₀ ≡ h` on a neighbourhood of `𝒦` and all
  `C¹` fields `W₁, W₂` supported (along `Σ`) in `𝒦`, `Hess_h(W₁, W₂) = 𝒥(φ_{W₁}, φ_{W₂})`. Proved for
  `C²` hypersurfaces in `PairingApprox.lean` (`HPerimeterData.localPairing`, basis `σ.cbasis`);
  the unconditional CKL-RIG Proposition 3.3 is `jacobiForm_alpha_eq_zero_C3` (`TranslationC3.lean`).
* `HPerimeterData.jacobiForm_alpha_eq_zero` (**CKL-RIG Proposition 3.3**, conditional on `LocalPairing`): if
  `H₀ ≡ h` on `Σ_reg`, then `𝒥(α, ψ) = 0` for every `ψ ∈ C¹_c(Σ_reg)`, i.e. `Lα = 0` weakly (CKL-RIG Proposition 3.3,
  `weakJacobi_alpha`). Proof as in the source: `0 = Hess_h(T, W) = Hess_h(ζT, W) = 𝒥(ζα, ψ) = 𝒥(α, ψ)` with
  `W = ψν_H` (extended to a `C¹` ambient field) and `ζ` a cut-off equal to one near `spt ψ`; `Hess_h(T, W) = 0`
  is `hessF_fieldT`.
-/
module

public import PansuC2.Translation
public import PansuC2.RigidityC3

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

/-! ### Speeds of the fields used -/

section Speeds

lemma tan_tiltOf_eq {M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) :
    Real.tan (tiltOf M) = M.2 / ‖M.1‖ := by
  rw [tiltOf, Real.tan_arcsin, show 1 - M.2 ^ 2 = ‖M.1‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _)]

/-- `φ_{ζT} = ζα`. -/
lemma speedFn_smul_eT (N : V × ℝ → V × ℝ) (ζ : V × ℝ → ℝ) {p : V × ℝ}
    (hM : ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1) :
    speedFn N (fun q => ζ q • eT) p = ζ p * alphaFn N p := by
  simp only [speedFn, alphaFn, g1pair_eq, tan_tiltOf_eq hM, Θc, eT, Prod.smul_fst, Prod.smul_snd,
    smul_zero, rip_zero_right, smul_eq_mul, mul_one, zero_add, rip_zero_right, add_zero]
  ring

/-- `φ_{ψν_H} = ψ` (where `ψ = 0` on `Σ_char`). -/
lemma speedFn_smul_nuH (N : V × ℝ → V × ℝ) (ψ : V × ℝ → ℝ) {p : V × ℝ}
    (hψ : (N p).1 = 0 → ψ p = 0) :
    speedFn N (fun q => ψ q • hor q (nuOf (N q))) p = ψ p := by
  simp only [speedFn]
  rw [show ψ p • hor p (nuOf (N p)) = hor p (ψ p • nuOf (N p)) from (hor_smul _ _ _).symm,
    g1pair_hor, rip_rsmul_right, nuOf_eq_smul, rip_rsmul_right, rip_self]
  by_cases h0 : (N p).1 = 0
  · simp [h0, hψ h0]
  · have : ‖(N p).1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    field_simp

end Speeds

/-! ### Locality along the charts -/

section Locality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `𝒥`-density only sees the germs of the functions along the chart. -/
lemma jacDens_congr_left {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}
    {f f' g : V × ℝ → ℝ} {i : ι} {y : E}
    (hf : (fun z => f ((c i).φ z)) =ᶠ[𝓝 y] fun z => f' ((c i).φ z)) :
    jacDens c N f g i y = jacDens c N f' g i y := by
  have hv : f ((c i).φ y) = f' ((c i).φ y) := hf.eq_of_nhds
  simp only [jacDens, gradPair, horDer, hf.fderiv_eq, hv]

lemma jacDens_congr_right {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}
    {f g g' : V × ℝ → ℝ} {i : ι} {y : E}
    (hg : (fun z => g ((c i).φ z)) =ᶠ[𝓝 y] fun z => g' ((c i).φ z)) :
    jacDens c N f g i y = jacDens c N f g' i y := by
  rw [jacDens_comm, jacDens_congr_left hg, jacDens_comm]

lemma jacDens_eq_zero_of_eventually {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}
    {f g : V × ℝ → ℝ} {i : ι} {y : E}
    (hg : (fun z => g ((c i).φ z)) =ᶠ[𝓝 y] fun _ => 0) : jacDens c N f g i y = 0 := by
  simp only [jacDens, gradPair_eq_zero_of_eventually hg, hg.eq_of_nhds, mul_zero, sub_zero]

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c)
  {b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E} {N : V × ℝ → V × ℝ}

/-- **Locality** (the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)), chart form: `Hess_h(U, W) = Hess_h(U', W)` if at every chart point
`U = U'` nearby along the chart or `W = 0` nearby along the chart. -/
lemma hessF_congr_left_chart (h : ℝ) {U U' W : V × ℝ → V × ℝ}
    (hloc : ∀ i, ∀ y ∈ (c i).U, (U ∘ (c i).φ =ᶠ[𝓝 y] U' ∘ (c i).φ) ∨
      (W ∘ (c i).φ =ᶠ[𝓝 y] (0 : V × ℝ → V × ℝ) ∘ (c i).φ)) :
    σ.hessF b N h U W = σ.hessF b N h U' W := by
  have hP : σ.hessP b U W = σ.hessP b U' W := by
    refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
      fun y hy => ?_
    rcases hloc i y hy with h1 | h0
    · simp only [hdensP, gdot, gmix, gB_congr b h1]
    · rw [hdensP_comm, (densities_eq_zero_of_eventually b h0 U).1, hdensP_comm,
        (densities_eq_zero_of_eventually b h0 U').1]
  have hV : σ.hessV b N U W = σ.hessV b N U' W := by
    refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
      fun y hy => ?_
    rcases hloc i y hy with h1 | h0
    · have e1 : U ((c i).φ y) = U' ((c i).φ y) := h1.eq_of_nhds
      simp only [vmix, vB_congr b h1, e1]
    · rw [vmix_comm, (densities_eq_zero_of_eventually b h0 U).2.1, vmix_comm,
        (densities_eq_zero_of_eventually b h0 U').2.1]
  simp only [hessF, hP, hV]

end HPerimeterData

end Locality

/-! ### An ambient cut-off -/

/-- A `C¹` cut-off `ζ = ψ(|N̄_H|/τ)` built from a `C¹` ambient field `N̄`: `ζ = 0` on `{|N̄_H| ≤ τ}`, `ζ = 1`
on `{|N̄_H| ≥ 2τ}`. -/
lemma exists_ambient_cut {Nb : V × ℝ → V × ℝ} (hNb : ContDiff ℝ 1 Nb) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ζ : V × ℝ → ℝ, ContDiff ℝ 1 ζ ∧ (∀ p, ‖(Nb p).1‖ ≤ τ → ζ p = 0) ∧
      (∀ p, 2 * τ ≤ ‖(Nb p).1‖ → ζ p = 1) := by
  refine ⟨fun p => cutψ (‖(Nb p).1‖ / τ), ?_, fun p hp => cutψ_eq_zero ?_,
    fun p hp => cutψ_eq_one ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases h0 : (Nb p).1 = 0
    · have hc : ContinuousAt (fun q => ‖(Nb q).1‖) p := hNb.continuous.continuousAt.fst.norm
      have hlt : ‖(Nb p).1‖ < τ := by rw [h0, norm_zero]; exact hτ
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hc.eventually (gt_mem_nhds hlt)] with q hq
      exact cutψ_eq_zero ((div_le_one hτ).mpr hq.le)
    · have hn : ContDiffAt ℝ 1 (fun q => ‖(Nb q).1‖) p :=
        (contDiffAt_norm ℝ h0).comp p hNb.contDiffAt.fst
      exact contDiff_cutψ.contDiffAt.comp p (hn.div_const τ)
  · exact (div_le_one hτ).mpr hp
  · rw [le_div_iff₀ hτ]; linarith

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c)
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) (N : V × ℝ → V × ℝ)

/-- **CKL-JS Proposition 2.9** (statement): for every compact `𝒦 ⊂ Σ_reg` such that `H₀ ≡ h` on a
neighbourhood of `𝒦`, and all `C¹` fields `W₁, W₂` supported in `𝒦` (zero on `Σ ∖ 𝒦`),
`Hess_h(W₁, W₂) = 𝒥(φ_{W₁}, φ_{W₂})`. -/
def LocalPairing : Prop :=
  ∀ K : Set (V × ℝ), IsCompact K → K ⊆ S → (∀ p ∈ K, (N p).1 ≠ 0) →
  ∀ h : ℝ, (∃ O : Set (V × ℝ), IsOpen O ∧ K ⊆ O ∧
      ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∈ O → (N ((c i).φ y)).1 ≠ 0 → H0C (c i) N y = h) →
  ∀ W₁ W₂ : V × ℝ → V × ℝ, ContDiff ℝ 1 W₁ → ContDiff ℝ 1 W₂ →
    (∀ p ∈ S, p ∉ K → W₁ p = 0) → (∀ p ∈ S, p ∉ K → W₂ p = 0) →
    σ.hessF b N h W₁ W₂ = σ.jacobiForm N (speedFn N W₁) (speedFn N W₂)

variable {σ b N}

/-- **CKL-RIG Proposition 3.3** (conditional on CKL-JS Proposition 2.9): if `H₀ ≡ h` on `Σ_reg`, then
`𝒥(α, ψ) = 0` for every `ψ ∈ C¹_c(Σ_reg)`. -/
theorem jacobiForm_alpha_eq_zero (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) {h : ℝ} (hH : HZeroEq c N h)
    (hLP : σ.LocalPairing b N) {ψ : V × ℝ → ℝ} (hψ : IsRegTest c N ψ) :
    σ.jacobiForm N (alphaFn N) ψ = 0 := by
  obtain ⟨τ, hτ, hψ0⟩ := hψ.2
  obtain ⟨τ₀, hτ₀, hψz⟩ := hψ.eventually_zero hN
  have hcov : ∀ p ∈ S, ∃ i, p ∈ (c i).φ '' (c i).U := fun p hp => σ.exists_chart hp
  -- a `C¹` ambient extension of `N`, and the cut-off
  obtain ⟨Nb, hNb, hNbS⟩ := exists_contDiff_extension hE hS c hcov hN.contDiff
  set τ' := min τ τ₀ / 3 with hτ'
  have hτ'0 : 0 < τ' := by positivity
  have hτ'τ : 3 * τ' ≤ τ := by rw [hτ']; linarith [min_le_left τ τ₀]
  have hτ'τ₀ : 3 * τ' ≤ τ₀ := by rw [hτ']; linarith [min_le_right τ τ₀]
  obtain ⟨ζ, hζ, hζ0, hζ1⟩ := exists_ambient_cut hNb hτ'0
  set U : V × ℝ → V × ℝ := fun p => ζ p • eT
  have hU : ContDiff ℝ 1 U := hζ.smul contDiff_const
  -- the field `W = ψ ν_H`, extended
  set g : V × ℝ → V × ℝ := fun p => ψ p • hor p (nuOf (N p))
  have hg : ∀ i, ContDiffOn ℝ 1 (g ∘ (c i).φ) (c i).U := by
    intro i y hy
    by_cases hlt : ‖(N ((c i).φ y)).1‖ < τ₀
    · have h0 := hψz i y hy hlt
      refine (contDiffAt_const (c := (0 : V × ℝ)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [h0] with z hz
      simp only [Function.comp_apply, g]
      rw [show ψ ((c i).φ z) = 0 from hz, zero_smul]
    · have hreg : (N ((c i).φ y)).1 ≠ 0 := by
        intro h0; apply hlt; rw [h0, norm_zero]; exact hτ₀
      have h1 : ContDiffAt ℝ 1 (fun z => ψ ((c i).φ z)) y :=
        (hψ.1 i).contDiffAt ((c i).isOpen.mem_nhds hy)
      have h2 := contDiffAt_nuHor (hN.chart i) hy hreg
      exact (h1.smul h2).contDiffWithinAt
  obtain ⟨W, hW, hWS⟩ := exists_contDiff_extension hE hS c hcov hg
  -- the compact set `𝒦 = {p ∈ S : |N_H| ≥ τ'}`
  set K : Set (V × ℝ) := S ∩ {p | τ' ≤ ‖(Nb p).1‖}
  have hK : IsCompact K :=
    hS.inter_right (isClosed_le continuous_const hNb.continuous.fst.norm)
  have hKS : K ⊆ S := inter_subset_left
  have hKreg : ∀ p ∈ K, (N p).1 ≠ 0 := by
    intro p hp h0
    have := hp.2
    simp only [mem_ofPred_eq, hNbS p hp.1, h0, norm_zero] at this
    linarith
  have hUK : ∀ p ∈ S, p ∉ K → U p = 0 := by
    intro p hp hpK
    have hlt : ‖(Nb p).1‖ < τ' := by
      by_contra hc; exact hpK ⟨hp, not_lt.mp hc⟩
    simp only [U, hζ0 p hlt.le, zero_smul]
  have hWK : ∀ p ∈ S, p ∉ K → W p = 0 := by
    intro p hp hpK
    have hlt : ‖(Nb p).1‖ < τ' := by
      by_contra hc; exact hpK ⟨hp, not_lt.mp hc⟩
    rw [hNbS p hp] at hlt
    rw [hWS p hp]
    simp only [g, hψ0 p hp (by linarith), zero_smul]
  have hHK : ∃ O : Set (V × ℝ), IsOpen O ∧ K ⊆ O ∧
      ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∈ O → (N ((c i).φ y)).1 ≠ 0 → H0C (c i) N y = h :=
    ⟨univ, isOpen_univ, subset_univ _, fun i y hy _ hreg => hH i y hy hreg⟩
  have hpair := hLP K hK hKS hKreg h hHK U W hU hW hUK hWK
  -- `Hess_h(U, W) = Hess_h(T, W) = 0`
  have hφc : ∀ i, ∀ y ∈ (c i).U, ContinuousAt (c i).φ y := fun i y hy =>
    (c i).contDiff.continuousOn.continuousAt ((c i).isOpen.mem_nhds hy)
  have hUone : ∀ i, ∀ y ∈ (c i).U, τ₀ ≤ ‖(N ((c i).φ y)).1‖ →
      ∀ᶠ z in 𝓝 y, ζ ((c i).φ z) = 1 := by
    intro i y hy hle
    have hgt : 2 * τ' < ‖(Nb ((c i).φ y)).1‖ := by
      rw [hNbS _ ((c i).mapsTo hy)]; linarith
    have hc : ContinuousAt (fun z => ‖(Nb ((c i).φ z)).1‖) y :=
      (hNb.continuous.continuousAt.comp (hφc i y hy)).fst.norm
    filter_upwards [hc.eventually (lt_mem_nhds hgt)] with z hz
    exact hζ1 _ hz.le
  have hloc : ∀ i, ∀ y ∈ (c i).U, (U ∘ (c i).φ =ᶠ[𝓝 y] fieldT ∘ (c i).φ) ∨
      (W ∘ (c i).φ =ᶠ[𝓝 y] (0 : V × ℝ → V × ℝ) ∘ (c i).φ) := by
    intro i y hy
    by_cases hlt : ‖(N ((c i).φ y)).1‖ < τ₀
    · right
      filter_upwards [hψz i y hy hlt, (c i).isOpen.mem_nhds hy] with z hz hzU
      simp only [Function.comp_apply, Pi.zero_apply]
      rw [hWS _ ((c i).mapsTo hzU)]
      simp only [g]
      rw [show ψ ((c i).φ z) = 0 from hz, zero_smul]
    · left
      filter_upwards [hUone i y hy (not_lt.mp hlt)] with z hz
      simp only [Function.comp_apply, U, fieldT, hz, one_smul]
  have hzero : σ.hessF b N h U W = 0 := by
    rw [σ.hessF_congr_left_chart h hloc]
    exact σ.hessF_fieldT b hN h hW
  -- `𝒥(φ_U, φ_W) = 𝒥(α, ψ)`
  have hJ : σ.jacobiForm N (speedFn N U) (speedFn N W) = σ.jacobiForm N (alphaFn N) ψ := by
    simp only [jacobiForm, HPerimeterData.integral]
    refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
      fun y hy => ?_
    -- the second slot: `φ_W = ψ` along the chart
    have hWψ : (fun z => speedFn N W ((c i).φ z)) =ᶠ[𝓝 y] fun z => ψ ((c i).φ z) := by
      filter_upwards [(c i).isOpen.mem_nhds hy] with z hz
      have hp := (c i).mapsTo hz
      have e : speedFn N W ((c i).φ z) = speedFn N g ((c i).φ z) := by
        simp only [speedFn, hWS _ hp]
      rw [e]
      exact speedFn_smul_nuH N ψ fun h0 =>
        hψ0 _ hp (by rw [h0, norm_zero]; exact hτ.le)
    rw [jacDens_congr_right hWψ]
    by_cases hlt : ‖(N ((c i).φ y)).1‖ < τ₀
    · rw [jacDens_eq_zero_of_eventually (hψz i y hy hlt),
        jacDens_eq_zero_of_eventually (hψz i y hy hlt)]
    · have hUα : (fun z => speedFn N U ((c i).φ z)) =ᶠ[𝓝 y] fun z => alphaFn N ((c i).φ z) := by
        filter_upwards [hUone i y hy (not_lt.mp hlt), (c i).isOpen.mem_nhds hy] with z hz hzU
        rw [speedFn_smul_eT N ζ (hN.unit _ ((c i).mapsTo hzU)), hz, one_mul]
      rw [jacDens_congr_left hUα]
  rw [← hJ, ← hpair, hzero]

/-- **CKL-RIG Proposition 3.3** (`Lα = 0` weakly), conditional on CKL-JS Proposition 2.9: if `H₀ ≡ h` on `Σ_reg`, then
`𝒥(α, ψ) = ∫ 0·ψ dσ_H` for every `ψ ∈ C¹_c(Σ_reg)`. -/
theorem weakJacobi_alpha (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) {h : ℝ} (hH : HZeroEq c N h)
    (hLP : σ.LocalPairing b N) : σ.WeakJacobi N (alphaFn N) fun _ => 0 := by
  intro ψ hψ
  rw [σ.jacobiForm_alpha_eq_zero hE hS hN hH hLP hψ]
  simp [HPerimeterData.integral]

end HPerimeterData

end PansuC2
