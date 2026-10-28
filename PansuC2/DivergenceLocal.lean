/-
**CKL-RIG Lemma B.1, local form** (`n ≥ 2`, open `𝒱 ⊂ Σ`, `f ∈ L¹_loc(𝒱; σ_H)`).

`𝒱 = S ∩ O` with `O ⊆ V × ℝ` open. "Compact support in `𝒱`": `ψ` vanishes on `S` outside a compact
`K ⊆ O`. "`f ∈ L¹_loc(𝒱; σ_H)`": `1_K f ∈ L¹(σ_H)` for every compact `K ⊆ O`. "`|Y| ≤ C/g` on compact parts":
`|Y||N_H| ≤ C_K` on `S ∩ K` for every compact `K ⊆ O` (`g ≍ |N_H|` in characteristic charts).

Proof: reduction to the one-function form `divergence_extension_cut` of the global proof, applied to the
field `ζ Y` with `ζ` a continuous Urysohn function, `ζ = 1` on `spt ψ`, `spt ζ ⋐ O`; `ζ Y` satisfies the
global bound, and `⟨ζY, ∇(ψψ_τ)⟩ = ⟨Y, ∇(ψψ_τ)⟩` pointwise because `∇(ψψ_τ) = 0` off `spt ψ`.
-/
module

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

/-- `dirDer` vanishes where the function vanishes identically near the point. -/
lemma dirDer_eq_zero_of_eventually {ch : C2Chart E S} (Y : V × ℝ → V) {ψ : V × ℝ → ℝ} {y : E}
    (h : (fun z => ψ (ch.φ z)) =ᶠ[𝓝 y] fun _ => 0) : dirDer ch Y ψ y = 0 :=
  horDer_eq_zero_of_eventually h _

/-- A function vanishing on `S` outside a closed set `K` vanishes identically near every chart point
outside `K`. -/
lemma eventually_zero_of_support {ch : C2Chart E S} {ψ : V × ℝ → ℝ} {K : Set (V × ℝ)}
    (hK : IsClosed K) (hψ : ∀ p ∈ S, p ∉ K → ψ p = 0) {y : E} (hy : y ∈ ch.U) (hyK : ch.φ y ∉ K) :
    (fun z => ψ (ch.φ z)) =ᶠ[𝓝 y] fun _ => 0 := by
  have hc : ContinuousAt ch.φ y := ch.contDiff.continuousOn.continuousAt (ch.isOpen.mem_nhds hy)
  filter_upwards [ch.isOpen.mem_nhds hy, hc.eventually (hK.isOpen_compl.mem_nhds hyK)] with z hz hzK
  exact hψ _ (ch.mapsTo hz) hzK

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- **CKL-RIG Lemma B.1** (`n ≥ 2`), local form: `𝒱 = S ∩ O` open in `Σ`. Let `Y` be a
horizontal tangent field on `𝒱 ∩ Σ_reg` (horizontal part in `ν_H^⊥`), continuous there, with
`|Y||N_H| ≤ C_K` on compact parts `K ⊆ O`, whose weak horizontal divergence on `𝒱 ∩ Σ_reg` is
`f ∈ L¹_loc(𝒱; σ_H)`: `∫ ⟨Y, ∇^H_Σ ψ⟩ dσ_H = −∫ ψ f dσ_H` for every `C¹` function `ψ` with compact
support in `𝒱` vanishing on `{|N_H| ≤ τ}` for some `τ > 0` (i.e. `ψ ∈ C¹_c(𝒱 ∩ Σ_reg)`, compact `Σ`).
Then the identity holds for every `ψ ∈ C¹_c(𝒱)`. -/
theorem divergence_extension_local (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {O : Set (V × ℝ)} (hO : IsOpen O)
    {Y : V × ℝ → V} (hYh : ∀ p ∈ S, p ∈ O → Y p ∈ horSpace (N p))
    (hYc : ∀ i, ContinuousOn (fun y => Y ((c i).φ y))
      {y | y ∈ (c i).U ∧ (c i).φ y ∈ O ∧ (N ((c i).φ y)).1 ≠ 0})
    (hYb : ∀ K, IsCompact K → K ⊆ O → ∃ C, ∀ p ∈ S, p ∈ K → ‖Y p‖ * ‖(N p).1‖ ≤ C)
    {f : V × ℝ → ℝ}
    (hf : ∀ K, IsCompact K → K ⊆ O → σ.Integrable N fun i y => K.indicator f ((c i).φ y))
    (hdiv : ∀ ψ, IsChartC1 c ψ → (∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ p ∈ S, p ∉ K → ψ p = 0) →
      (∃ τ > 0, ∀ p ∈ S, ‖(N p).1‖ ≤ τ → ψ p = 0) →
      σ.integral N (fun i y => dirDer (c i) Y ψ y) =
        -σ.integral N (fun i y => ψ ((c i).φ y) * f ((c i).φ y)))
    {ψ : V × ℝ → ℝ} (hψ : IsChartC1 c ψ)
    (hψK : ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ p ∈ S, p ∉ K → ψ p = 0) :
    σ.integral N (fun i y => dirDer (c i) Y ψ y) =
      -σ.integral N (fun i y => ψ ((c i).φ y) * f ((c i).φ y)) := by
  obtain ⟨K, hK, hKO, hK0⟩ := hψK
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨ζ, hζ1, hζ0, -, hζI⟩ := exists_continuous_one_zero_of_isCompact hK
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKL)
  have hζL : ∀ p, p ∉ L → ζ p = 0 := fun p hp => hζ0 fun hp' => hp (interior_subset hp')
  set Y' : V × ℝ → V := fun p => ζ p • Y p
  have hKc : IsClosed K := hK.isClosed
  -- `Y'` agrees with `Y` wherever a derivative of a function supported in `K` can be nonzero
  have hagree : ∀ g : V × ℝ → ℝ, (∀ p ∈ S, p ∉ K → g p = 0) → ∀ i, ∀ y ∈ (c i).U,
      dirDer (c i) Y' g y = dirDer (c i) Y g y := by
    intro g hg i y hy
    by_cases hyK : (c i).φ y ∈ K
    · simp only [dirDer, Y', hζ1 hyK, Pi.one_apply, one_smul]
    · have h0 := eventually_zero_of_support hKc hg hy hyK
      rw [dirDer_eq_zero_of_eventually _ h0, dirDer_eq_zero_of_eventually _ h0]
  have hint : ∀ g : V × ℝ → ℝ, (∀ p ∈ S, p ∉ K → g p = 0) → ∀ (k : ι → E → ℝ),
      σ.integral N (fun i y => dirDer (c i) Y' g y) = σ.integral N (fun i y => dirDer (c i) Y g y) := by
    intro g hg _
    simp only [HPerimeterData.integral]
    refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
      fun y hy => ?_
    simp only [hagree g hg i y hy]
  rw [← hint ψ hK0 (fun _ _ => 0)]
  have hcutC : ∀ τ > 0, IsChartC1 c (cutoff N τ) := fun τ hτ i y hy =>
    (contDiffAt_cutoff (hN.chart i) hτ hy).contDiffWithinAt
  refine σ.divergence_extension_cut hn h hN (Y := Y') ?_ ?_ ?_ hψ ?_ ?_
  · -- horizontal
    intro p hp
    by_cases hpO : p ∈ O
    · exact Submodule.smul_mem _ _ (hYh p hp hpO)
    · have : ζ p = 0 := hζL p fun h => hpO (hLO h)
      simp only [Y', this, zero_smul]
      exact Submodule.zero_mem _
  · -- continuity on `Σ_reg`
    intro i y hyr
    have hφc : ContinuousAt (c i).φ y :=
      (c i).contDiff.continuousOn.continuousAt ((c i).isOpen.mem_nhds hyr.1)
    by_cases hyO : (c i).φ y ∈ O
    · have hop : IsOpen {y | y ∈ (c i).U ∧ (c i).φ y ∈ O ∧ (N ((c i).φ y)).1 ≠ 0} := by
        have h1 := (c i).contDiff.continuousOn.isOpen_inter_preimage (c i).isOpen hO
        have h2 := isOpen_reg (hN.chart i)
        convert h1.inter h2 using 1
        ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]; tauto
      have hYat : ContinuousAt (fun y => Y ((c i).φ y)) y :=
        (hYc i).continuousAt (hop.mem_nhds ⟨hyr.1, hyO, hyr.2⟩)
      exact ((ζ.continuous.continuousAt.comp hφc).smul hYat).continuousWithinAt
    · have hyL : (c i).φ y ∉ L := fun h => hyO (hLO h)
      have hev : (fun z => Y' ((c i).φ z)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hφc.eventually (hL.isClosed.isOpen_compl.mem_nhds hyL)] with z hz
        simp only [Y', hζL _ hz, zero_smul]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  · -- the global bound
    obtain ⟨C, hC⟩ := hYb L hL hLO
    refine ⟨max C 0, fun p hp => ?_⟩
    simp only [Y', norm_smul, Real.norm_eq_abs]
    have hz := hζI p
    have habs : |ζ p| ≤ 1 := by rw [abs_of_nonneg hz.1]; exact hz.2
    by_cases hpL : p ∈ L
    · have h1 := hC p hp hpL
      calc |ζ p| * ‖Y p‖ * ‖(N p).1‖ = |ζ p| * (‖Y p‖ * ‖(N p).1‖) := by ring
        _ ≤ 1 * max C 0 := mul_le_mul habs (h1.trans (le_max_left _ _)) (by positivity)
            zero_le_one
        _ = max C 0 := one_mul _
    · rw [hζL p hpL, abs_zero, zero_mul, zero_mul]; exact le_max_right _ _
  · -- `ψ f ∈ L¹`
    intro i hi
    obtain ⟨Kc, hKc', hKcU, hKc0⟩ := σ.compactSupport i hi
    have hψc : ContinuousOn (fun y => ψ ((c i).φ y)) (c i).U := (hψ i).continuousOn
    have h1 : IntegrableOn (fun y => ψ ((c i).φ y) * (σ.weight N i y * K.indicator f ((c i).φ y)))
        Kc σ.basis.addHaar :=
      IntegrableOn.continuousOn_mul (hψc.mono hKcU) ((hf K hK hKO i hi).mono_set hKcU) hKc'
    have h2 : IntegrableOn (fun y => ψ ((c i).φ y) * (σ.weight N i y * K.indicator f ((c i).φ y)))
        (c i).U σ.basis.addHaar :=
      integrableOn_of_zero_off (c i).isOpen h1 fun y hyU hyK => by
        simp [weight, hKc0 y hyU hyK]
    refine h2.congr_fun (fun y hy => ?_) (c i).isOpen.measurableSet
    by_cases hyK : (c i).φ y ∈ K
    · simp only [indicator_of_mem hyK]; ring
    · simp only [indicator_of_notMem hyK, hK0 _ ((c i).mapsTo hy) hyK]; ring
  · -- the weak identity for the cut-off functions
    intro τ hτ
    have hg0 : ∀ p ∈ S, p ∉ K → ψ p * cutoff N τ p = 0 := fun p hp hpK => by
      rw [hK0 p hp hpK, zero_mul]
    rw [hint _ hg0 (fun _ _ => 0)]
    exact hdiv _ (fun i => (hψ i).mul (hcutC τ hτ i)) ⟨K, hK, hKO, hg0⟩
      ⟨τ, hτ, fun p _ hp => by rw [cutoff_eq_zero hτ hp, mul_zero]⟩

/-- Non-vacuity of `divergence_extension_local`: the hypotheses hold for `Y = 0`, `f = 0` on any open
`O`. -/
example (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪) (hN : IsUnitNormal S c N)
    {O : Set (V × ℝ)} (hO : IsOpen O) {ψ : V × ℝ → ℝ} (hψ : IsChartC1 c ψ)
    (hψK : ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ p ∈ S, p ∉ K → ψ p = 0) :
    σ.integral N (fun i y => dirDer (c i) (fun _ => (0 : V)) ψ y) =
      -σ.integral N (fun i y => ψ ((c i).φ y) * (fun _ => (0 : ℝ)) ((c i).φ y)) :=
  σ.divergence_extension_local hn h hN hO (Y := fun _ => 0) (f := fun _ => 0)
    (fun _ _ _ => Submodule.zero_mem _)
    (fun _ => continuousOn_const) (fun _ _ _ => ⟨0, fun _ _ _ => by simp⟩)
    (fun K _ _ i _ => by simp) (fun ψ _ _ _ => by
      simp only [HPerimeterData.integral, mul_zero, integral_zero, Finset.sum_const_zero, neg_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [setIntegral_congr_fun (c i).isOpen.measurableSet (g := fun _ => 0) fun y hy => ?_]
      · simp
      · simp only [dirDer]
        rw [lift_eq_of_fderiv hy (v := 0) (by simpa [hor] using (hor_smul ((c i).φ y) 0 0).symm)]
        simp) hψ hψK

end HPerimeterData

end PansuC2
