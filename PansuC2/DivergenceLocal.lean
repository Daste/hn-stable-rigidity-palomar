/-
**CKL-RIG Lemma B.1, local form** (`n ≥ 2`, open `𝒱 ⊂ Σ`, `f ∈ L¹_loc(𝒱; σ_H)`).

`𝒱 = S ∩ O` with `O ⊆ V × ℝ` open. "Compact support in `𝒱`": `ψ` vanishes on `S` outside a compact
`K ⊆ O`. "`f ∈ L¹_loc(𝒱; σ_H)`": `1_K f ∈ L¹(σ_H)` for every compact `K ⊆ O`. "`|Y| ≤ C/g` on compact parts":
`|Y||N_H| ≤ C_K` on `S ∩ K` for every compact `K ⊆ O` (`g ≍ |N_H|` in characteristic charts).

Proof: reduction to the one-function form of the global proof, applied to the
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

end HPerimeterData

end PansuC2
