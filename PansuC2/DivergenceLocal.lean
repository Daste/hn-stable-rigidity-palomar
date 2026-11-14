/-
Support lemma for the local form of CKL-RIG Lemma B.1: a function vanishing on `S` outside a closed
set `K` vanishes identically near every chart point outside `K` (`eventually_zero_of_support`).
-/
module

public import PansuC2.HorizontalConstancyC1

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

end PansuC2
