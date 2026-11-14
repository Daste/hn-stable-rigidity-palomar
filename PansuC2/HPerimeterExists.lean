/-
Existence of the integration data `HPerimeterData` on a compact atlas hypersurface (a partition of
unity subordinate to the charts with compact chart supports), and non-vacuity of the first-variation
statements on the model sphere `𝒮_a` (`modelAtlas`).
-/
module

public import PansuC2.StationaryH0
public import PansuC2.ModelAtlas

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

/-- **Every compact atlas hypersurface carries `HPerimeterData`**: if `S` is compact and covered by the
images of the charts `c i`, `i ∈ s`, each injective on its domain, there is a partition of unity on `S`
subordinate to the charts with compact chart supports. -/
theorem exists_HPerimeterData {S : Set (V × ℝ)} {ι : Type*} (c : ι → C2Chart E S) (s : Finset ι)
    (hS : IsCompact S) (hcov : ∀ p ∈ S, ∃ i ∈ s, p ∈ (c i).φ '' (c i).U)
    (hinj : ∀ i ∈ s, InjOn (c i).φ (c i).U) : Nonempty (HPerimeterData S c) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨⟨s, fun i _ => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun p hp => ?_, fun i => isEmptyElim i, hinj, fun i => isEmptyElim i,
      Module.finBasis ℝ E⟩⟩
    obtain ⟨i, -, -⟩ := hcov p hp
    exact isEmptyElim i
  -- local data at every point of `S`
  have hloc : ∀ p, ∃ i : ι, ∃ L : Set E, ∃ A : Set (V × ℝ), p ∈ S →
      i ∈ s ∧ IsCompact L ∧ L ⊆ (c i).U ∧ IsOpen A ∧ p ∈ A ∧ A ∩ S ⊆ (c i).φ '' L := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨i, hi, y, hy, rfl⟩ := hcov p hp
      obtain ⟨L, hLc, hyL, hLU⟩ := exists_compact_between (isCompact_singleton (x := y))
        (c i).isOpen (singleton_subset_iff.mpr hy)
      have hyL' : y ∈ interior L := hyL rfl
      obtain ⟨A, hAo, hpA, hAS⟩ := mem_nhdsWithin.mp
        ((c i).nhds_image y hy _ (isOpen_interior.mem_nhds hyL'))
      exact ⟨i, L, A, fun _ => ⟨hi, hLc, hLU, hAo, hpA,
        hAS.trans (image_mono interior_subset)⟩⟩
    · exact ⟨Classical.arbitrary ι, ∅, ∅, fun h => absurd h hp⟩
  choose ic L A hdat using hloc
  obtain ⟨t, htS, hcovt⟩ := hS.elim_nhds_subcover A fun p hp =>
    ((hdat p hp).2.2.2.1).mem_nhds (hdat p hp).2.2.2.2.1
  set O : ι → Set (V × ℝ) := fun i => ⋃ p ∈ t.filter (fun p => ic p = i), A p
  set K : ι → Set E := fun i => ⋃ p ∈ t.filter (fun p => ic p = i), L p
  have hOo : ∀ i, IsOpen (O i) := fun i => isOpen_biUnion fun p hp =>
    (hdat p (htS p (Finset.mem_filter.mp hp).1)).2.2.2.1
  have hKc : ∀ i, IsCompact (K i) := fun i => (t.filter _).isCompact_biUnion fun p hp =>
    (hdat p (htS p (Finset.mem_filter.mp hp).1)).2.1
  have hKU : ∀ i, K i ⊆ (c i).U := by
    intro i
    refine iUnion₂_subset fun p hp => ?_
    obtain ⟨hpt, hpi⟩ := Finset.mem_filter.mp hp
    have := (hdat p (htS p hpt)).2.2.1
    rw [hpi] at this
    exact this
  have hOS : ∀ i, O i ∩ S ⊆ (c i).φ '' K i := by
    intro i q ⟨hq, hqS⟩
    obtain ⟨p, hp, hqA⟩ := mem_iUnion₂.mp hq
    obtain ⟨hpt, hpi⟩ := Finset.mem_filter.mp hp
    have := (hdat p (htS p hpt)).2.2.2.2.2 ⟨hqA, hqS⟩
    rw [hpi] at this
    obtain ⟨y, hyL, hyq⟩ := this
    exact ⟨y, mem_biUnion hp hyL, hyq⟩
  have hOs : ∀ i ∉ s, O i = ∅ := by
    intro i hi
    refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.mp hq
    obtain ⟨hpt, hpi⟩ := Finset.mem_filter.mp hp
    exact hi (hpi ▸ (hdat p (htS p hpt)).1)
  have hScov : S ⊆ ⋃ i, O i := by
    intro q hq
    obtain ⟨p, hp, hqA⟩ := mem_iUnion₂.mp (hcovt hq)
    exact mem_iUnion.mpr ⟨ic p, mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, hqA⟩⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V × ℝ) hS.isClosed O hOo hScov
  have hzero : ∀ i ∉ s, ∀ p, f i p = 0 := by
    intro i hi p
    by_contra h
    have : p ∈ O i := hf i (subset_tsupport _ h)
    rw [hOs i hi] at this
    exact this
  refine ⟨⟨s, fun i p => f i p, fun i => (f i).contMDiff.continuous, fun i p => f.nonneg i p,
    fun p hp => ?_, fun i hi p hp hne => ?_, hinj,
    fun i hi => ⟨K i, hKc i, hKU i, fun y hy hyK => ?_⟩, Module.finBasis ℝ E⟩⟩
  · have h1 := f.sum_eq_one hp
    rw [finsum_eq_sum_of_support_subset (fun i => f i p) (s := s)] at h1
    · exact h1
    · intro i hi
      by_contra h
      exact hi (hzero i h p)
  · obtain ⟨y, hy, rfl⟩ := hOS i ⟨hf i (subset_tsupport _ hne), hp⟩
    exact ⟨y, hKU i hy, rfl⟩
  · by_contra hne
    obtain ⟨y', hy', hyy'⟩ := hOS i ⟨hf i (subset_tsupport _ hne), (c i).mapsTo hy⟩
    exact hyK ((hinj i hi (hKU i hy') hy hyy') ▸ hy')

/-! ### The model sphere -/

end PansuC2
