/-
T1, step 2a: a global defining function for a domain with `C²` boundary, and its unit normal.

* `IsDefFun Ω ρ O`: `ρ ∈ C²(ℍⁿ)`, `O ⊇ ∂Ω` open, `dρ ≠ 0` on `O`, `Ω ∩ O = {ρ < 0} ∩ O`.
* `exists_isDefFun`: an open set with `C²` boundary in the sense of `StableRigidity.HasC2Boundary`
  has a global defining function (glue the local defining functions with a smooth partition of
  unity; at a boundary point all local defining functions have positively proportional
  differentials, `fderiv_pos_proportional`).
* `unitN ρ`: the unit normal in frame coordinates, `N = (∇_z ρ − (∂_t ρ) J z, ∂_t ρ)/|·|`, with
  `g₁(N, v) = |·|⁻¹ dρ(v)` (`g1pair_unitN`): `N` is `g₁`-orthogonal to `ker dρ` and points to
  `{ρ > 0}`, the exterior of `Ω`.
-/
module

public import PansuC2.T1.Setup
public import PansuC2.Surface

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ}


/-- `ρ` is a global `C²` defining function of `Ω` near its boundary, on the open set `O ⊇ ∂Ω`. -/
structure IsDefFun (Ω : Set (StableRigidity.Heis n)) (ρ : (StableRigidity.Heis n) → ℝ) (O : Set (StableRigidity.Heis n)) : Prop where
  contDiff : ContDiff ℝ 2 ρ
  isOpen : IsOpen O
  frontier_subset : frontier Ω ⊆ O
  fderiv_ne : ∀ x ∈ O, fderiv ℝ ρ x ≠ 0
  inter_eq : Ω ∩ O = {x ∈ O | ρ x < 0}

/-! ### Linear algebra: functionals with nested negative half-spaces are proportional -/

lemma exists_pos_smul_of_neg_imp {ℓ ℓ' : (StableRigidity.Heis n) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0)
    (h : ∀ v, ℓ v < 0 → ℓ' v ≤ 0) : ∃ c : ℝ, 0 < c ∧ ℓ' = c • ℓ := by
  obtain ⟨u0, hu0⟩ : ∃ u, ℓ u ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hℓ (ContinuousLinearMap.ext hc)
  set u := (ℓ u0)⁻¹ • u0
  have hu : ℓ u = 1 := by simp [u, hu0]
  set c := ℓ' u
  have hc0 : 0 ≤ c := by
    have := h (-u) (by simp [hu])
    simp only [map_neg] at this
    linarith
  -- `ℓ'` vanishes on `ker ℓ`
  have hker : ∀ k, ℓ k = 0 → ℓ' k = 0 := by
    intro k hk
    have h1 : ∀ t : ℝ, 0 < t → ℓ' k ≤ t * c := by
      intro t ht
      have := h (k - t • u) (by simp [hk, hu, ht])
      simp only [map_sub, map_smul, smul_eq_mul] at this
      linarith
    have h2 : ∀ t : ℝ, 0 < t → -ℓ' k ≤ t * c := by
      intro t ht
      have := h (-k - t • u) (by simp [hk, hu, ht])
      simp only [map_sub, map_neg, map_smul, smul_eq_mul] at this
      linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc1 : 0 < c + 1 := by linarith
      have := h2 (-ℓ' k / (2 * (c + 1))) (div_pos (by linarith) (by linarith))
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at this
      nlinarith
    · have hc1 : 0 < c + 1 := by linarith
      have := h1 (ℓ' k / (2 * (c + 1))) (div_pos (by linarith) (by linarith))
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at this
      nlinarith
  have hall : ∀ v, ℓ' v = c * ℓ v := by
    intro v
    have hk := hker (v - ℓ v • u) (by simp [hu])
    simp only [map_sub, map_smul, smul_eq_mul] at hk
    rw [sub_eq_zero] at hk
    rw [hk]; ring
  have hcpos : 0 < c := by
    rcases hc0.lt_or_eq with h' | h'
    · exact h'
    · exfalso; apply hℓ'
      refine ContinuousLinearMap.ext fun v => ?_
      rw [hall v, ← h']; simp
  exact ⟨c, hcpos, ContinuousLinearMap.ext fun v => by rw [hall v]; simp⟩

/-! ### Local defining functions at a boundary point -/

section Local

variable {Ω : Set (StableRigidity.Heis n)} {W : Set (StableRigidity.Heis n)} {f : (StableRigidity.Heis n) → ℝ} {q : (StableRigidity.Heis n)}

/-- A local defining function vanishes at boundary points. -/
lemma localDef_eq_zero (hΩ : IsOpen Ω) (hW : IsOpen W) (hf : ContinuousOn f W)
    (heq : Ω ∩ W = {x ∈ W | f x < 0}) (hq : q ∈ frontier Ω) (hqW : q ∈ W) : f q = 0 := by
  have hnot : q ∉ Ω := by rw [hΩ.frontier_eq] at hq; exact hq.2
  have h1 : ¬ f q < 0 := by
    intro h
    have : q ∈ {x ∈ W | f x < 0} := ⟨hqW, h⟩
    rw [← heq] at this
    exact hnot this.1
  have h2 : f q ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hev : ∀ᶠ x in 𝓝 q, 0 < f x ∧ x ∈ W :=
      ((hf.continuousAt (hW.mem_nhds hqW)).eventually (lt_mem_nhds hpos)).and (hW.mem_nhds hqW)
    have hcl := frontier_subset_closure hq
    rw [mem_closure_iff_frequently] at hcl
    obtain ⟨x, hxΩ, hx, hxW⟩ := (hcl.and_eventually hev).exists
    have : x ∈ Ω ∩ W := ⟨hxΩ, hxW⟩
    rw [heq] at this
    linarith [this.2]
  linarith [not_lt.mp h1]

lemma localDef_eventually (hΩ : IsOpen Ω) (hW : IsOpen W) (hf : ContinuousOn f W)
    (hfd : DifferentiableAt ℝ f q) (heq : Ω ∩ W = {x ∈ W | f x < 0}) (hq : q ∈ frontier Ω)
    (hqW : q ∈ W) (v : (StableRigidity.Heis n)) :
    (fderiv ℝ f q v < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), q + t • v ∈ Ω) ∧
      (0 < fderiv ℝ f q v → ∀ᶠ t in 𝓝[>] (0 : ℝ), q + t • v ∉ Ω) := by
  have h0 := localDef_eq_zero hΩ hW hf heq hq hqW
  -- the line `t ↦ f (q + t v)`
  have hline : HasDerivAt (fun t : ℝ => f (q + t • v)) (fderiv ℝ f q v) 0 := by
    have hl : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have hfd' : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • v) := by
      simpa using hfd.hasFDerivAt
    exact hfd'.comp_hasDerivAt (0 : ℝ) hl
  have hslope := hline.tendsto_slope_zero_right
  simp only [zero_add, zero_smul, add_zero, h0, sub_zero, smul_eq_mul] at hslope
  have hW' : ∀ᶠ t in 𝓝[>] (0 : ℝ), q + t • v ∈ W := by
    have hc : ContinuousAt (fun t : ℝ => q + t • v) 0 := by fun_prop
    have := hc.eventually_mem (hW.mem_nhds (by simpa using hqW))
    exact this.filter_mono nhdsWithin_le_nhds
  constructor
  · intro hneg
    filter_upwards [hslope.eventually (gt_mem_nhds hneg), hW', self_mem_nhdsWithin] with t ht htW
      htpos
    have htpos' : (0 : ℝ) < t := htpos
    have hft : f (q + t • v) < 0 := by
      have := mul_neg_of_pos_of_neg htpos' ht
      rwa [← mul_assoc, mul_inv_cancel₀ htpos'.ne', one_mul] at this
    have : q + t • v ∈ Ω ∩ W := by rw [heq]; exact ⟨htW, hft⟩
    exact this.1
  · intro hpos
    filter_upwards [hslope.eventually (lt_mem_nhds hpos), hW', self_mem_nhdsWithin] with t ht htW
      htpos
    have htpos' : (0 : ℝ) < t := htpos
    have hft : 0 < f (q + t • v) := by
      have := mul_pos htpos' ht
      rwa [← mul_assoc, mul_inv_cancel₀ htpos'.ne', one_mul] at this
    intro hmem
    have : q + t • v ∈ Ω ∩ W := ⟨hmem, htW⟩
    rw [heq] at this
    linarith [this.2]

/-- Two local defining functions at a boundary point have positively proportional
differentials. -/
lemma fderiv_pos_proportional (hΩ : IsOpen Ω) {W' : Set (StableRigidity.Heis n)} {f' : (StableRigidity.Heis n) → ℝ} (hW : IsOpen W)
    (hW' : IsOpen W') (hf : ContinuousOn f W) (hf' : ContinuousOn f' W')
    (hfd : DifferentiableAt ℝ f q) (hfd' : DifferentiableAt ℝ f' q)
    (heq : Ω ∩ W = {x ∈ W | f x < 0}) (heq' : Ω ∩ W' = {x ∈ W' | f' x < 0})
    (hq : q ∈ frontier Ω) (hqW : q ∈ W) (hqW' : q ∈ W') (hne : fderiv ℝ f q ≠ 0)
    (hne' : fderiv ℝ f' q ≠ 0) : ∃ c : ℝ, 0 < c ∧ fderiv ℝ f' q = c • fderiv ℝ f q := by
  refine exists_pos_smul_of_neg_imp hne hne' fun v hv => ?_
  by_contra hpos
  push Not at hpos
  have h1 := (localDef_eventually hΩ hW hf hfd heq hq hqW v).1 hv
  have h2 := (localDef_eventually hΩ hW' hf' hfd' heq' hq hqW' v).2 hpos
  exact (h1.and h2).exists.elim fun t ht => ht.2 ht.1

end Local

/-! ### Existence of a global defining function -/

/-- **A domain with `C²` boundary has a global `C²` defining function.** -/
theorem exists_isDefFun {Ω : Set (StableRigidity.Heis n)} (hΩ : IsOpen Ω) (hC2 : StableRigidity.HasC2Boundary Ω) :
    ∃ ρ O, IsDefFun Ω ρ O := by
  classical
  unfold StableRigidity.HasC2Boundary at hC2
  choose W hWo hpW f hf hdf heq using hC2
  let ι := frontier Ω
  let Wi : ι → Set (StableRigidity.Heis n) := fun i => W i.1 i.2
  let fi : ι → (StableRigidity.Heis n) → ℝ := fun i => f i.1 i.2
  obtain ⟨θ, hθ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, (StableRigidity.Heis n)) isClosed_frontier Wi
    (fun i => hWo i.1 i.2) (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hpW q hq⟩)
  set ρ : (StableRigidity.Heis n) → ℝ := fun x => ∑ᶠ i, θ i x • fi i x with hρ
  have hθc : ∀ i, ContDiff ℝ ∞ (θ i) := fun i =>
    contMDiff_iff_contDiff.mp (θ i).contMDiff
  have hfiW : ∀ i, ∀ x ∈ tsupport (θ i), x ∈ Wi i := fun i x hx => hθ i hx
  have hfiC : ∀ i, ∀ x ∈ Wi i, ContDiffAt ℝ 2 (fi i) x := fun i x hx =>
    (hf i.1 i.2).contDiffAt ((hWo i.1 i.2).mem_nhds hx)
  -- `ρ ∈ C²`
  have hρC : ContDiff ℝ 2 ρ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact θ.contDiffAt_finsum fun i hx => hfiC i x (hfiW i x hx)
  -- local finite-sum form of `ρ`
  have hloc : ∀ x, ρ =ᶠ[𝓝 x] fun y => ∑ i ∈ θ.fintsupport x, θ i y • fi i y := by
    intro x
    filter_upwards [θ.eventually_fintsupport_subset x] with y hy
    simp only [hρ]
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    refine hy ((θ.mem_fintsupport_iff y i).mpr (subset_tsupport _ ?_))
    intro h0
    exact hi (by simp [h0])
  have hloc_pt : ∀ x, ρ x = ∑ i ∈ θ.fintsupport x, θ i x • fi i x := fun x => (hloc x).eq_of_nhds
  -- the derivative of `ρ` at a boundary point
  have hdρ : ∀ q ∈ frontier Ω, fderiv ℝ ρ q = ∑ i ∈ θ.fintsupport q, θ i q • fderiv ℝ (fi i) q := by
    intro q hq
    rw [(hloc q).fderiv_eq]
    have hd : ∀ i ∈ θ.fintsupport q, HasFDerivAt (fun y => θ i y • fi i y)
        (θ i q • fderiv ℝ (fi i) q + fi i q • fderiv ℝ (θ i) q) q := by
      intro i hi
      have hqW := hfiW i q ((θ.mem_fintsupport_iff q i).mp hi)
      have h1 := ((hθc i).differentiable (by simp) q).hasFDerivAt
      have h2 := ((hfiC i q hqW).differentiableAt (by norm_num)).hasFDerivAt
      exact h1.mul h2
    rw [(HasFDerivAt.fun_sum hd).fderiv]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hqW := hfiW i q ((θ.mem_fintsupport_iff q i).mp hi)
    have h0 : fi i q = 0 := localDef_eq_zero hΩ (hWo i.1 i.2)
      ((hf i.1 i.2).continuousOn) (heq i.1 i.2) hq hqW
    rw [h0, zero_smul, add_zero]
  have hρne : ∀ q ∈ frontier Ω, fderiv ℝ ρ q ≠ 0 := by
    intro q hq
    set i0 : ι := ⟨q, hq⟩
    have hprop : ∀ i ∈ θ.fintsupport q, ∃ c : ℝ, 0 < c ∧
        fderiv ℝ (fi i) q = c • fderiv ℝ (fi i0) q := by
      intro i hi
      have hqW := hfiW i q ((θ.mem_fintsupport_iff q i).mp hi)
      exact fderiv_pos_proportional hΩ (hWo q hq) (hWo i.1 i.2) (hf q hq).continuousOn
        (hf i.1 i.2).continuousOn ((hfiC i0 q (hpW q hq)).differentiableAt (by norm_num))
        ((hfiC i q hqW).differentiableAt (by norm_num)) (heq q hq) (heq i.1 i.2) hq (hpW q hq)
        hqW (hdf q hq q (hpW q hq)) (hdf i.1 i.2 q hqW)
    choose! c hcpos hc using hprop
    have hsum : ∑ i ∈ θ.fintsupport q, θ i q • fderiv ℝ (fi i) q =
        (∑ i ∈ θ.fintsupport q, θ i q * c i) • fderiv ℝ (fi i0) q := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hc i hi, smul_smul]
    rw [hdρ q hq, hsum]
    refine smul_ne_zero ?_ (hdf q hq q (hpW q hq))
    obtain ⟨j, hj⟩ := θ.exists_pos_of_mem hq
    have hjmem : j ∈ θ.fintsupport q :=
      (θ.mem_fintsupport_iff q j).mpr (subset_tsupport _ hj.ne')
    refine (Finset.sum_pos' (fun i hi => mul_nonneg (θ.nonneg i q) (hcpos i hi).le)
      ⟨j, hjmem, mul_pos hj (hcpos j hjmem)⟩).ne'
  -- the open set `O`
  set O : Set (StableRigidity.Heis n) := {x | fderiv ℝ ρ x ≠ 0} ∩ {x | 0 < ∑ᶠ i, θ i x}
  have hsumc : Continuous fun x => ∑ᶠ i, θ i x :=
    (contMDiff_iff_contDiff.mp θ.contMDiff_sum).continuous
  have hOo : IsOpen O := by
    refine IsOpen.inter ?_ (isOpen_lt continuous_const hsumc)
    exact isOpen_ne_fun (hρC.continuous_fderiv (by norm_num)) continuous_const
  refine ⟨ρ, O, ⟨hρC, hOo, fun q hq => ⟨hρne q hq, by
    show 0 < ∑ᶠ i, θ i q
    rw [θ.sum_eq_one hq]; exact one_pos⟩, fun x hx => hx.1, ?_⟩⟩
  -- `Ω ∩ O = {ρ < 0} ∩ O`
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hxΩ, hxO⟩
    refine ⟨hxO, ?_⟩
    rw [hloc_pt x]
    have hterm : ∀ i ∈ θ.fintsupport x, θ i x • fi i x ≤ 0 := by
      intro i hi
      by_cases h0 : θ i x = 0
      · simp [h0]
      · have hxW := hfiW i x (subset_tsupport _ h0)
        have : x ∈ Ω ∩ Wi i := ⟨hxΩ, hxW⟩
        rw [heq i.1 i.2] at this
        rw [smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (θ.nonneg i x) this.2.le
    obtain ⟨j, hj⟩ : ∃ j, 0 < θ j x := by
      by_contra hc
      push Not at hc
      have : ∑ᶠ i, θ i x = 0 :=
        finsum_eq_zero_of_forall_eq_zero fun i => le_antisymm (hc i) (θ.nonneg i x)
      have h2 : 0 < ∑ᶠ i, θ i x := hxO.2
      linarith
    have hjmem : j ∈ θ.fintsupport x :=
      (θ.mem_fintsupport_iff x j).mpr (subset_tsupport _ hj.ne')
    have hjW := hfiW j x (subset_tsupport _ hj.ne')
    have hjneg : θ j x • fi j x < 0 := by
      have : x ∈ Ω ∩ Wi j := ⟨hxΩ, hjW⟩
      rw [heq j.1 j.2] at this
      rw [smul_eq_mul]
      exact mul_neg_of_pos_of_neg hj this.2
    have := Finset.sum_lt_sum (f := fun i => θ i x • fi i x) (g := fun _ => (0 : ℝ)) hterm
      ⟨j, hjmem, hjneg⟩
    simpa using this
  · rintro ⟨hxO, hneg⟩
    refine ⟨?_, hxO⟩
    by_contra hxΩ
    have hnonneg : 0 ≤ ρ x := by
      rw [hloc_pt x]
      refine Finset.sum_nonneg fun i hi => ?_
      by_cases h0 : θ i x = 0
      · simp [h0]
      · have hxW := hfiW i x (subset_tsupport _ h0)
        have : ¬ fi i x < 0 := by
          intro hlt
          have : x ∈ {y ∈ Wi i | fi i y < 0} := ⟨hxW, hlt⟩
          rw [← heq i.1 i.2] at this
          exact hxΩ this.1
        rw [smul_eq_mul]
        exact mul_nonneg (θ.nonneg i x) (not_lt.mp this)
    linarith

/-! ### Consequences -/

namespace IsDefFun

variable {Ω : Set (StableRigidity.Heis n)} {ρ : (StableRigidity.Heis n) → ℝ} {O : Set (StableRigidity.Heis n)}

lemma differentiable (h : IsDefFun Ω ρ O) : Differentiable ℝ ρ :=
  h.contDiff.differentiable (by norm_num)

lemma continuous (h : IsDefFun Ω ρ O) : Continuous ρ := h.contDiff.continuous

/-- On `O`, the boundary is the zero set of `ρ`. -/
lemma mem_frontier_iff (h : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) {x : (StableRigidity.Heis n)} (hx : x ∈ O) :
    x ∈ frontier Ω ↔ ρ x = 0 := by
  constructor
  · intro hq
    exact localDef_eq_zero hΩ h.isOpen h.continuous.continuousOn h.inter_eq hq hx
  · intro h0
    have hnot : x ∉ Ω := by
      intro hxΩ
      have : x ∈ Ω ∩ O := ⟨hxΩ, hx⟩
      rw [h.inter_eq] at this
      linarith [this.2]
    rw [hΩ.frontier_eq]
    refine ⟨?_, hnot⟩
    -- a direction of descent
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ ρ x v < 0 := by
      by_contra hc
      push Not at hc
      apply h.fderiv_ne x hx
      refine ContinuousLinearMap.ext fun v => ?_
      have h1 := hc v
      have h2 := hc (-v)
      simp only [map_neg] at h2
      simp only [_root_.zero_apply]
      linarith
    have hline : HasDerivAt (fun t : ℝ => ρ (x + t • v)) (fderiv ℝ ρ x v) 0 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hfd' : HasFDerivAt ρ (fderiv ℝ ρ x) (x + (0 : ℝ) • v) := by
        simpa using (h.differentiable x).hasFDerivAt
      exact hfd'.comp_hasDerivAt (0 : ℝ) hl
    have hslope := hline.tendsto_slope_zero_right
    simp only [zero_add, zero_smul, add_zero, h0, sub_zero, smul_eq_mul] at hslope
    have hO' : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ O := by
      have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
      have := hc.eventually_mem (h.isOpen.mem_nhds (by simpa using hx))
      exact this.filter_mono nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ Ω := by
      filter_upwards [hslope.eventually (gt_mem_nhds hv), hO', self_mem_nhdsWithin] with t ht htO
        htpos
      have htpos' : (0 : ℝ) < t := htpos
      have hft : ρ (x + t • v) < 0 := by
        have := mul_neg_of_pos_of_neg htpos' ht
        rwa [← mul_assoc, mul_inv_cancel₀ htpos'.ne', one_mul] at this
      have : x + t • v ∈ Ω ∩ O := by rw [h.inter_eq]; exact ⟨htO, hft⟩
      exact this.1
    have htend : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
      have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto htend hev

lemma eq_zero_of_mem_frontier (h : IsDefFun Ω ρ O) (hΩ : IsOpen Ω) {x : (StableRigidity.Heis n)}
    (hx : x ∈ frontier Ω) : ρ x = 0 :=
  (h.mem_frontier_iff hΩ (h.frontier_subset hx)).mp hx

/-- Version of `eq_zero_of_mem_frontier` not needing `IsOpen Ω` (from `inter_eq`). -/
lemma eq_zero_of_mem_frontier' (h : IsDefFun Ω ρ O) {x : (StableRigidity.Heis n)}
    (hx : x ∈ frontier Ω) : ρ x = 0 := by
  have hxO := h.frontier_subset hx
  have h1 : ¬ ρ x < 0 := by
    intro hlt
    have : x ∈ {y ∈ O | ρ y < 0} := ⟨hxO, hlt⟩
    rw [← h.inter_eq] at this
    -- `x ∈ Ω ∩ O` and `x ∈ frontier Ω`; the interior of `Ω ∩ O` lies in `interior Ω`
    have hint : x ∈ interior Ω := by
      have hopen : IsOpen {y ∈ O | ρ y < 0} :=
        h.isOpen.inter (isOpen_lt h.continuous continuous_const)
      rw [← h.inter_eq] at hopen
      exact interior_mono inter_subset_left (hopen.interior_eq ▸ this)
    exact hx.2 hint
  have h2 : ρ x ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hev : ∀ᶠ y in 𝓝 x, 0 < ρ y ∧ y ∈ O :=
      (h.continuous.continuousAt.eventually (lt_mem_nhds hpos)).and (h.isOpen.mem_nhds hxO)
    have hcl := hx.1
    rw [mem_closure_iff_frequently] at hcl
    obtain ⟨y, hyΩ, hy, hyO⟩ := (hcl.and_eventually hev).exists
    have : y ∈ Ω ∩ O := ⟨hyΩ, hyO⟩
    rw [h.inter_eq] at this
    linarith [this.2]
  linarith [not_lt.mp h1]

end IsDefFun

/-! ### The unit normal of a defining function -/

section Normal

/-- The horizontal gradient part `∇_z ρ(x) = Σ_k ∂_{(e_k,0)} ρ(x) e_k`. -/
def gradZ (ρ : (StableRigidity.Heis n) → ℝ) (x : (StableRigidity.Heis n)) : (EuclideanSpace ℂ (Fin n)) :=
  ∑ k, fderiv ℝ ρ x ((eV k : (EuclideanSpace ℂ (Fin n))), (0 : ℝ)) • (eV k : (EuclideanSpace ℂ (Fin n)))

/-- The (unnormalized) normal in frame coordinates, `(∇_z ρ − (∂_t ρ) J z, ∂_t ρ)`. -/
def rawN (ρ : (StableRigidity.Heis n) → ℝ) (x : (StableRigidity.Heis n)) : (StableRigidity.Heis n) :=
  (gradZ ρ x - fderiv ℝ ρ x ((0 : (EuclideanSpace ℂ (Fin n))), (1 : ℝ)) • (I • x.1), fderiv ℝ ρ x ((0 : (EuclideanSpace ℂ (Fin n))), (1 : ℝ)))

/-- The frame norm `|M| = √(|M_H|² + M_T²)`. -/
def frameNorm (M : (StableRigidity.Heis n)) : ℝ := Real.sqrt (‖M.1‖ ^ 2 + M.2 ^ 2)

/-- The unit normal (frame coordinates) of a defining function. -/
def unitN (ρ : (StableRigidity.Heis n) → ℝ) (x : (StableRigidity.Heis n)) : (StableRigidity.Heis n) := (frameNorm (rawN ρ x))⁻¹ • rawN ρ x

lemma rip_gradZ (ρ : (StableRigidity.Heis n) → ℝ) (x : (StableRigidity.Heis n)) (w : (EuclideanSpace ℂ (Fin n))) :
    rip (gradZ ρ x) w = fderiv ℝ ρ x (w, 0) := by
  have hw : w = ∑ k, rip (eV k) w • (eV k : (EuclideanSpace ℂ (Fin n))) := eV_expand w
  have hw0 : ((w, (0 : ℝ)) : (StableRigidity.Heis n)) = ∑ k, rip (eV k) w • ((eV k : (EuclideanSpace ℂ (Fin n))), (0 : ℝ)) := by
    conv_lhs => rw [hw]
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [hw0, map_sum]
  simp only [gradZ, rip_sum_left, rip_rsmul_left, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `g₁(rawN, v) = dρ(v)`. -/
lemma g1pair_rawN (ρ : (StableRigidity.Heis n) → ℝ) (x v : (StableRigidity.Heis n)) :
    g1pair (Heis.ofProd x) (rawN ρ x) v = fderiv ℝ ρ x v := by
  rw [g1pair_eq]
  simp only [rawN, Θc, rip_sub_left, rip_rsmul_left, rip_gradZ]
  have hv : v = (v.1, 0) + ((0 : (EuclideanSpace ℂ (Fin n))), v.2) := by ext <;> simp
  conv_rhs => rw [hv, map_add]
  have h2 : fderiv ℝ ρ x ((0 : (EuclideanSpace ℂ (Fin n))), v.2) = v.2 * fderiv ℝ ρ x ((0 : (EuclideanSpace ℂ (Fin n))), 1) := by
    rw [← smul_eq_mul, ← map_smul]; congr 1; ext <;> simp
  rw [h2]; ring

lemma rawN_ne_zero {ρ : (StableRigidity.Heis n) → ℝ} {x : (StableRigidity.Heis n)} (h : fderiv ℝ ρ x ≠ 0) : rawN ρ x ≠ 0 := by
  intro h0
  apply h
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← g1pair_rawN, h0]
  simp [g1pair]

lemma frameNorm_pos {M : (StableRigidity.Heis n)} (hM : M ≠ 0) : 0 < frameNorm M := by
  unfold frameNorm
  apply Real.sqrt_pos.mpr
  by_contra hle
  push Not at hle
  have h1 : ‖M.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖M.1‖, sq_nonneg M.2]
  have h2 : M.2 ^ 2 = 0 := by nlinarith [sq_nonneg ‖M.1‖, sq_nonneg M.2]
  apply hM
  refine Prod.ext ?_ ?_
  · simpa using h1
  · simpa using h2

lemma unitN_unit {ρ : (StableRigidity.Heis n) → ℝ} {x : (StableRigidity.Heis n)} (h : fderiv ℝ ρ x ≠ 0) :
    ‖(unitN ρ x).1‖ ^ 2 + (unitN ρ x).2 ^ 2 = 1 := by
  have hpos := frameNorm_pos (rawN_ne_zero h)
  have hsq : frameNorm (rawN ρ x) ^ 2 = ‖(rawN ρ x).1‖ ^ 2 + (rawN ρ x).2 ^ 2 := by
    unfold frameNorm; rw [Real.sq_sqrt (by positivity)]
  simp only [unitN, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hpos]
  field_simp
  linarith [hsq]

/-- `g₁(N, v) = |rawN|⁻¹ dρ(v)`. -/
lemma g1pair_unitN (ρ : (StableRigidity.Heis n) → ℝ) (x v : (StableRigidity.Heis n)) :
    g1pair (Heis.ofProd x) (unitN ρ x) v = (frameNorm (rawN ρ x))⁻¹ * fderiv ℝ ρ x v := by
  rw [← g1pair_rawN]
  simp only [g1pair, unitN, Prod.smul_fst, Prod.smul_snd, rip_rsmul_left, smul_eq_mul]
  ring

lemma contDiff_gradZ {ρ : (StableRigidity.Heis n) → ℝ} (hρ : ContDiff ℝ 2 ρ) : ContDiff ℝ 1 (gradZ ρ) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  unfold gradZ
  refine ContDiff.sum fun k _ => ?_
  exact (hd.clm_apply contDiff_const).smul contDiff_const

lemma contDiff_rawN {ρ : (StableRigidity.Heis n) → ℝ} (hρ : ContDiff ℝ 2 ρ) : ContDiff ℝ 1 (rawN ρ) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  have ht : ContDiff ℝ 1 fun x => fderiv ℝ ρ x ((0 : (EuclideanSpace ℂ (Fin n))), (1 : ℝ)) := hd.clm_apply contDiff_const
  unfold rawN
  refine ContDiff.prodMk ((contDiff_gradZ hρ).sub (ht.smul ?_)) ht
  exact (contDiff_const (c := (I : ℂ))).smul contDiff_fst

lemma contDiffAt_unitN {ρ : (StableRigidity.Heis n) → ℝ} (hρ : ContDiff ℝ 2 ρ) {x : (StableRigidity.Heis n)} (h : fderiv ℝ ρ x ≠ 0) :
    ContDiffAt ℝ 1 (unitN ρ) x := by
  have hr := contDiff_rawN hρ
  have hpos := frameNorm_pos (rawN_ne_zero h)
  have hq : ContDiff ℝ 1 fun y => ‖(rawN ρ y).1‖ ^ 2 + (rawN ρ y).2 ^ 2 := by
    have h1 : ContDiff ℝ 1 fun y => ‖(rawN ρ y).1‖ ^ 2 := by
      exact ContDiff.norm_sq ℂ hr.fst
    exact h1.add (hr.snd.pow 2)
  have hq0 : ‖(rawN ρ x).1‖ ^ 2 + (rawN ρ x).2 ^ 2 ≠ 0 := by
    have : 0 < Real.sqrt (‖(rawN ρ x).1‖ ^ 2 + (rawN ρ x).2 ^ 2) := hpos
    exact (Real.sqrt_pos.mp this).ne'
  have hs : ContDiffAt ℝ 1 (fun y => frameNorm (rawN ρ y)) x :=
    (hq.contDiffAt).sqrt hq0
  exact (hs.inv hpos.ne').smul hr.contDiffAt

end Normal

end PansuC2
