/-
**Separation by the Pansu sphere.** A bounded nonempty open set `Ω ⊆ ℍⁿ` with `∂Ω = a · δ_r(𝒮)` is
`a · δ_r(𝔅)`. Combined with `stable_rigidity_surface` and `MB.pansu_stable_hyps`, this turns CKL-RIG
Theorem 1.1, (i) ⇔ (ii), into an equivalence for bounded nonempty open sets with `C²` boundary.

Proof (unit case): `𝔅` and its closure are star-shaped with respect to `0` for the linear scaling
`p ↦ s • p` (`h_P` is decreasing on `[0, 1]`). A point `q ∈ Ω` outside `cl 𝔅` would give a ray
`{s • q : s ≥ 1}` outside `cl 𝔅 ⊇ ∂Ω`, starting in `Ω`, hence contained in `Ω`: impossible since
`Ω` is bounded. So `Ω ⊆ cl 𝔅 \ ∂𝔅 = 𝔅`, and `𝔅 ⊆ Ω` because `𝔅` is connected, meets `Ω` and
misses `∂Ω`.
-/
module

public import PansuC2.T2.Invariance
public import PansuC2.T2.PansuStable
public import PansuC2.T1.Main

@[expose] public section

open Set Filter Topology

noncomputable section

namespace PansuC2

namespace Sep

open StableRigidity

variable {n : ℕ}

lemma closure_pansuBall :
    closure (pansuBall n) = {p : StableRigidity.Heis n | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ pansuProfile ‖p.1‖} :=
  closure_bubbleP

/-- Scaling by `s ∈ (0, 1]` keeps `{‖z‖ ≤ 1, |t| ≤ h_P(‖z‖)}` (resp. the strict version). -/
lemma smul_mem_aux {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {p : StableRigidity.Heis n} (h1 : ‖p.1‖ ≤ 1) :
    ‖(s • p).1‖ = s * ‖p.1‖ ∧ s * ‖p.1‖ ≤ ‖p.1‖ ∧ |(s • p).2| ≤ |p.2| ∧
      pansuProfile ‖p.1‖ ≤ pansuProfile ‖(s • p).1‖ := by
  have hn : ‖(s • p).1‖ = s * ‖p.1‖ := by
    rw [Prod.smul_fst, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
  have hle : s * ‖p.1‖ ≤ ‖p.1‖ := by nlinarith [norm_nonneg p.1]
  refine ⟨hn, hle, ?_, ?_⟩
  · rw [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hs0]
    nlinarith [abs_nonneg p.2]
  · rw [hn]
    exact gprof_antitoneOn ⟨by positivity, hle.trans h1⟩ ⟨norm_nonneg _, h1⟩ hle

lemma starConvex_pansuBall : StarConvex ℝ 0 (pansuBall n) := by
  rw [starConvex_zero_iff]
  intro p hp s hs0 hs1
  rcases hs0.lt_or_eq with hs0 | rfl
  · obtain ⟨hn, hle, ht, hh⟩ := smul_mem_aux hs0 hs1 hp.1.le
    exact ⟨by rw [hn]; exact hle.trans_lt hp.1, ht.trans_lt (hp.2.trans_le hh)⟩
  · rw [zero_smul]; exact Inv.zero_mem_pansuBall

lemma starConvex_closure_pansuBall : StarConvex ℝ 0 (closure (pansuBall n)) := by
  rw [starConvex_zero_iff, closure_pansuBall]
  intro p hp s hs0 hs1
  rcases hs0.lt_or_eq with hs0 | rfl
  · obtain ⟨hn, hle, ht, hh⟩ := smul_mem_aux hs0 hs1 hp.1
    exact ⟨by rw [hn]; exact hle.trans hp.1, ht.trans (hp.2.trans hh)⟩
  · rw [zero_smul, ← closure_pansuBall]; exact subset_closure Inv.zero_mem_pansuBall

/-- **Unit case.** A bounded nonempty open `Ω` with `∂Ω = 𝒮` is the unit Pansu ball. -/
theorem eq_pansuBall_of_frontier {Ω : Set (StableRigidity.Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hfr : frontier Ω = pansuSphere n) :
    Ω = pansuBall n := by
  have hB : IsOpen (pansuBall n) := Inv.isOpen_pansuBall
  -- `Ω ⊆ cl 𝔅`: the ray argument.
  have hsub : Ω ⊆ closure (pansuBall n) := by
    intro q hq
    by_contra hqc
    have hq0 : q ≠ 0 := fun h => hqc (h ▸ subset_closure Inv.zero_mem_pansuBall)
    -- the ray `{s • q : s ≥ 1}` avoids `cl 𝔅`
    have hray : ∀ s : ℝ, 1 ≤ s → s • q ∉ closure (pansuBall n) := by
      intro s hs hmem
      have hs0 : 0 < s := one_pos.trans_le hs
      have := starConvex_zero_iff.1 starConvex_closure_pansuBall hmem (inv_nonneg.2 hs0.le)
        (inv_le_one_of_one_le₀ hs)
      rw [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul] at this
      exact hqc this
    have hR : IsPreconnected ((fun s : ℝ => s • q) '' Ici 1) :=
      isPreconnected_Ici.image _ (by fun_prop : Continuous fun s : ℝ => s • q).continuousOn
    have hRΩ : (fun s : ℝ => s • q) '' Ici 1 ⊆ Ω := by
      refine hR.subset_of_closure_inter_subset hΩ ⟨q, ⟨1, le_rfl, one_smul _ _⟩, hq⟩ ?_
      rintro x ⟨hxc, s, hs, rfl⟩
      by_contra hx
      have : s • q ∈ frontier Ω := ⟨hxc, by rwa [hΩ.interior_eq]⟩
      rw [hfr, pansuSphere, hB.frontier_eq] at this
      exact hray s hs this.1
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
    have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
    set s := max 1 ((C + 1) / ‖q‖)
    have h1 := hC _ (hRΩ ⟨s, le_max_left _ _, rfl⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_pos.trans_le (le_max_left _ _))] at h1
    have h2 : (C + 1) / ‖q‖ * ‖q‖ ≤ s * ‖q‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hqn.le
    rw [div_mul_cancel₀ _ hqn.ne'] at h2
    linarith
  -- `Ω ⊆ 𝔅`: `Ω` misses its frontier `∂𝔅 = cl 𝔅 \ 𝔅`.
  have hΩB : Ω ⊆ pansuBall n := by
    intro q hq
    by_contra hqB
    have : q ∈ frontier Ω := by rw [hfr, pansuSphere, hB.frontier_eq]; exact ⟨hsub hq, hqB⟩
    exact (hΩ.inter_frontier_eq.subset ⟨hq, this⟩ : q ∈ (∅ : Set (StableRigidity.Heis n)))
  -- `𝔅 ⊆ Ω`: `𝔅` is connected, meets `Ω` and misses `∂Ω = ∂𝔅`.
  refine le_antisymm hΩB ?_
  have hBc : IsPreconnected (pansuBall n) :=
    (starConvex_pansuBall.isPathConnected Inv.zero_mem_pansuBall).isConnected.isPreconnected
  obtain ⟨q, hq⟩ := hne
  refine hBc.subset_of_closure_inter_subset hΩ ⟨q, hΩB hq, hq⟩ ?_
  rintro x ⟨hxc, hxB⟩
  by_contra hx
  have : x ∈ frontier Ω := ⟨hxc, by rwa [hΩ.interior_eq]⟩
  rw [hfr, pansuSphere] at this
  exact (hB.inter_frontier_eq.subset ⟨hxB, this⟩ : x ∈ (∅ : Set (StableRigidity.Heis n)))

/-- `q ↦ a · δ_r q` as a homeomorphism (`r > 0`). -/
def transDilH (a : StableRigidity.Heis n) {r : ℝ} (hr : 0 < r) : StableRigidity.Heis n ≃ₜ StableRigidity.Heis n :=
  (Inv.affH (dilEquiv hr.ne') 0).trans (Inv.affH (Inv.shearEquiv a) a)

lemma transDilH_apply (a : StableRigidity.Heis n) {r : ℝ} (hr : 0 < r) (q : StableRigidity.Heis n) :
    transDilH a hr q = heisMul a (heisDil r q) := by
  rw [Inv.heisMul_eq_affH, Inv.heisDil_eq_affH hr.ne']; rfl

/-- **Separation.** A bounded nonempty open `Ω ⊆ ℍⁿ` with `∂Ω = a · δ_r(𝒮)` (`r > 0`) is
`a · δ_r(𝔅)`. -/
theorem eq_transDil_pansuBall_of_frontier {Ω : Set (StableRigidity.Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (a : StableRigidity.Heis n) {r : ℝ} (hr : 0 < r)
    (hfr : frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n) :
    Ω = (fun q => heisMul a (heisDil r q)) '' pansuBall n := by
  set T := transDilH a hr
  have hT : (fun q => heisMul a (heisDil r q)) = T := funext fun q => (transDilH_apply a hr q).symm
  rw [hT] at hfr ⊢
  have h1 : T.symm '' Ω = pansuBall n := by
    refine eq_pansuBall_of_frontier (T.symm.isOpenMap _ hΩ) ?_ (hne.image _) ?_
    · exact (hb.isCompact_closure.image T.symm.continuous).isBounded.subset
        (image_mono subset_closure)
    · rw [← T.symm.image_frontier, hfr, image_image]; simp
  rw [← h1, image_image]; simp

/-- **CKL-RIG Theorem 1.1, (i) ⇔ (ii)**, for bounded nonempty open sets with `C²` boundary, `n ≥ 2`:
`Ω` is volume-preserving stable iff `∂Ω = a · δ_r(𝒮)` for some `a`, `r > 0`. -/
theorem stable_iff_pansu {n : ℕ} (hn : 2 ≤ n) {Ω : Set (StableRigidity.Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω) :
    IsVolumePreservingStable Ω ↔ ∃ a : StableRigidity.Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n := by
  refine ⟨stable_rigidity_surface hn hΩ hb hne hC2, ?_⟩
  rintro ⟨a, r, hr, hfr⟩
  rw [eq_transDil_pansuBall_of_frontier hΩ hb hne a hr hfr]
  exact (MB.pansu_stable_hyps hn a hr).2.2.2.2

end Sep

end PansuC2
