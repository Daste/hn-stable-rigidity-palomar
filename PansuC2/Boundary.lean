/-
`𝒮 = ∂ℬ` (the unit Pansu ball): the explicit set `surf` is the topological boundary of the
bubble. `Heis V` carries no topology here, so the statement is made in the coordinates `V × ℝ`.
-/
module

public import PansuC2.Critical

@[expose] public section

open Complex Filter Topology

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma continuous_gprof : Continuous gprof := by
  unfold gprof
  fun_prop

/-- `g` is decreasing on `[0,1]` (`g' = −r²/√(1−r²) ≤ 0`, the perimeter and volume of the Pansu ball). -/
lemma gprof_antitoneOn : AntitoneOn gprof (Set.Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) continuous_gprof.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_gprof (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_gprof (by linarith [hx.1]) hx.2).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (Real.sqrt_nonneg _)

/-- The bubble in coordinates. -/
def bubbleP : Set (V × ℝ) := {q | ‖q.1‖ < 1 ∧ |q.2| < gprof ‖q.1‖}
/-- The surface in coordinates. -/
def surfP : Set (V × ℝ) := {q | ‖q.1‖ ≤ 1 ∧ |q.2| = gprof ‖q.1‖}

lemma bubble_eq : (bubble : Set (Heis V)) = toProd ⁻¹' bubbleP := rfl
lemma surf_eq : (surf : Set (Heis V)) = toProd ⁻¹' surfP := rfl

lemma isOpen_bubbleP : IsOpen (bubbleP : Set (V × ℝ)) := by
  apply IsOpen.inter
  · exact isOpen_lt (f := fun q : V × ℝ => ‖q.1‖) (g := fun _ => (1 : ℝ)) (by fun_prop)
      continuous_const
  · exact isOpen_lt (f := fun q : V × ℝ => |q.2|) (g := fun q => gprof ‖q.1‖) (by fun_prop)
      (continuous_gprof.comp (by fun_prop))

lemma closure_bubbleP :
    closure (bubbleP : Set (V × ℝ)) = {q | ‖q.1‖ ≤ 1 ∧ |q.2| ≤ gprof ‖q.1‖} := by
  apply Set.Subset.antisymm
  · apply closure_minimal
    · intro q hq; exact ⟨hq.1.le, hq.2.le⟩
    · apply IsClosed.inter
      · exact isClosed_le (f := fun q : V × ℝ => ‖q.1‖) (g := fun _ => (1 : ℝ)) (by fun_prop)
          continuous_const
      · exact isClosed_le (f := fun q : V × ℝ => |q.2|) (g := fun q => gprof ‖q.1‖) (by fun_prop)
          (continuous_gprof.comp (by fun_prop))
  · rintro ⟨z, t⟩ ⟨h1, h2⟩
    simp only at h1 h2
    have hT : Tendsto (fun l : ℝ => ((l : ℂ) • z, l * t)) (𝓝[<] 1) (𝓝 (z, t)) := by
      have : Continuous (fun l : ℝ => ((l : ℂ) • z, l * t)) := by fun_prop
      have h := this.tendsto 1
      simp only [Complex.ofReal_one, one_smul, one_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hT
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with l hl
    have hn : ‖(l : ℂ) • z‖ = l * ‖z‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl.1]
    have hlz : l * ‖z‖ < 1 := by nlinarith [norm_nonneg z, hl.1, hl.2]
    refine ⟨by rw [hn]; exact hlz, ?_⟩
    simp only
    rw [hn]
    have hg : gprof ‖z‖ ≤ gprof (l * ‖z‖) :=
      gprof_antitoneOn ⟨mul_nonneg hl.1.le (norm_nonneg z), hlz.le⟩ ⟨norm_nonneg z, h1⟩
        (by nlinarith [norm_nonneg z, hl.2])
    rw [abs_mul, abs_of_pos hl.1]
    rcases (abs_nonneg t).lt_or_eq with ht | ht
    · have : l * |t| < |t| := by nlinarith [hl.2]
      linarith
    · rw [← ht, mul_zero]
      exact gprof_pos (mul_nonneg hl.1.le (norm_nonneg z)) hlz

/-- `𝒮 = ∂ℬ`. -/
theorem frontier_bubbleP : frontier (bubbleP : Set (V × ℝ)) = surfP := by
  rw [frontier, closure_bubbleP, isOpen_bubbleP.interior_eq]
  ext ⟨z, t⟩
  simp only [bubbleP, surfP, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    rcases h1.lt_or_eq with h | h
    · exact le_antisymm h2 (h3 h)
    · rw [h, gprof_one] at h2 ⊢; exact le_antisymm h2 (abs_nonneg t)
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2.le⟩, fun _ => h2.ge⟩

lemma rip_ιz_NmH (u : ℝ) {ζ : V} (hζ : ‖ζ‖ = 1) :
    rip (ι u ζ).z (Nm u ζ).1 = Real.cos u ^ 3 ∧
    rip (I • (ι u ζ).z) (Nm u ζ).1 = -(Real.cos u ^ 2 * Real.sin u) := by
  simp only [ι, Nm, nuH, smul_smul]
  constructor
  · rw [rip_smul_smul_unit hζ]; trig_simp; trig_close
  · rw [rip_smul_smul_unit hζ]; trig_simp; trig_close

lemma hasDerivAt_norm_line (z N : V) (hz : z ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖z + s • N‖) (rip z N / ‖z‖) 0 := by
  have e : (fun s : ℝ => ‖z + s • N‖) =
      fun s => Real.sqrt (‖z‖ ^ 2 + 2 * s * rip z N + s ^ 2 * ‖N‖ ^ 2) := by
    funext s
    rw [← Real.sqrt_sq (norm_nonneg (z + s • N)), norm_sq_add, rip_rsmul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring_nf
  rw [e]
  have hf : HasDerivAt (fun s : ℝ => ‖z‖ ^ 2 + 2 * s * rip z N + s ^ 2 * ‖N‖ ^ 2) (2 * rip z N) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * rip z N)).const_add (‖z‖ ^ 2)
    have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖N‖ ^ 2)
    refine HasDerivAt.congr_deriv (h1.add h2) ?_ |>.congr_of_eventuallyEq ?_
    · simp
    · exact Filter.Eventually.of_forall fun s => by simp; ring
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h0 : ‖z‖ ^ 2 + 2 * 0 * rip z N + 0 ^ 2 * ‖N‖ ^ 2 ≠ 0 := by simp; exact hz
  refine HasDerivAt.congr_deriv (hf.sqrt h0) ?_
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Real.sqrt_sq hpos.le]
  field_simp

/-- CKL-RIG Proposition 2.1, outwardness for every `u` (the usual argument is by continuity from `u = 0`):
with the defining function `ρ = ±t − g(|z|)` of `𝒮` near the cap `±t > 0` (`ρ = 0` on `𝒮`, `ρ < 0`
in `ℬ`), the derivative of `ρ` along the coordinate vector of `N` at `ι(u,ζ)` is `1/|sin u| > 0`. -/
theorem Nm_outward {u : ℝ} (hu : |u| < Real.pi / 2) (hu0 : u ≠ 0) {ζ : V} (hζ : ‖ζ‖ = 1) :
    let p := ι u ζ
    let Nc := ofFrame p (Nm u ζ)
    HasDerivAt (fun s : ℝ => SignType.sign u * (p.t + s * Nc.2) - gprof ‖p.z + s • Nc.1‖)
      (1 / |Real.sin u|) 0 := by
  intro p Nc
  have hc := cos_pos_of_abs_lt hu
  have hu' := abs_lt.mp hu
  have hs : Real.sin u ≠ 0 := by
    intro h; rcases Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith) |>.mp h with h' <;>
      exact hu0 h'
  have hcos1 : Real.cos u < 1 := by
    have : Real.cos u ^ 2 < 1 := by
      have := Real.sin_sq_add_cos_sq u
      have : 0 < Real.sin u ^ 2 := by positivity
      linarith
    nlinarith
  have hz : p.z ≠ 0 := by
    intro h; have := norm_ι_z hu.le hζ; simp only [p] at h; rw [h, norm_zero] at this; linarith
  have hzn : ‖p.z‖ = Real.cos u := norm_ι_z hu.le hζ
  obtain ⟨h1, h2⟩ := rip_ιz_NmH u hζ
  have hNc1 : Nc.1 = (Nm u ζ).1 := rfl
  have hNc2 : Nc.2 = Real.sin u - rip (I • p.z) (Nm u ζ).1 := rfl
  have hn := hasDerivAt_norm_line p.z Nc.1 hz
  have hg := hasDerivAt_gprof (r := ‖p.z + (0 : ℝ) • Nc.1‖) (by simp [hzn]; linarith)
    (by simp [hzn]; exact hcos1)
  have hgn := hg.comp (0 : ℝ) hn
  have hl : HasDerivAt (fun s : ℝ => SignType.sign u * (p.t + s * Nc.2)) (SignType.sign u * Nc.2) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const Nc.2).const_add p.t).const_mul ((SignType.sign u : ℝ))
    refine HasDerivAt.congr_deriv this ?_; simp
  refine HasDerivAt.congr_deriv (hl.sub hgn) ?_
  simp only [zero_smul, add_zero, hzn, hNc1, hNc2, h1, h2, p]
  have hsq : Real.sqrt (1 - Real.cos u ^ 2) = |Real.sin u| := by
    rw [← Real.sin_sq, Real.sqrt_sq_eq_abs]
  rw [hsq]
  have habs : 0 < |Real.sin u| := abs_pos.mpr hs
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · have hsn : Real.sin u < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith)
    rw [sign_neg hneg, abs_of_neg hsn]
    field_simp
    simp only [SignType.coe_neg, SignType.coe_one]
    nlinarith [Real.sin_sq_add_cos_sq u]
  · have hsp : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)
    rw [sign_pos hpos, abs_of_pos hsp]
    field_simp
    simp only [SignType.coe_one]
    nlinarith [Real.sin_sq_add_cos_sq u]

end PansuC2

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- CKL-RIG Proposition 2.1: `ι` is an immersion: the chart differential `(a,w) ↦ a∂_uι + dι(w)` is injective
(on `ℝ × V`, in particular on `ℝ × T_ζ𝕊^{2n−1}`). Instead of a smooth left inverse, here
injectivity of the differential is checked directly. -/
theorem Xc_injective {u : ℝ} (hu : |u| < Real.pi / 2) (ζ : V) {a : ℝ} {w : V}
    (h : Xc u a ζ w = 0) : a = 0 ∧ w = 0 := by
  have hc := (cos_pos_of_abs_lt hu)
  have ht := congrArg Prod.snd h
  simp only [Xc, dιu, dιw, Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_zero, Prod.snd_zero] at ht
  have ha : a = 0 := by
    rcases mul_eq_zero.mp ht with h' | h'
    · exact h'
    · exfalso; exact (pow_pos hc 2).ne' h'
  subst ha
  refine ⟨rfl, ?_⟩
  have hz := congrArg Prod.fst h
  simp only [Xc, dιu, dιw, zero_smul, zero_add, Prod.fst_zero] at hz
  have hne : (Real.cos u : ℂ) * eJ (-u) ≠ 0 := by
    intro h0; have := congrArg norm h0
    rw [norm_chart_coeff, norm_zero, abs_eq_zero] at this; exact hc.ne' this
  exact (smul_eq_zero.mp hz).resolve_left hne

end PansuC2
