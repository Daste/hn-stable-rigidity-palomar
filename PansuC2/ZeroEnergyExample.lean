/-
Non-vacuity of the hypotheses of `zero_energy` (CKL-RIG Proposition 2.2): the Euclidean unit sphere
`{|z|² + t² = 1} ⊆ V × ℝ` is a compact connected hypersurface with a `C²` atlas (modelled on `E = V`)
and a `C¹` unit normal in the sense of `IsUnitNormal`.
-/
module

public import PansuC2.ZeroEnergy

@[expose] public section

open Complex Filter Topology Set

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-! ### Charts from left inverses -/

/-- A map with a differentiable left inverse near `y` has injective derivative at `y`. -/
lemma injective_fderiv_of_leftInverse {φ : E → X} {ψ : X → E} {y : E}
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ (φ y))
    (h : ∀ᶠ y' in 𝓝 y, ψ (φ y') = y') : Function.Injective (fderiv ℝ φ y) := by
  have h1 : HasFDerivAt (ψ ∘ φ) ((fderiv ℝ ψ (φ y)).comp (fderiv ℝ φ y)) y :=
    hψ.hasFDerivAt.comp y hφ.hasFDerivAt
  have h2 : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).congr_of_eventuallyEq (by filter_upwards [h] with y' hy' using hy')
  have he := h1.unique h2
  intro a b hab
  have := congrArg (fderiv ℝ ψ (φ y)) hab
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, he] at this
  simpa using this

omit [NormedSpace ℝ E] [NormedSpace ℝ X] in
/-- A map `φ : U → S` with a continuous left inverse `ψ` which is also a right inverse on `S ∩ O`
(`O` open, `φ(U) ⊆ O`) maps neighbourhoods to neighbourhoods within `S`. -/
lemma nhds_image_of_leftInverse {S : Set X} {U : Set E} {φ : E → X} {ψ : X → E}
    (hψc : Continuous ψ) (hU : IsOpen U) (hleft : ∀ y ∈ U, ψ (φ y) = y) {O : Set X} (hO : IsOpen O)
    (hφO : ∀ y ∈ U, φ y ∈ O) (hright : ∀ q ∈ S, q ∈ O → φ (ψ q) = q) :
    ∀ y ∈ U, ∀ W ∈ 𝓝 y, φ '' W ∈ 𝓝[S] (φ y) := by
  intro y hy W hW
  rw [mem_nhdsWithin]
  refine ⟨ψ ⁻¹' interior (W ∩ U) ∩ O, (isOpen_interior.preimage hψc).inter hO, ⟨?_, hφO y hy⟩, ?_⟩
  · show ψ (φ y) ∈ interior (W ∩ U)
    rw [hleft y hy, interior_inter, hU.interior_eq]
    exact ⟨mem_interior_iff_mem_nhds.mpr hW, hy⟩
  · rintro q ⟨⟨hq1, hqO⟩, hqS⟩
    exact ⟨ψ q, (interior_subset hq1).1, hright q hqS hqO⟩

/-! ### The Euclidean unit sphere in `V × ℝ` -/

/-- The Euclidean unit sphere `{|z|² + t² = 1}`. -/
def esph : Set (V × ℝ) := {q | rip q.1 q.1 + q.2 ^ 2 = 1}

lemma contDiff_rip_self : ContDiff ℝ ⊤ (fun v : V => rip v v) :=
  Complex.reCLM.contDiff.comp (contDiff_id.inner ℂ contDiff_id)

lemma contDiff_rip_left (e : V) : ContDiff ℝ ⊤ (fun v : V => rip e v) :=
  Complex.reCLM.contDiff.comp (contDiff_const.inner ℂ contDiff_id)

lemma rip_self_nonneg (v : V) : 0 ≤ rip v v := by rw [rip_self]; positivity

lemma contDiffOn_sqrt_ball :
    ContDiffOn ℝ 2 (fun v : V => Real.sqrt (1 - rip v v)) (Metric.ball 0 1) := by
  intro v hv
  rw [mem_ball_zero_iff] at hv
  have hpos : 0 < 1 - rip v v := by
    rw [rip_self]; nlinarith [norm_nonneg v]
  exact (((contDiff_const.sub contDiff_rip_self).contDiffAt.of_le le_top).sqrt
    hpos.ne').contDiffWithinAt

lemma sqrt_pos_ball {v : V} (hv : v ∈ Metric.ball (0 : V) 1) : 0 < Real.sqrt (1 - rip v v) := by
  rw [mem_ball_zero_iff] at hv
  apply Real.sqrt_pos.mpr
  rw [rip_self]; nlinarith [norm_nonneg v]

/-- Cap charts `z ↦ (z, σ√(1 − |z|²))`, `σ = ±1`. -/
def capChart (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : C2Chart V (esph (V := V)) where
  U := Metric.ball 0 1
  φ := fun v => (v, σ * Real.sqrt (1 - rip v v))
  isOpen := Metric.isOpen_ball
  contDiff := contDiffOn_id.prodMk (contDiffOn_sqrt_ball.const_smul σ)
  immersion y hy := by
    apply injective_fderiv_of_leftInverse (ψ := Prod.fst)
    · exact ((contDiffOn_id.prodMk (contDiffOn_sqrt_ball.const_smul σ)).contDiffAt
        (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
    · exact differentiableAt_fst
    · exact Eventually.of_forall fun _ => rfl
  mapsTo y hy := by
    show rip y y + (σ * Real.sqrt (1 - rip y y)) ^ 2 = 1
    have h0 := (sqrt_pos_ball hy).le
    rw [mul_pow, Real.sq_sqrt (by have := sqrt_pos_ball hy; rw [Real.sqrt_pos] at this; linarith)]
    rcases hσ with rfl | rfl <;> ring
  nhds_image := by
    refine nhds_image_of_leftInverse (ψ := Prod.fst) (O := {q | 0 < σ * q.2}) continuous_fst
      Metric.isOpen_ball (fun y _ => rfl) (isOpen_lt continuous_const (by fun_prop)) ?_ ?_
    · intro y hy
      show 0 < σ * (σ * Real.sqrt (1 - rip y y))
      rw [← mul_assoc]
      have : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [this, one_mul]; exact sqrt_pos_ball hy
    · intro q hq hqO
      have hq' : rip q.1 q.1 + q.2 ^ 2 = 1 := hq
      have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have : Real.sqrt (1 - rip q.1 q.1) = σ * q.2 := by
        rw [show 1 - rip q.1 q.1 = (σ * q.2) ^ 2 by rw [mul_pow, ← hq', sq σ, hσσ]; ring]
        exact Real.sqrt_sq (le_of_lt hqO)
      show (q.1, σ * Real.sqrt (1 - rip q.1 q.1)) = q
      rw [this, ← mul_assoc, hσσ, one_mul]

/-- Side charts `v ↦ (v + (√(1 − |v|²) − ⟨e,v⟩) e, ⟨e,v⟩)` for a unit `e ∈ V`: `v = w + t e` with
`w ⊥ e` is sent to `(w + √(1 − |w|² − t²) e, t)`. -/
def sideChart (e : V) (he : ‖e‖ = 1) : C2Chart V (esph (V := V)) where
  U := Metric.ball 0 1
  φ := fun v => (v + (Real.sqrt (1 - rip v v) - rip e v) • e, rip e v)
  isOpen := Metric.isOpen_ball
  contDiff := by
    refine (contDiffOn_id.add ((contDiffOn_sqrt_ball.sub
      ((contDiff_rip_left e).of_le le_top).contDiffOn).smul contDiffOn_const)).prodMk
      ((contDiff_rip_left e).of_le le_top).contDiffOn
  immersion y hy := by
    apply injective_fderiv_of_leftInverse
      (ψ := fun q : V × ℝ => q.1 - rip e q.1 • e + q.2 • e)
    · exact ((contDiffOn_id.add ((contDiffOn_sqrt_ball.sub
        ((contDiff_rip_left e).of_le le_top).contDiffOn).smul contDiffOn_const)).prodMk
        ((contDiff_rip_left e).of_le le_top).contDiffOn |>.contDiffAt
        (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
    · have : ContDiff ℝ 1 (fun q : V × ℝ => q.1 - rip e q.1 • e + q.2 • e) :=
        (contDiff_fst.sub ((((contDiff_rip_left e).of_le le_top).comp contDiff_fst).smul
          contDiff_const)).add (contDiff_snd.smul contDiff_const)
      exact (this.differentiable (by norm_num)) _
    · exact Eventually.of_forall fun v => by
        have hee : rip e e = 1 := by rw [rip_self, he]; norm_num
        simp only [rip_add_right, rip_rsmul_right, hee]
        module
  mapsTo y hy := by
    show rip (y + (Real.sqrt (1 - rip y y) - rip e y) • e) (y + (Real.sqrt (1 - rip y y) - rip e y) • e)
      + (rip e y) ^ 2 = 1
    have hee : rip e e = 1 := by rw [rip_self, he]; norm_num
    have hs := Real.sq_sqrt (by have := sqrt_pos_ball hy; rw [Real.sqrt_pos] at this; linarith :
      0 ≤ 1 - rip y y)
    simp only [rip_add_left, rip_add_right, rip_rsmul_left, rip_rsmul_right, hee, rip_comm y e]
    nlinarith [hs]
  nhds_image := by
    have hee : rip e e = 1 := by rw [rip_self, he]; norm_num
    refine nhds_image_of_leftInverse (ψ := fun q : V × ℝ => q.1 - rip e q.1 • e + q.2 • e)
      (O := {q | 0 < rip e q.1}) ?_ Metric.isOpen_ball ?_ ?_ ?_ ?_
    · exact ((contDiff_fst.sub ((((contDiff_rip_left e).of_le le_top).comp contDiff_fst).smul
          contDiff_const)).add (contDiff_snd.smul contDiff_const) : ContDiff ℝ 1 _).continuous
    · intro v _
      simp only [rip_add_right, rip_rsmul_right, hee]
      module
    · exact isOpen_lt continuous_const
        (((contDiff_rip_left e).continuous).comp continuous_fst)
    · intro y hy
      show 0 < rip e (y + (Real.sqrt (1 - rip y y) - rip e y) • e)
      rw [rip_add_right, rip_rsmul_right, hee]
      linarith [sqrt_pos_ball hy]
    · intro q hq hqO
      have hq' : rip q.1 q.1 + q.2 ^ 2 = 1 := hq
      have hqO' : 0 < rip e q.1 := hqO
      set x := rip e q.1
      set v := q.1 - x • e + q.2 • e
      have hev : rip e v = q.2 := by
        simp only [v, rip_add_right, rip_sub_right, rip_rsmul_right, hee]; ring
      have hvv : rip v v = rip q.1 q.1 - x ^ 2 + q.2 ^ 2 := by
        simp only [v, rip_add_left, rip_add_right, rip_sub_left, rip_sub_right, rip_rsmul_left,
          rip_rsmul_right, hee, rip_comm q.1 e]
        ring
      have hsq : Real.sqrt (1 - rip v v) = x := by
        rw [hvv, show 1 - (rip q.1 q.1 - x ^ 2 + q.2 ^ 2) = x ^ 2 by linarith]
        exact Real.sqrt_sq hqO'.le
      show (v + (Real.sqrt (1 - rip v v) - rip e v) • e, rip e v) = q
      rw [hsq, hev]
      ext
      · simp only [v]; module
      · rfl

lemma sideChart_right (e : V) (he : ‖e‖ = 1) {q : V × ℝ} (hq : q ∈ esph (V := V))
    (hqO : 0 < rip e q.1) :
    (sideChart e he).φ (q.1 - rip e q.1 • e + q.2 • e) = q ∧
      q.1 - rip e q.1 • e + q.2 • e ∈ (sideChart e he).U := by
  have hee : rip e e = 1 := by rw [rip_self, he]; norm_num
  have hq' : rip q.1 q.1 + q.2 ^ 2 = 1 := hq
  set x := rip e q.1
  set v := q.1 - x • e + q.2 • e
  have hev : rip e v = q.2 := by
    simp only [v, rip_add_right, rip_sub_right, rip_rsmul_right, hee]; ring
  have hvv : rip v v = rip q.1 q.1 - x ^ 2 + q.2 ^ 2 := by
    simp only [v, rip_add_left, rip_add_right, rip_sub_left, rip_sub_right, rip_rsmul_left,
      rip_rsmul_right, hee, rip_comm q.1 e]
    ring
  have hsq : Real.sqrt (1 - rip v v) = x := by
    rw [hvv, show 1 - (rip q.1 q.1 - x ^ 2 + q.2 ^ 2) = x ^ 2 by linarith]
    exact Real.sqrt_sq hqO.le
  constructor
  · show (v + (Real.sqrt (1 - rip v v) - rip e v) • e, rip e v) = q
    rw [hsq, hev]
    ext
    · simp only [v]; module
    · rfl
  · show v ∈ Metric.ball (0 : V) 1
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg v), ← rip_self, hvv]
    nlinarith

/-- The unit normal of the Euclidean sphere in frame coordinates: the Euclidean normal covector
`⟨z, ż⟩ + t ṫ` is `g₁(N, ·)` for `N = λ(z − tJz, t)`, `λ = (1 + |z|²t²)^{-1/2}`. -/
def esphNormal (q : V × ℝ) : V × ℝ :=
  ((1 / Real.sqrt (1 + rip q.1 q.1 * q.2 ^ 2)) • (q.1 - q.2 • (I • q.1)),
    1 / Real.sqrt (1 + rip q.1 q.1 * q.2 ^ 2) * q.2)

lemma contDiff_esphNormal : ContDiff ℝ 1 (esphNormal (V := V)) := by
  have hpos : ∀ q : V × ℝ, 0 < 1 + rip q.1 q.1 * q.2 ^ 2 := fun q => by
    have := rip_self_nonneg q.1; positivity
  have hl : ContDiff ℝ 1 (fun q : V × ℝ => 1 / Real.sqrt (1 + rip q.1 q.1 * q.2 ^ 2)) := by
    refine contDiff_const.div ?_ (fun q => (Real.sqrt_pos.mpr (hpos q)).ne')
    refine ContDiff.sqrt ?_ (fun q => (hpos q).ne')
    exact contDiff_const.add (((contDiff_rip_self.of_le le_top).comp contDiff_fst).mul
      (contDiff_snd.pow 2))
  unfold esphNormal
  exact (hl.smul (contDiff_fst.sub (contDiff_snd.smul (contDiff_fst.const_smul I)))).prodMk
    (hl.mul contDiff_snd)

/-- The normal `esphNormal` is a `C¹` unit normal of the Euclidean sphere, for every atlas. -/
theorem esph_isUnitNormal {ι : Type*} (c : ι → C2Chart E (esph (V := V))) :
    IsUnitNormal esph c esphNormal where
  unit p hp := by
    have hp' : rip p.1 p.1 + p.2 ^ 2 = 1 := hp
    have hpos : 0 < 1 + rip p.1 p.1 * p.2 ^ 2 := by have := rip_self_nonneg p.1; positivity
    simp only [esphNormal]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← rip_self, mul_pow]
    have h1 : rip (p.1 - p.2 • (I • p.1)) (p.1 - p.2 • (I • p.1)) =
        rip p.1 p.1 * (1 + p.2 ^ 2) := by
      simp only [rip_sub_left, rip_sub_right, rip_rsmul_left, rip_rsmul_right, rip_I_I,
        rip_comm p.1 (I • p.1), rip_I_self]
      ring
    rw [h1, div_pow, one_pow, Real.sq_sqrt hpos.le]
    field_simp
    linarith
  normal i y hy v := by
    set ch := c i
    -- `|φ|² ≡ 1` on `U`, so `⟨z, dz⟩ + t dt = 0`
    have hφd : DifferentiableAt ℝ ch.φ y :=
      (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
    have hx := hasDerivAt_line hφd v
    have h1 := hasDerivAt_rip (hasDerivAt_fst' hx) (hasDerivAt_fst' hx)
    have h2 := (hasDerivAt_snd' hx).pow 2
    have h0v : y + (0 : ℝ) • v = y := by simp
    simp only [h0v] at h1 h2
    have hsum := h1.add h2
    have hconst : (fun s : ℝ => rip (ch.φ (y + s • v)).1 (ch.φ (y + s • v)).1 +
        (ch.φ (y + s • v)).2 ^ 2) =ᶠ[𝓝 0] fun _ => 1 := by
      have hc : ContinuousAt (fun s : ℝ => y + s • v) 0 := by fun_prop
      have hU : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • v ∈ ch.U := by
        apply hc.preimage_mem_nhds; rw [h0v]; exact ch.isOpen.mem_nhds hy
      filter_upwards [hU] with s hs using ch.mapsTo hs
    have hzero := hsum.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst)
    set w := fderiv ℝ ch.φ y v
    set p := ch.φ y
    have key : rip p.1 w.1 + p.2 * w.2 = 0 := by
      rw [rip_comm w.1 p.1] at hzero; simp at hzero; linarith
    simp only [g1pair, Heis.Θ, esphNormal, Heis.ofProd_z]
    rw [rip_rsmul_left, rip_sub_left, rip_rsmul_left]
    have : (1 / Real.sqrt (1 + rip p.1 p.1 * p.2 ^ 2)) * (rip p.1 w.1 + p.2 * w.2) = 0 := by
      rw [key, mul_zero]
    linarith
  contDiff i := contDiff_esphNormal.comp_contDiffOn (((c i).contDiff).of_le (by norm_num))

/-- The atlas of the Euclidean sphere: two caps and the side charts. -/
def esphAtlas : Bool ⊕ {e : V // ‖e‖ = 1} → C2Chart V (esph (V := V))
  | Sum.inl true => capChart 1 (Or.inl rfl)
  | Sum.inl false => capChart (-1) (Or.inr rfl)
  | Sum.inr e => sideChart e.1 e.2

lemma esphAtlas_cover : ∀ p ∈ esph (V := V), ∃ i, p ∈ (esphAtlas i).φ '' (esphAtlas i).U := by
  intro q hq
  have hq' : rip q.1 q.1 + q.2 ^ 2 = 1 := hq
  rcases eq_or_ne q.1 0 with h0 | h0
  · have h2 : q.2 ^ 2 = 1 := by rw [h0] at hq'; simpa [rip] using hq'
    have h1 : (0 : V) ∈ Metric.ball (0 : V) 1 := Metric.mem_ball_self one_pos
    have h3 : (q.2 - 1) * (q.2 + 1) = 0 := by nlinarith
    have hr : rip (0 : V) (0 : V) = 0 := by simp [rip]
    rcases mul_eq_zero.mp h3 with h | h
    · refine ⟨Sum.inl true, 0, h1, ?_⟩
      show ((0 : V), 1 * Real.sqrt (1 - rip (0 : V) 0)) = q
      rw [hr]; ext
      · exact h0.symm
      · simp; linarith
    · refine ⟨Sum.inl false, 0, h1, ?_⟩
      show ((0 : V), -1 * Real.sqrt (1 - rip (0 : V) 0)) = q
      rw [hr]; ext
      · exact h0.symm
      · simp; linarith
  · have hn : 0 < ‖q.1‖ := norm_pos_iff.mpr h0
    set e : V := (‖q.1‖⁻¹ : ℝ) • q.1
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
    have hx : 0 < rip e q.1 := by
      rw [rip_rsmul_left, rip_self]; field_simp; positivity
    obtain ⟨h1, h2⟩ := sideChart_right e he hq hx
    exact ⟨Sum.inr ⟨e, he⟩, _, h2, h1⟩

lemma esph_isCompact [FiniteDimensional ℂ V] : IsCompact (esph (V := V)) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq ((contDiff_rip_self.continuous.comp continuous_fst).add
      (continuous_snd.pow 2)) continuous_const
  · refine Metric.isBounded_closedBall (x := (0 : V × ℝ)) (r := 1) |>.subset ?_
    intro q hq
    have hq' : rip q.1 q.1 + q.2 ^ 2 = 1 := hq
    rw [rip_self] at hq'
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    constructor
    · nlinarith [norm_nonneg q.1, sq_nonneg q.2]
    · rw [abs_le]; constructor <;> nlinarith [norm_nonneg q.1, sq_nonneg q.2]

lemma esph_isConnected [Nontrivial V] : IsConnected (esph (V := V)) := by
  set f : ℝ → V → V × ℝ := fun σ z => (z, σ * Real.sqrt (1 - rip z z))
  have hf : ∀ σ, Continuous (f σ) := fun σ =>
    continuous_id.prodMk (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub contDiff_rip_self.continuous)))
  have hB : IsConnected (Metric.closedBall (0 : V) 1) :=
    (convex_closedBall 0 1).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hC : ∀ σ, IsConnected (f σ '' Metric.closedBall 0 1) := fun σ =>
    hB.image _ (hf σ).continuousOn
  obtain ⟨e, he⟩ := exists_norm_eq V (zero_le_one : (0 : ℝ) ≤ 1)
  have hee : rip e e = 1 := by rw [rip_self, he]; norm_num
  have hmem : (e, (0 : ℝ)) ∈ f 1 '' Metric.closedBall 0 1 ∩ f (-1) '' Metric.closedBall 0 1 := by
    have he' : e ∈ Metric.closedBall (0 : V) 1 := by rw [mem_closedBall_zero_iff, he]
    constructor
    · exact ⟨e, he', by simp [f, hee]⟩
    · exact ⟨e, he', by simp [f, hee]⟩
  have hU := (hC 1).union ⟨_, hmem⟩ (hC (-1))
  convert hU using 1
  ext q
  constructor
  · intro hq
    have hq' : rip q.1 q.1 + q.2 ^ 2 = 1 := hq
    have hq1 : q.1 ∈ Metric.closedBall (0 : V) 1 := by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← rip_self]
      nlinarith [sq_nonneg q.2]
    have hs : Real.sqrt (1 - rip q.1 q.1) = |q.2| := by
      rw [show 1 - rip q.1 q.1 = q.2 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 q.2 with h | h
    · left; exact ⟨q.1, hq1, by simp only [f, hs, abs_of_nonneg h, one_mul]⟩
    · right; exact ⟨q.1, hq1, by simp only [f, hs, abs_of_neg h, neg_one_mul, neg_neg]⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    all_goals
      show rip z z + (_ * Real.sqrt (1 - rip z z)) ^ 2 = 1
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← rip_self] at hz
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring

/-- The hypotheses of `zero_energy` are satisfiable: for `V = ℂ²` (`n = 2`), the Euclidean unit
sphere with the atlas `esphAtlas` and the normal `esphNormal`. -/
example : ZeroCentreEnergy (esphAtlas (V := EuclideanSpace ℂ (Fin 2))) esphNormal ↔
    ∃ a, esph (V := EuclideanSpace ℂ (Fin 2)) = modelSet a ∧
      ∀ p ∈ esph (V := EuclideanSpace ℂ (Fin 2)), IsOutwardNormalAt a p (esphNormal p) :=
  zero_energy (by simp) (by rw [finrank_real_of_complex]) esph_isCompact esph_isConnected
    esphAtlas esphAtlas_cover (esph_isUnitNormal _)

end PansuC2
