/-
T7 of `PLAN.md`, abstract part: **weighted Parseval estimates** for the kernel of the Jacobi
operator (no geometry).

Setting of `Counting`: a real inner product space `H` with a Hilbert basis `b`, maps
`j, A : T → H` with `⟪b i, A φ⟫ = µ_i ⟪b i, j φ⟫`, and a constant `c` with `µ_i + c ≥ 1`
(the weights `w_i = µ_i + c`).

* `hasSum_wsq`: `Σ w_i ⟪b i, j φ⟫² = ⟪j φ, A φ⟫ + c ‖j φ‖²`;
* `hasSum_mu_mul`: `Σ µ_i ⟪b i, j ψ⟫ ⟪b i, j φ⟫ = ⟪j ψ, A φ⟫`;
* `exists_wdist_tendsto`: if `j χ_m → x₀`, `x₀` has finitely many nonzero coefficients and
  `⟪j χ_m, A χ_m⟫ → Σ µ_i ⟪b i, x₀⟫²`, then `Σ w_i (⟪b i, j χ_m⟫ − ⟪b i, x₀⟫)² → 0`;
* `mu_mul_inner_eq_zero`: if `j ψ_k → x` with `Σ w_i ⟪b i, j ψ_k⟫²` bounded, and the
  approximants `χ_m` of `b i₀` satisfy `⟪x, A χ_m⟫ = 0`, then `µ_{i₀} ⟪b i₀, x⟫ = 0`.
-/
module

public import PansuC2.Spectrum.Counting

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace PansuC2.Spectrum

variable {ι H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [AddCommGroup T] [Module ℝ T]
  (j A : T →ₗ[ℝ] H) (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
  (heig : ∀ i φ, ⟪b i, A φ⟫_ℝ = μ i * ⟪b i, j φ⟫_ℝ)
include heig

/-- `Σ µ_i ⟪b i, j ψ⟫ ⟪b i, j φ⟫ = ⟪j ψ, A φ⟫`. -/
theorem hasSum_mu_mul (ψ φ : T) :
    HasSum (fun i => μ i * ⟪b i, j ψ⟫_ℝ * ⟪b i, j φ⟫_ℝ) ⟪j ψ, A φ⟫_ℝ := by
  refine (b.hasSum_inner_mul_inner (j ψ) (A φ)).congr_fun fun i => ?_
  rw [heig, real_inner_comm (b i) (j ψ)]
  ring

/-- `Σ (µ_i + c) ⟪b i, j φ⟫² = ⟪j φ, A φ⟫ + c ‖j φ‖²`. -/
theorem hasSum_wsq (c : ℝ) (φ : T) :
    HasSum (fun i => (μ i + c) * ⟪b i, j φ⟫_ℝ ^ 2) (⟪j φ, A φ⟫_ℝ + c * ‖j φ‖ ^ 2) := by
  have h1 := hasSum_mu_mul j A b μ heig φ φ
  have h2 := (b.hasSum_inner_mul_inner (j φ) (j φ)).mul_left c
  rw [real_inner_self_eq_norm_sq] at h2
  refine (h1.add h2).congr_fun fun i => ?_
  rw [real_inner_comm (j φ) (b i)]
  ring

omit heig in
/-- Parseval for a vector with finitely many nonzero coefficients. -/
theorem norm_sq_eq_sum_of_support (x : H) (F : Finset ι) (hF : ∀ i ∉ F, ⟪b i, x⟫_ℝ = 0) :
    ‖x‖ ^ 2 = ∑ i ∈ F, ⟪b i, x⟫_ℝ ^ 2 := by
  have h := b.hasSum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  have h2 : HasSum (fun i => ⟪x, b i⟫_ℝ * ⟪b i, x⟫_ℝ) (∑ i ∈ F, ⟪x, b i⟫_ℝ * ⟪b i, x⟫_ℝ) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by rw [hF i hi, mul_zero]
  rw [h.unique h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm x (b i), sq]

/-- **Weighted convergence of approximants.** If `j χ_m → x₀`, `⟪b i, x₀⟫ = 0` outside a finite
`F`, and `⟪j χ_m, A χ_m⟫ → Σ_F µ_i ⟪b i, x₀⟫²`, then the weighted distances
`Σ (µ_i + c)(⟪b i, j χ_m⟫ − ⟪b i, x₀⟫)²` tend to `0`. -/
theorem exists_wdist_tendsto (c : ℝ) (χ : ℕ → T) (x₀ : H) (F : Finset ι)
    (hF : ∀ i ∉ F, ⟪b i, x₀⟫_ℝ = 0) (hj : Tendsto (fun m => j (χ m)) atTop (𝓝 x₀))
    (hQ : Tendsto (fun m => ⟪j (χ m), A (χ m)⟫_ℝ) atTop
      (𝓝 (∑ i ∈ F, μ i * ⟪b i, x₀⟫_ℝ ^ 2))) :
    ∃ r : ℕ → ℝ, (∀ m, HasSum (fun i => (μ i + c) * (⟪b i, j (χ m)⟫_ℝ - ⟪b i, x₀⟫_ℝ) ^ 2) (r m)) ∧
      Tendsto r atTop (𝓝 0) := by
  set a0 : ι → ℝ := fun i => ⟪b i, x₀⟫_ℝ
  set r : ℕ → ℝ := fun m => (⟪j (χ m), A (χ m)⟫_ℝ + c * ‖j (χ m)‖ ^ 2) -
    ∑ i ∈ F, (μ i + c) * (2 * ⟪b i, j (χ m)⟫_ℝ * a0 i - a0 i ^ 2)
  refine ⟨r, fun m => ?_, ?_⟩
  · have h1 := hasSum_wsq j A b μ heig c (χ m)
    have h2 : HasSum (fun i => (μ i + c) * (2 * ⟪b i, j (χ m)⟫_ℝ * a0 i - a0 i ^ 2))
        (∑ i ∈ F, (μ i + c) * (2 * ⟪b i, j (χ m)⟫_ℝ * a0 i - a0 i ^ 2)) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by simp [a0, hF i hi]
    refine (h1.sub h2).congr_fun fun i => ?_
    ring
  · have hnorm := norm_sq_eq_sum_of_support b x₀ F hF
    have hlim : (∑ i ∈ F, μ i * a0 i ^ 2 + c * ‖x₀‖ ^ 2) -
        ∑ i ∈ F, (μ i + c) * (2 * ⟪b i, x₀⟫_ℝ * a0 i - a0 i ^ 2) = 0 := by
      rw [hnorm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [a0]
      ring
    rw [← hlim]
    refine (hQ.add ((hj.norm.pow 2).const_mul c)).sub (tendsto_finsetSum _ fun i _ => ?_)
    exact (((tendsto_const_nhds.inner hj).const_mul 2).mul_const _ |>.sub_const _).const_mul _

/-- **The key estimate.** Let `c ≥ 1` and `µ_i + c ≥ 1`. If `j ψ_k → x` with eventually bounded
`⟪j ψ_k, A ψ_k⟫ + c ‖j ψ_k‖² ≤ M`, and `χ_m` approximate `b i₀` in the weighted sense with
`⟪x, A χ_m⟫ = 0`, then `µ_{i₀} ⟪b i₀, x⟫ = 0`. -/
theorem mu_mul_inner_eq_zero {c : ℝ} (hc : 1 ≤ c) (hw : ∀ i, 1 ≤ μ i + c) (x : H) (ψ : ℕ → T)
    (hψ : Tendsto (fun k => j (ψ k)) atTop (𝓝 x)) (M : ℝ)
    (hM : ∀ᶠ k in atTop, ⟪j (ψ k), A (ψ k)⟫_ℝ + c * ‖j (ψ k)‖ ^ 2 ≤ M)
    (i₀ : ι) (χ : ℕ → T) (r : ℕ → ℝ)
    (hr : ∀ m, HasSum (fun i => (μ i + c) * (⟪b i, j (χ m)⟫_ℝ - ⟪b i, b i₀⟫_ℝ) ^ 2) (r m))
    (hr0 : Tendsto r atTop (𝓝 0)) (hx : ∀ m, ⟪x, A (χ m)⟫_ℝ = 0) :
    μ i₀ * ⟪b i₀, x⟫_ℝ = 0 := by
  have hc0 : 0 < c := by linarith
  have habs : ∀ i, |μ i| ≤ c * (μ i + c) := by
    intro i
    have := hw i
    rcases le_or_gt 0 (μ i) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_neg h]; nlinarith
  -- `D(k, m) = ⟪j ψ_k, A χ_m⟫ − µ_{i₀} ⟪b i₀, j ψ_k⟫` as a series
  have hD : ∀ k m, HasSum (fun i => μ i * ⟪b i, j (ψ k)⟫_ℝ * (⟪b i, j (χ m)⟫_ℝ - ⟪b i, b i₀⟫_ℝ))
      (⟪j (ψ k), A (χ m)⟫_ℝ - μ i₀ * ⟪b i₀, j (ψ k)⟫_ℝ) := by
    intro k m
    have h1 := hasSum_mu_mul j A b μ heig (ψ k) (χ m)
    have h2 : HasSum (fun i => μ i * ⟪b i, j (ψ k)⟫_ℝ * ⟪b i, b i₀⟫_ℝ)
        (μ i₀ * ⟪b i₀, j (ψ k)⟫_ℝ) := by
      have h := (b.hasSum_inner_mul_inner (b i₀) (j (ψ k))).mul_left (μ i₀)
      have e : ∀ i, μ i * ⟪b i, j (ψ k)⟫_ℝ * ⟪b i, b i₀⟫_ℝ =
          μ i₀ * (⟪b i₀, b i⟫_ℝ * ⟪b i, j (ψ k)⟫_ℝ) := by
        classical
        intro i
        rw [real_inner_comm (b i₀) (b i)]
        by_cases hi : i = i₀
        · subst hi; ring
        · rw [orthonormal_iff_ite.1 b.orthonormal i₀ i]; simp [Ne.symm hi]
      exact h.congr_fun e
    convert h1.sub h2 using 1
    funext i; ring
  -- the bound `|D(k, m)| ≤ c (t W_k + r_m / t) / 2`
  have hbound : ∀ k m (W : ℝ), HasSum (fun i => (μ i + c) * ⟪b i, j (ψ k)⟫_ℝ ^ 2) W →
      ∀ t > 0, |⟪j (ψ k), A (χ m)⟫_ℝ - μ i₀ * ⟪b i₀, j (ψ k)⟫_ℝ| ≤ c * (t * W + r m / t) / 2 := by
    intro k m W hW t ht
    have hg : HasSum (fun i => c * (t * ((μ i + c) * ⟪b i, j (ψ k)⟫_ℝ ^ 2) +
        (μ i + c) * (⟪b i, j (χ m)⟫_ℝ - ⟪b i, b i₀⟫_ℝ) ^ 2 / t) / 2)
        (c * (t * W + r m / t) / 2) :=
      (((hW.mul_left t).add ((hr m).div_const t)).mul_left c).div_const 2
    have hterm : ∀ i, |μ i * ⟪b i, j (ψ k)⟫_ℝ * (⟪b i, j (χ m)⟫_ℝ - ⟪b i, b i₀⟫_ℝ)| ≤
        c * (t * ((μ i + c) * ⟪b i, j (ψ k)⟫_ℝ ^ 2) +
          (μ i + c) * (⟪b i, j (χ m)⟫_ℝ - ⟪b i, b i₀⟫_ℝ) ^ 2 / t) / 2 := by
      intro i
      set a := ⟪b i, j (ψ k)⟫_ℝ
      set e := ⟪b i, j (χ m)⟫_ℝ - ⟪b i, b i₀⟫_ℝ
      have hwi : 0 < μ i + c := by linarith [hw i]
      have hamgm : |a| * |e| ≤ (t * a ^ 2 + e ^ 2 / t) / 2 := by
        have h0 : 0 ≤ (t * |a| - |e|) ^ 2 := sq_nonneg _
        have h1 : (t * |a| - |e|) ^ 2 = t ^ 2 * a ^ 2 + e ^ 2 - 2 * t * (|a| * |e|) := by
          rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
        have e1 : (t * a ^ 2 + e ^ 2 / t) / 2 = (t ^ 2 * a ^ 2 + e ^ 2) / (2 * t) := by
          field_simp
        rw [e1, le_div_iff₀ (by positivity)]
        nlinarith
      rw [abs_mul, abs_mul]
      calc |μ i| * |a| * |e| ≤ c * (μ i + c) * (|a| * |e|) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (habs i) (by positivity)
        _ ≤ c * (μ i + c) * ((t * a ^ 2 + e ^ 2 / t) / 2) := by gcongr
        _ = _ := by ring
    rw [abs_le]
    constructor
    · have := hasSum_le (fun i => neg_le_of_abs_le (hterm i)) hg.neg (hD k m)
      linarith
    · exact hasSum_le (fun i => le_of_abs_le (hterm i)) (hD k m) hg
  -- pass to the limit in `k`, then in `m` and `t`
  set X0 := μ i₀ * ⟪b i₀, x⟫_ℝ
  have hstep : ∀ m, ∀ t > 0, |X0| ≤ c * (t * max M 0 + r m / t) / 2 := by
    intro m t ht
    have hlim : Tendsto (fun k => ⟪j (ψ k), A (χ m)⟫_ℝ - μ i₀ * ⟪b i₀, j (ψ k)⟫_ℝ) atTop
        (𝓝 (⟪x, A (χ m)⟫_ℝ - X0)) :=
      (hψ.inner tendsto_const_nhds).sub ((tendsto_const_nhds.inner hψ).const_mul _)
    rw [hx m, zero_sub] at hlim
    have hle : ∀ᶠ k in atTop, |⟪j (ψ k), A (χ m)⟫_ℝ - μ i₀ * ⟪b i₀, j (ψ k)⟫_ℝ| ≤
        c * (t * max M 0 + r m / t) / 2 := by
      filter_upwards [hM] with k hk
      have hW := hasSum_wsq j A b μ heig c (ψ k)
      refine (hbound k m _ hW t ht).trans ?_
      gcongr
      exact hk.trans (le_max_left _ _)
    have := le_of_tendsto hlim.abs hle
    rwa [abs_neg] at this
  have hstep2 : ∀ t > 0, |X0| ≤ c * (t * max M 0) / 2 := by
    intro t ht
    have hlim : Tendsto (fun m => c * (t * max M 0 + r m / t) / 2) atTop
        (𝓝 (c * (t * max M 0 + 0 / t) / 2)) :=
      ((tendsto_const_nhds.add (hr0.div_const t)).const_mul c).div_const 2
    rw [zero_div, add_zero] at hlim
    exact ge_of_tendsto hlim (Eventually.of_forall fun m => hstep m t ht)
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  by_contra hne
  have hpos : 0 < |X0| := abs_pos.2 hne
  set t := |X0| / (c * (max M 0 + 1))
  have ht : 0 < t := by positivity
  have h := hstep2 t ht
  have : c * (t * max M 0) / 2 < |X0| := by
    have e : c * (t * max M 0) = |X0| * (max M 0 / (max M 0 + 1)) := by
      simp only [t]; field_simp
    rw [e]
    have : max M 0 / (max M 0 + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  linarith

end PansuC2.Spectrum
