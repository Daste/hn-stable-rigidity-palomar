/-
Sanity checks of the counting formulation of CKL-JS Theorem 1.3 (`JacobiSpectrum.countBelow`).

* `countBelow_mono`: `N(s)` is monotone in `s` (from the definition alone);
* `countBelow_lt_top`: `N(s) < ∞` for every `s` (discrete spectrum: compact resolvent of the
  semibounded Friedrichs operator);
* `countBelow_eq_zero_iff`: `N(s) = 0` iff `s ≤ −(2n − 1)`: the bottom of the spectrum is the
  simple eigenvalue `µ_{0,0,0} = −(2n − 1)` (`Q[φ] ≥ −(2n − 1)‖φ‖²_X` on test functions, sharp);
* `eq_zero_of_negDef`: in a space counted by `countBelow`, a test function vanishing on
  `I × S^{2n−1}` is `0` (it has `Q[φ] = ‖φ‖²_X = 0`, `jacobiForm_eq_zero_of_eqOn`). So `finrank F`
  is the dimension of the restrictions of `F` to `I × S^{2n−1}`: the values of the test functions
  off `I × S^{2n−1}` do not inflate `N`.
-/
module

public import PansuC2.Spectrum.Main
public import PansuC2.Spectrum.Product
public import PansuC2.Spectrum.Surface
public import PansuC2.Spectrum.SurfaceSanity

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace PansuC2.Spectrum

variable {n : ℕ}

theorem normSqX_nonneg (φ : ℝ × JacobiSpectrum.V n → ℝ) : 0 ≤ JacobiSpectrum.normSqX n φ :=
  integral_nonneg fun _ => mul_nonneg ((even_two_mul n).pow_nonneg _) (sq_nonneg _)

/-- `N(s)` is monotone in `s` (from the definition: `‖φ‖²_X ≥ 0`). -/
theorem countBelow_mono {s t : ℝ} (hst : s ≤ t) :
    JacobiSpectrum.countBelow n s ≤ JacobiSpectrum.countBelow n t := by
  unfold JacobiSpectrum.countBelow
  refine iSup₂_le fun F hF => iSup₂_le fun hT hneg => ?_
  refine le_iSup₂_of_le F hF (le_iSup₂_of_le hT (fun φ hφ h0 => ?_) le_rfl)
  exact (hneg φ hφ h0).trans_le (mul_le_mul_of_nonneg_right hst (normSqX_nonneg φ))

/-- `N(s) < ∞` for every `s`: the spectrum is discrete. -/
theorem countBelow_lt_top (hn : 2 ≤ n) (s : ℝ) : JacobiSpectrum.countBelow n s < ⊤ := by
  rw [countBelow_eq hn]
  exact (finite_eig_lt hn s).encard_lt_top

/-- On the index set every eigenvalue is `≥ µ_{0,0,0} = −(2n − 1)`. -/
theorem one_sub_two_mul_le_eig (hn : 2 ≤ n) {d m : ℕ} (hmd : m ≤ d) (k : ℕ) :
    1 - 2 * (n : ℝ) ≤ JacobiSpectrum.eig n d m k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hΛ : 0 ≤ JacobiSpectrum.bigΛ n d m := by
    unfold JacobiSpectrum.bigΛ
    nlinarith
  have hϱ := ϱ_ge_of hn hΛ
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [eig_eq]
  nlinarith

theorem eig_zero_zero_zero (hn : 2 ≤ n) : JacobiSpectrum.eig n 0 0 0 = 1 - 2 * (n : ℝ) := by
  have hΛ : JacobiSpectrum.bigΛ n 0 0 = 0 := by simp [JacobiSpectrum.bigΛ]
  rw [eig_eq, hΛ, JacobiSpectrum.ϱ_zero n hn]
  push_cast; ring

/-- **Bottom of the spectrum**: `N(s) = 0` iff `s ≤ −(2n − 1)`. -/
theorem countBelow_eq_zero_iff (hn : 2 ≤ n) (s : ℝ) :
    JacobiSpectrum.countBelow n s = 0 ↔ s ≤ 1 - 2 * (n : ℝ) := by
  rw [countBelow_eq hn, encard_eq_zero, eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra hs
    rw [not_le] at hs
    refine h (0, 0, 0, 0) ⟨⟨le_rfl, ⟨0, rfl⟩, ?_⟩, ?_⟩
    · simp [JacobiSpectrum.mult]
    · rw [eig_zero_zero_zero hn]; exact hs
  · rintro hs ⟨d, m, k, l⟩ ⟨⟨hmd, -, -⟩, hlt⟩
    exact absurd (hs.trans (one_sub_two_mul_le_eig hn hmd k)) (not_le.2 hlt)

/-- A differentiable function vanishing on `I × S^{2n−1}` has `∂_u φ = 0` there. -/
lemma du_eq_zero_of_eqOn {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : Differentiable ℝ φ)
    (h0 : ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n, φ (u, ζ) = 0) :
    ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n,
      JacobiSpectrum.du φ (u, ζ) = 0 := by
  have hI : IsOpen JacobiSpectrum.I := isOpen_Ioo
  intro u hu ζ
  have hd : HasDerivAt (fun t => φ (t, (ζ : JacobiSpectrum.V n)))
      (fderiv ℝ φ (u, ζ) (1, 0)) u := by
    have := (hφ (u, ζ)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u (ζ : JacobiSpectrum.V n)))
    exact this
  have hz : (fun t => φ (t, (ζ : JacobiSpectrum.V n))) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [hI.mem_nhds hu] with t ht using h0 t ht ζ
  exact hd.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hz)

/-- A differentiable function vanishing on `I × S^{2n−1}` has vanishing derivative along
`0 × ξ_ζ` there (`ξ_ζ` is tangent to the sphere). -/
lemma fderiv_ξ_eq_zero_of_eqOn {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : Differentiable ℝ φ)
    (h0 : ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n, φ (u, ζ) = 0) :
    ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n, ∀ w ∈ JacobiSpectrum.ξ ζ,
      fderiv ℝ φ (u, ζ) (0, w) = 0 := by
  intro u hu ζ w hw
  have hζw : ⟪(ζ : JacobiSpectrum.V n), w⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).1 hw
  have hζ1 : ‖(ζ : JacobiSpectrum.V n)‖ = 1 := by simp
  -- reduce to `‖w‖ = 1` by linearity
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [Prod.mk_zero_zero, map_zero]
  set e : JacobiSpectrum.V n := ‖w‖⁻¹ • w
  have he1 : ‖e‖ = 1 := by simp [e, norm_smul, hw0]
  have hζe : ⟪(ζ : JacobiSpectrum.V n), e⟫_ℂ = 0 := by
    simp [e, hζw]
  -- the great circle `cos t • ζ + sin t • e` lies on the sphere
  set c : ℝ → JacobiSpectrum.V n := fun t => Real.cos t • (ζ : JacobiSpectrum.V n) + Real.sin t • e
  have hc : ∀ t, ‖c t‖ = 1 := by
    intro t
    have h2 : ‖c t‖ ^ 2 = 1 := by
      simp only [c]
      rw [@norm_add_sq ℂ, RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.cos t),
        RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.sin t), inner_smul_left, inner_smul_right, hζe,
        norm_smul, norm_smul, hζ1, he1]
      simp only [mul_zero, map_zero, mul_one, add_zero, RCLike.norm_ofReal, sq_abs]
      linarith [Real.cos_sq_add_sin_sq t]
    have := norm_nonneg (c t)
    nlinarith
  have hc' : HasDerivAt c e 0 := by
    have := ((Real.hasDerivAt_cos 0).smul_const (ζ : JacobiSpectrum.V n)).add
      ((Real.hasDerivAt_sin 0).smul_const e)
    exact this.congr_deriv (by simp)
  have hd : HasDerivAt (fun t => φ (u, c t)) (fderiv ℝ φ (u, ζ) (0, e)) 0 := by
    have hc0 : c 0 = ζ := by simp [c]
    have := (hφ (u, c 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) u).prodMk hc')
    rw [hc0] at this
    exact this
  have hz : (fun t => φ (u, c t)) = fun _ => 0 := by
    funext t
    exact h0 u hu ⟨c t, by simpa using hc t⟩
  rw [hz] at hd
  have he0 : fderiv ℝ φ (u, ζ) (0, e) = 0 := ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hd).symm
  have hwe : ((0 : ℝ), w) = ‖w‖ • ((0 : ℝ), e) := by
    simp [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0)]
  rw [hwe, map_smul, he0, smul_zero]

/-- A differentiable function vanishing on `I × S^{2n−1}` has `Q[φ] = ‖φ‖²_X = 0`: the form and the
norm only see the restriction to `I × S^{2n−1}` (`∂_u` and `∇_b` are tangential derivatives). -/
theorem jacobiForm_eq_zero_of_eqOn {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : Differentiable ℝ φ)
    (h0 : ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n, φ (u, ζ) = 0) :
    JacobiSpectrum.jacobiForm n φ = 0 ∧ JacobiSpectrum.normSqX n φ = 0 := by
  have hdu := du_eq_zero_of_eqOn hφ h0
  have hξ := fderiv_ξ_eq_zero_of_eqOn hφ h0
  have hgb : ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n,
      JacobiSpectrum.gradbNorm φ (u, ζ) = 0 := by
    intro u hu ζ
    have hz : (fderiv ℝ φ (u, ζ)).comp ((ContinuousLinearMap.inr ℝ ℝ (JacobiSpectrum.V n)).comp
        (JacobiSpectrum.ξ (ζ : JacobiSpectrum.V n)).subtypeL) = 0 := by
      ext w
      simpa using hξ u hu ζ w w.2
    simp only [JacobiSpectrum.gradbNorm, hz]
    exact ContinuousLinearMap.opNorm_zero
  -- the integrands vanish `μ`-a.e.
  have hae : ∀ᵐ p ∂(JacobiSpectrum.μ n), p.1 ∈ JacobiSpectrum.I :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  constructor
  · rw [JacobiSpectrum.jacobiForm, integral_eq_zero_of_ae]
    filter_upwards [hae] with p hp
    simp [hdu p.1 hp p.2, hgb p.1 hp p.2, h0 p.1 hp p.2]
  · rw [JacobiSpectrum.normSqX, integral_eq_zero_of_ae]
    filter_upwards [hae] with p hp
    simp [h0 p.1 hp p.2]

/-- **No inflation by the ambient extension**: in a space `F` counted by `countBelow n s`, a test
function vanishing on `I × S^{2n−1}` is zero. -/
theorem eq_zero_of_negDef {s : ℝ} {F : Submodule ℝ (ℝ × JacobiSpectrum.V n → ℝ)}
    (hT : ∀ φ ∈ F, JacobiSpectrum.IsTest φ)
    (hneg : ∀ φ ∈ F, φ ≠ 0 → JacobiSpectrum.jacobiForm n φ < s * JacobiSpectrum.normSqX n φ)
    {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : φ ∈ F)
    (h0 : ∀ u ∈ JacobiSpectrum.I, ∀ ζ : JacobiSpectrum.Sph n, φ (u, ζ) = 0) : φ = 0 := by
  by_contra hne
  obtain ⟨hQ, hX⟩ := jacobiForm_eq_zero_of_eqOn ((hT φ hφ).1.differentiable (by simp)) h0
  have := hneg φ hφ hne
  rw [hQ, hX, mul_zero] at this
  exact lt_irrefl 0 this

end PansuC2.Spectrum
