/-
T7 of `PLAN.md`, concrete part: **the energy norm on test functions and the approximants**.

* `jacobiPair_eq_inner`: on test functions, `Q(ψ, χ) = ⟪j ψ, A χ⟫` (polarization of
  `jacobiForm_eq_inner`, symmetry `Qbil_comm`);
* `energyNormSq_eq`: `‖ψ‖²_E = Q[ψ] + (2n − 1) H[ψ]`, `H[ψ] = ∫ cos^{2n−2}u ψ²`, and the comparisons
  `normSqX ≤ H ≤ ‖·‖²_E`; hence `Q[ψ] + 2n ‖ψ‖²_X ≤ (2n + 1) ‖ψ‖²_E` (`wsq_le_energy`) and
  `‖ψ‖²_E ≤ Q[ψ] + 2n ‖ψ‖²_X + (2n − 1) H[ψ]` (`energy_le_wsq`);
* for a finite combination `ψ_m = Σ a_r φ_m^{e r}` of the approximants `phiM`:
  `j ψ_m → Σ a_r b_{e r}` (`tendsto_jT_comb`), `⟪j ψ_m, A ψ_m⟫ → Σ a_r² µ_{e r}`
  (`tendsto_Q_comb`, from `tendsto_defect`), and `H[ψ_m − ψ_l] → 0` (`tendsto_H_comb`; dominated
  convergence with `|cos^{n−1} f_{q,k}| ≤ K`, which needs no derivative of the cut-off).
-/
module

public import PansuC2.Spectrum.JacobiApprox
public import PansuC2.Spectrum.JacobiEigen
public import PansuC2.Spectrum.KernelAbstract
public import PansuC2.Spectrum.KernelSurface
public import PansuC2.T2.Slice

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace ContDiff

noncomputable section

namespace PansuC2.Spectrum

variable {n : ℕ}

/-! ### The pairing on test functions -/

/-- `Q(ψ, χ) = ⟪j ψ, A χ⟫` for test functions (`n ≥ 1`). -/
theorem jacobiPair_eq_inner (hn : 1 ≤ n) (ψ χ : Tst n) :
    JacobiSpectrum.jacobiPair n ψ χ = ⟪jT n ψ, AT n χ⟫_ℝ := by
  have h1 := jacobiForm_eq_inner hn (ψ + χ)
  have h2 := jacobiForm_eq_inner hn (ψ - χ)
  have hs : ⟪jT n χ, AT n ψ⟫_ℝ = ⟪jT n ψ, AT n χ⟫_ℝ := by
    rw [inner_jT_AT hn, inner_jT_AT hn, Qbil_comm χ.2.1 ψ.2.1]
  unfold JacobiSpectrum.jacobiPair
  rw [show (ψ : ℝ × JacobiSpectrum.V n → ℝ) + χ = ((ψ + χ : Tst n) : ℝ × JacobiSpectrum.V n → ℝ)
      from rfl, show (ψ : ℝ × JacobiSpectrum.V n → ℝ) - χ = ((ψ - χ : Tst n) :
        ℝ × JacobiSpectrum.V n → ℝ) from rfl, h1, h2]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hs]
  ring

/-! ### Integrals of test functions over `I × S` -/

lemma isFiniteMeasure_μ (n : ℕ) : IsFiniteMeasure (JacobiSpectrum.μ n) := by
  unfold JacobiSpectrum.μ JacobiSpectrum.I
  infer_instance

lemma integrable_of_van {G : ℝ × JacobiSpectrum.Sph n → ℝ} (hG : Continuous G) {a : ℝ}
    (hva : ∀ p : ℝ × JacobiSpectrum.Sph n, a < |p.1| → G p = 0) :
    Integrable G (JacobiSpectrum.μ n) := by
  have := isFiniteMeasure_μ n
  obtain ⟨C, hC⟩ := exists_bound_of_van hG hva
  exact Integrable.of_bound hG.aestronglyMeasurable C (Eventually.of_forall hC)

/-- `H[ψ] = ∫∫ cos^{2n−2}u ψ²`. -/
def Hsq (n : ℕ) (ψ : ℝ × JacobiSpectrum.V n → ℝ) : ℝ :=
  ∫ p, cos p.1 ^ (2 * n - 2) * ψ (p.1, p.2) ^ 2 ∂JacobiSpectrum.μ n

section Integrands

open PansuC2.CR

attribute [local instance] InnerProductSpace.complexToReal

/-- The three integrands of a test function are integrable. -/
theorem integrable_test (ψ : Tst n) :
    Integrable (fun p : ℝ × JacobiSpectrum.Sph n => cos p.1 ^ (2 * n) *
      JacobiSpectrum.du (ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) ^ 2) (JacobiSpectrum.μ n) ∧
    Integrable (fun p : ℝ × JacobiSpectrum.Sph n => cos p.1 ^ (2 * n - 2) *
      JacobiSpectrum.gradbNorm (ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) ^ 2) (JacobiSpectrum.μ n) ∧
    Integrable (fun p : ℝ × JacobiSpectrum.Sph n => cos p.1 ^ (2 * n - 2) *
      (ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) ^ 2) (JacobiSpectrum.μ n) := by
  obtain ⟨a, ha, hva⟩ := ψ.2.vanOut
  have hs := ψ.2.1
  set f : ℝ × JacobiSpectrum.V n → ℝ := (ψ : ℝ × JacobiSpectrum.V n → ℝ)
  have hc : Continuous fun p : ℝ × JacobiSpectrum.Sph n => cos p.1 := continuous_cos.comp continuous_fst
  have hemb : Continuous fun p : ℝ × JacobiSpectrum.Sph n => ((p.1, (p.2 : JacobiSpectrum.V n)) :
      ℝ × JacobiSpectrum.V n) := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hhg : Continuous fun q : ℝ × JacobiSpectrum.V n => horGrad (fun x => f (q.1, x)) q.2 :=
    Slice.continuous_horGrad_slice (φ := fun u x => f (u, x)) (hs.of_le (by simp))
  refine ⟨integrable_of_van ((hc.pow _).mul (((contDiff_du hs).continuous.comp hemb).pow 2))
      (a := a) fun p hp => by simp [hva.duF (p.1, (p.2 : JacobiSpectrum.V n)) hp], ?_,
    integrable_of_van ((hc.pow _).mul ((hs.continuous.comp hemb).pow 2)) (a := a)
      fun p hp => by simp [f, hva (p.1, (p.2 : JacobiSpectrum.V n)) hp]⟩
  have e : (fun p : ℝ × JacobiSpectrum.Sph n => cos p.1 ^ (2 * n - 2) *
      JacobiSpectrum.gradbNorm f (p.1, p.2) ^ 2) = fun p => cos p.1 ^ (2 * n - 2) *
        ‖horGrad (fun x => f (p.1, x)) (p.2 : JacobiSpectrum.V n)‖ ^ 2 := by
    funext p
    rw [gradbNorm_eq hs p.1 (by simp)]
  rw [e]
  refine integrable_of_van ((hc.pow _).mul (((hhg.comp hemb).norm).pow 2)) (a := a) fun p hp => ?_
  have h0 : ∀ x, f (p.1, x) = 0 := fun x => hva (p.1, x) hp
  simp [horGrad_slice_zero h0]

end Integrands

lemma cos_pow_le (n : ℕ) (hn : 1 ≤ n) (u : ℝ) : cos u ^ (2 * n) ≤ cos u ^ (2 * n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 2 - 2 = 2 * k by omega, pow_add]
  have h0 : 0 ≤ cos u ^ (2 * k) := by rw [pow_mul]; positivity
  have h1 : cos u ^ 2 ≤ 1 := by nlinarith [cos_sq_add_sin_sq u, sq_nonneg (sin u)]
  nlinarith

lemma cos_pow_even_nonneg (k : ℕ) (u : ℝ) : 0 ≤ cos u ^ (2 * k) := by
  rw [pow_mul]; positivity

/-- The energy and the Jacobi form split into the three integrals of `integrable_test`. -/
theorem energy_decomp (ψ : Tst n) :
    JacobiSpectrum.energyNormSq n ψ =
      (∫ p, cos p.1 ^ (2 * n) * JacobiSpectrum.du (ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) ^ 2
        ∂JacobiSpectrum.μ n) +
      (∫ p, cos p.1 ^ (2 * n - 2) * JacobiSpectrum.gradbNorm (ψ : ℝ × JacobiSpectrum.V n → ℝ)
        (p.1, p.2) ^ 2 ∂JacobiSpectrum.μ n) + Hsq n ψ ∧
    JacobiSpectrum.jacobiForm n ψ =
      (∫ p, cos p.1 ^ (2 * n) * JacobiSpectrum.du (ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) ^ 2
        ∂JacobiSpectrum.μ n) +
      (∫ p, cos p.1 ^ (2 * n - 2) * JacobiSpectrum.gradbNorm (ψ : ℝ × JacobiSpectrum.V n → ℝ)
        (p.1, p.2) ^ 2 ∂JacobiSpectrum.μ n) - (2 * n - 2) * Hsq n ψ := by
  obtain ⟨i1, i2, i3⟩ := integrable_test ψ
  have i12 : Integrable (fun p : ℝ × JacobiSpectrum.Sph n =>
      cos p.1 ^ (2 * n) * JacobiSpectrum.du (ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) ^ 2 +
        cos p.1 ^ (2 * n - 2) * JacobiSpectrum.gradbNorm (ψ : ℝ × JacobiSpectrum.V n → ℝ)
          (p.1, p.2) ^ 2) (JacobiSpectrum.μ n) := i1.add i2
  constructor
  · rw [Hsq, ← integral_add i1 i2, ← integral_add i12 i3]
    unfold JacobiSpectrum.energyNormSq
    congr 1; funext p; ring
  · rw [Hsq, ← integral_add i1 i2, ← integral_const_mul, ← integral_sub i12 (i3.const_mul _)]
    unfold JacobiSpectrum.jacobiForm
    congr 1; funext p; ring

lemma integral_du_nonneg (ψ : Tst n) : 0 ≤ ∫ p, cos p.1 ^ (2 * n) *
    JacobiSpectrum.du (ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) ^ 2 ∂JacobiSpectrum.μ n :=
  integral_nonneg fun _ => mul_nonneg (cos_pow_even_nonneg n _) (sq_nonneg _)

lemma integral_gradb_nonneg (ψ : Tst n) : 0 ≤ ∫ p, cos p.1 ^ (2 * n - 2) *
    JacobiSpectrum.gradbNorm (ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) ^ 2 ∂JacobiSpectrum.μ n := by
  refine integral_nonneg fun _ => mul_nonneg ?_ (sq_nonneg _)
  rcases Nat.lt_or_ge n 1 with h | h
  · simp [show n = 0 by omega]
  · rw [show 2 * n - 2 = 2 * (n - 1) by omega]; exact cos_pow_even_nonneg _ _

/-- `‖ψ‖²_E = Q[ψ] + (2n − 1) H[ψ]` on test functions. -/
theorem energyNormSq_eq (ψ : Tst n) :
    JacobiSpectrum.energyNormSq n ψ = JacobiSpectrum.jacobiForm n ψ + (2 * n - 1) * Hsq n ψ := by
  obtain ⟨e1, e2⟩ := energy_decomp ψ
  rw [e1, e2]; ring

theorem normSqX_le_Hsq (hn : 1 ≤ n) (ψ : Tst n) : JacobiSpectrum.normSqX n ψ ≤ Hsq n ψ := by
  obtain ⟨-, -, i3⟩ := integrable_test ψ
  have i4 : Integrable (fun p : ℝ × JacobiSpectrum.Sph n => cos p.1 ^ (2 * n) *
      (ψ : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) ^ 2) (JacobiSpectrum.μ n) := by
    refine i3.mono' ((((continuous_cos.comp continuous_fst).pow _).mul ((ψ.2.1.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cos_pow_even_nonneg n _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (cos_pow_le n hn _) (sq_nonneg _)
  exact integral_mono i4 i3 fun p => mul_le_mul_of_nonneg_right (cos_pow_le n hn _) (sq_nonneg _)

theorem Hsq_nonneg (ψ : ℝ × JacobiSpectrum.V n → ℝ) : 0 ≤ Hsq n ψ := by
  refine integral_nonneg fun p => mul_nonneg ?_ (sq_nonneg _)
  rcases Nat.lt_or_ge n 1 with h | h
  · simp [show n = 0 by omega]
  · rw [show 2 * n - 2 = 2 * (n - 1) by omega]; exact cos_pow_even_nonneg _ _

theorem Hsq_le_energy (ψ : Tst n) : Hsq n ψ ≤ JacobiSpectrum.energyNormSq n ψ := by
  rw [(energy_decomp ψ).1]
  linarith [integral_du_nonneg ψ, integral_gradb_nonneg ψ]

/-- `Q[ψ] + 2n ‖ψ‖²_X ≤ (2n + 1) ‖ψ‖²_E`. -/
theorem wsq_le_energy (hn : 1 ≤ n) (ψ : Tst n) :
    ⟪jT n ψ, AT n ψ⟫_ℝ + 2 * n * ‖jT n ψ‖ ^ 2 ≤ (2 * n + 1) * JacobiSpectrum.energyNormSq n ψ := by
  rw [← jacobiForm_eq_inner hn, jT_apply, norm_jX_sq]
  have e := energyNormSq_eq ψ
  have h1 := normSqX_le_Hsq hn ψ
  have h2 := Hsq_le_energy ψ
  have h3 := Hsq_nonneg (n := n) ψ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- `‖ψ‖²_E ≤ Q[ψ] + 2n ‖ψ‖²_X + (2n − 1) H[ψ]`. -/
theorem energy_le_wsq (hn : 1 ≤ n) (ψ : Tst n) :
    JacobiSpectrum.energyNormSq n ψ ≤
      ⟪jT n ψ, AT n ψ⟫_ℝ + 2 * n * ‖jT n ψ‖ ^ 2 + (2 * n - 1) * Hsq n ψ := by
  rw [energyNormSq_eq, jacobiForm_eq_inner hn]
  have : 0 ≤ 2 * (n : ℝ) * ‖jT n ψ‖ ^ 2 := by positivity
  linarith

/-! ### Finite combinations of the approximants -/

variable {κ : Type*} [Fintype κ]

/-- `ψ_m = Σ_r a_r φ_m^{e r}`. -/
def combM (e : κ → AngIndex n × ℕ) (a : κ → ℝ) (m : ℕ) : Tst n := ∑ r, a r • phiM m (e r)

lemma combM_apply (e : κ → AngIndex n × ℕ) (a : κ → ℝ) (m : ℕ) (p : ℝ × JacobiSpectrum.V n) :
    (combM e a m : ℝ × JacobiSpectrum.V n → ℝ) p = ∑ r, a r * (gD (δs m) (e r) p.1 * angY (e r).1 p.2) := by
  simp only [combM, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    phiM_apply, smul_eq_mul]

theorem tendsto_jT_comb (hn : 2 ≤ n) (e : κ → AngIndex n × ℕ) (a : κ → ℝ) :
    Tendsto (fun m => jT n (combM e a m)) atTop (𝓝 (∑ r, a r • prodBasis hn (e r))) := by
  simp only [combM, map_sum, map_smul]
  exact tendsto_finsetSum _ fun r _ => (tendsto_jT_phiM hn (e r)).const_smul (a r)

theorem tendsto_inner_phiM (hn : 2 ≤ n) (i k : AngIndex n × ℕ) :
    Tendsto (fun m => ⟪jT n (phiM m i), AT n (phiM m k)⟫_ℝ) atTop
      (𝓝 (if i = k then prodEig i else 0)) := by
  have horth : ⟪prodBasis hn i, prodBasis hn k⟫_ℝ = if i = k then 1 else 0 :=
    orthonormal_iff_ite.1 (prodBasis hn).orthonormal i k
  have hT1 : Tendsto (fun m => ⟪jT n (phiM m i), jT n (phiM m k)⟫_ℝ) atTop
      (𝓝 (if i = k then 1 else 0)) := by
    rw [← horth]; exact (tendsto_jT_phiM hn i).inner (tendsto_jT_phiM hn k)
  have h := (tendsto_defect hn i k).add (hT1.const_mul (prodEig k))
  have e : (0 : ℝ) + prodEig k * (if i = k then 1 else 0) = if i = k then prodEig i else 0 := by
    split_ifs with h' <;> simp [h']
  rw [e] at h
  refine h.congr fun m => ?_
  ring

theorem tendsto_Q_comb (hn : 2 ≤ n) {e : κ → AngIndex n × ℕ} (he : Function.Injective e)
    (a : κ → ℝ) :
    Tendsto (fun m => ⟪jT n (combM e a m), AT n (combM e a m)⟫_ℝ) atTop
      (𝓝 (∑ r, prodEig (e r) * a r ^ 2)) := by
  classical
  have hexp : ∀ m, ⟪jT n (combM e a m), AT n (combM e a m)⟫_ℝ =
      ∑ r, ∑ s, a r * a s * ⟪jT n (phiM m (e r)), AT n (phiM m (e s))⟫_ℝ := by
    intro m
    simp only [combM, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  have hlim : (∑ r, prodEig (e r) * a r ^ 2) =
      ∑ r, ∑ s, a r * a s * (if e r = e s then prodEig (e r) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · simp; ring
    · intro s _ hs
      simp [show e r ≠ e s from fun h => hs (he h).symm]
    · simp
  simp only [hexp]
  rw [hlim]
  exact tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ =>
    (tendsto_inner_phiM hn (e r) (e s)).const_mul _

lemma inner_basis_comb (hn : 2 ≤ n) (e : κ → AngIndex n × ℕ) (a : κ → ℝ) (i : AngIndex n × ℕ) :
    ⟪prodBasis hn i, ∑ r, a r • prodBasis hn (e r)⟫_ℝ =
      ∑ r, if e r = i then a r else 0 := by
  classical
  simp only [inner_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [orthonormal_iff_ite.1 (prodBasis hn).orthonormal i (e r)]
  by_cases h : e r = i
  · simp [h]
  · simp [h, Ne.symm h]

/-- Weighted convergence `Σ (µ_i + 2n)(⟪b i, j ψ_m⟫ − ⟪b i, x₀⟫)² → 0` for a combination whose
limit lies in the kernel or is a single basis vector (`Σ_F µ ⟪b, x₀⟫² = lim Q[ψ_m]`). -/
theorem exists_wdist_comb (hn : 2 ≤ n) {e : κ → AngIndex n × ℕ} (he : Function.Injective e)
    (a : κ → ℝ) :
    ∃ r : ℕ → ℝ, (∀ m, HasSum (fun i => (prodEig i + 2 * n) *
        (⟪prodBasis hn i, jT n (combM e a m)⟫_ℝ -
          ⟪prodBasis hn i, ∑ s, a s • prodBasis hn (e s)⟫_ℝ) ^ 2) (r m)) ∧
      Tendsto r atTop (𝓝 0) := by
  classical
  set x₀ := ∑ s, a s • prodBasis hn (e s)
  set F := Finset.univ.image e
  have hF : ∀ i ∉ F, ⟪prodBasis hn i, x₀⟫_ℝ = 0 := by
    intro i hi
    rw [inner_basis_comb hn e]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (Finset.mem_image.2 ⟨r, Finset.mem_univ _, h⟩) hi
  have hval : ∀ r, ⟪prodBasis hn (e r), x₀⟫_ℝ = a r := by
    intro r
    rw [inner_basis_comb hn e, Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [show e s ≠ e r from fun h => hs (he h)]
    · simp
  have hQ := tendsto_Q_comb hn he a
  have hsum : (∑ r, prodEig (e r) * a r ^ 2) =
      ∑ i ∈ F, prodEig i * ⟪prodBasis hn i, x₀⟫_ℝ ^ 2 := by
    rw [Finset.sum_image fun r _ s _ h => he h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hval]
  rw [hsum] at hQ
  exact exists_wdist_tendsto (jT n) (AT n) (prodBasis hn) prodEig (inner_prodBasis_AT hn)
    (2 * n) (combM e a) x₀ F hF (tendsto_jT_comb hn e a) hQ

/-- The cut-off part of the energy of `ψ_m − ψ_l` tends to `0`. -/
theorem tendsto_H_comb (hn : 2 ≤ n) (e : κ → AngIndex n × ℕ) (a : κ → ℝ) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ l ≥ N, Hsq n (combM e a m - combM e a l : Tst n) < ε := by
  -- the limit profile `B = Σ a_r f_r Y_r` and the uniform bound on `cos^{n−1} B`
  set B : ℝ × JacobiSpectrum.Sph n → ℝ := fun p =>
    ∑ r, a r * (radFun n (ϱq (e r).1) (e r).2 p.1 * angY (e r).1 p.2)
  have hK : ∀ r, ∃ K, 0 ≤ K ∧ ∀ u ∈ Ioo (-(π / 2)) (π / 2),
      |cos u ^ (n - 1) * radFun n (ϱq (e r).1) (e r).2 u| ≤ K := by
    intro r
    obtain ⟨K, hK0, hK⟩ := radFun_bounds (n := n) (one_le_ϱq hn (e r).1) (e r).2
    refine ⟨K, hK0, fun u hu => ?_⟩
    have hc := cos_pos_of_mem_Ioo hu
    have h := (hK u hu).1
    have e1 : cos u ^ n * radFun n (ϱq (e r).1) (e r).2 u =
        cos u * (cos u ^ (n - 1) * radFun n (ϱq (e r).1) (e r).2 u) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [e1, abs_mul, abs_of_pos hc] at h
    exact le_of_mul_le_mul_left (by linarith) hc
  choose K hK0 hKb using hK
  choose C hC0 hCb using fun r => exists_bound_angY (e r).1
  set M0 : ℝ := ∑ r, |a r| * (K r * C r)
  have hB : ∀ p : ℝ × JacobiSpectrum.Sph n, p.1 ∈ Ioo (-(π / 2)) (π / 2) →
      |cos p.1 ^ (n - 1) * B p| ≤ M0 := by
    intro p hp
    simp only [B, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [show cos p.1 ^ (n - 1) * (a r * (radFun n (ϱq (e r).1) (e r).2 p.1 * angY (e r).1 p.2)) =
      a r * ((cos p.1 ^ (n - 1) * radFun n (ϱq (e r).1) (e r).2 p.1) * angY (e r).1 p.2) by ring,
      abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hKb r p.1 hp) (hCb r p.2) (abs_nonneg _)
      (hK0 r)) (abs_nonneg _)
  -- `G_m = cos^{2n−2}(χ_m − 1)² B²` and dominated convergence
  set G : ℕ → ℝ × JacobiSpectrum.Sph n → ℝ := fun m p =>
    cos p.1 ^ (2 * n - 2) * ((h1 (δs m) p.1 - 1) * B p) ^ 2
  have hpow : ∀ u : ℝ, cos u ^ (2 * n - 2) = (cos u ^ (n - 1)) ^ 2 := fun u => by
    rw [← pow_mul]; congr 1; omega
  have hmeasB : Measurable B := by
    refine Finset.measurable_sum _ fun r _ => measurable_const.mul
      (((measurable_radFun _ _).comp measurable_fst).mul
        (((contDiff_angY (e r).1).continuous.comp
          (continuous_subtype_val.comp continuous_snd)).measurable))
  have hmeasG : ∀ m, Measurable (G m) := fun m =>
    ((measurable_cos.comp measurable_fst).pow_const _).mul
      ((((continuous_h1 _).comp continuous_fst).measurable.sub_const 1).mul hmeasB |>.pow_const 2)
  have hGb : ∀ m, ∀ᵐ p ∂JacobiSpectrum.μ n, ‖G m p‖ ≤ M0 ^ 2 := by
    intro m
    filter_upwards [ae_μ_mem n] with p hp
    have hh : |h1 (δs m) p.1 - 1| ≤ 1 := by
      have h0 := hh_nonneg (cos p.1 / δs m)
      have h1' := hh_le_one (cos p.1 / δs m)
      show |hh (cos p.1 / δs m) - 1| ≤ 1
      rw [abs_le]; constructor <;> linarith
    have e1 : G m p = ((h1 (δs m) p.1 - 1) * (cos p.1 ^ (n - 1) * B p)) ^ 2 := by
      simp only [G, hpow]; ring
    rw [e1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul]
    have := hB p hp
    have hM0 : 0 ≤ M0 := (abs_nonneg _).trans this
    gcongr
    calc |h1 (δs m) p.1 - 1| * |cos p.1 ^ (n - 1) * B p| ≤ 1 * M0 :=
          mul_le_mul hh this (abs_nonneg _) zero_le_one
      _ = M0 := one_mul _
  have hGlim : Tendsto (fun m => ∫ p, G m p ∂JacobiSpectrum.μ n) atTop (𝓝 0) := by
    have := isFiniteMeasure_μ n
    have h := tendsto_integral_of_dominated_convergence (fun _ => M0 ^ 2)
      (fun m => (hmeasG m).aestronglyMeasurable) (integrable_const _) hGb
      (f := fun _ => (0 : ℝ)) ?_
    · simpa using h
    · filter_upwards [ae_μ_mem n] with p hp
      have hc := cos_pos_of_mem_Ioo hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_h1_one hc] with m hm
      simp [G, hm]
  have hGint : ∀ m, Integrable (G m) (JacobiSpectrum.μ n) := by
    intro m
    have := isFiniteMeasure_μ n
    exact Integrable.of_bound (hmeasG m).aestronglyMeasurable _ (hGb m)
  -- `H[ψ_m − ψ_l] ≤ 2 ∫ G_m + 2 ∫ G_l`
  have hle : ∀ m l, Hsq n (combM e a m - combM e a l : Tst n) ≤
      2 * ∫ p, G m p ∂JacobiSpectrum.μ n + 2 * ∫ p, G l p ∂JacobiSpectrum.μ n := by
    intro m l
    obtain ⟨-, -, i3⟩ := integrable_test (combM e a m - combM e a l)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hGint m).const_mul _) ((hGint l).const_mul _)]
    refine integral_mono_ae i3 (((hGint m).const_mul _).add ((hGint l).const_mul _)) ?_
    filter_upwards [ae_μ_mem n] with p hp
    have hval : ∀ k, (combM e a k : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) = h1 (δs k) p.1 * B p := by
      intro k
      rw [combM_apply]
      simp only [B, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [(gD_derivs (n := n) (δs k) (e r) hp).1]
      ring
    have hsub : ((combM e a m - combM e a l : Tst n) : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) =
        (combM e a m : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) -
          (combM e a l : ℝ × JacobiSpectrum.V n → ℝ) (p.1, p.2) := rfl
    rw [hsub, hval, hval]
    simp only [G]
    have h0 : 0 ≤ cos p.1 ^ (2 * n - 2) := by rw [hpow]; positivity
    have : (h1 (δs m) p.1 * B p - h1 (δs l) p.1 * B p) ^ 2 ≤
        2 * ((h1 (δs m) p.1 - 1) * B p) ^ 2 + 2 * ((h1 (δs l) p.1 - 1) * B p) ^ 2 := by
      nlinarith [sq_nonneg ((h1 (δs m) p.1 - 1) * B p + (h1 (δs l) p.1 - 1) * B p)]
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hGlim) (ε / 4) (by positivity)
  refine ⟨N, fun m hm l hl => ?_⟩
  have a1 := hN m hm
  have a2 := hN l hl
  rw [Real.dist_eq, sub_zero] at a1 a2
  have := hle m l
  have b1 := le_abs_self (∫ p, G m p ∂JacobiSpectrum.μ n)
  have b2 := le_abs_self (∫ p, G l p ∂JacobiSpectrum.μ n)
  linarith

end PansuC2.Spectrum
