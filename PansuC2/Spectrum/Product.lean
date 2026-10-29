/-
T6 step S3 of `PLAN.md`, part 2: **the product eigenbasis of `X = L²(I × S^{2n−1}, dσ_H)`**.

* `Xmeas n = radMeasure n ⊗ sphereMeasure n`, and `Xmeas_eq`: it equals
  `(JacobiSpectrum.μ n).withDensity (cos^{2n} u)`; `normSqX_eq`: `JacobiSpectrum.normSqX n φ`
  is `∫ φ² dXmeas`; `jX`, `norm_jX_sq`: continuous functions (in particular test functions,
  `IsTest.continuous`) define elements of `X` with `‖j φ‖² = normSqX n φ`.
* `ϱq q = ϱ(Λ_{d,m})` for `q = (d, m, ℓ)`: `1/2 ≤ ϱq q` and `ϱq(ϱq − 1) = (n−1)(n−2) + Λ_{d,m}`
  (`Λ_{d,m} ≥ 2(n−1)d ≥ 0` for `m ≤ d`).
* `prodBasis hn` (`n ≥ 2`): the Hilbert basis `(q, k) ↦ f_k^{(ϱ_q)}(u) Y_q(ζ)` of `X`
  (`ProductL2` with the radial bases `radBasis` and the angular basis `angBasis`),
  `coeFn_prodBasis`; eigenvalue `prodEig (q, k) = eig n d m k = (ϱ_q + k)² − n²`
  (`prodBasis_radial_ode` restates `radFun_ode` for it).
* Counting: `finite_prodEig_lt`, `encard_prodEig_lt`: `{(q, k) : µ < s}` is finite and in
  bijection with `{(d, m, k, ℓ) : IsIndex n, eig n d m k < s}` (`(d,m,ℓ),k ↦ (d,m,k,ℓ)`).
-/
module

public import PansuC2.Spectrum.ProductL2
public import PansuC2.Spectrum.Radial
public import PansuC2.Spectrum.Angular

@[expose] public section

open MeasureTheory Set Real Filter
open scoped InnerProductSpace ContDiff

noncomputable section

namespace PansuC2.Spectrum

/-- The measure `cos^{2n}u du dω` on `I × S^{2n−1}` (`dσ_H`, CKL-JS Corollary 3.2). -/
def Xmeas (n : ℕ) : Measure (ℝ × JacobiSpectrum.Sph n) :=
  (radMeasure n).prod (JacobiSpectrum.sphereMeasure n)

/-- The space `X = L²(I × S^{2n−1}, cos^{2n}u du dω)`. -/
abbrev X (n : ℕ) : Type := Lp ℝ 2 (Xmeas n)

instance (n : ℕ) : IsFiniteMeasure (radMeasure n) := isFiniteMeasure_radMeasure n

instance (n : ℕ) : IsFiniteMeasure (JacobiSpectrum.sphereMeasure n) := by
  unfold JacobiSpectrum.sphereMeasure; infer_instance

instance (n : ℕ) : IsFiniteMeasure (Xmeas n) := by unfold Xmeas; infer_instance

/-- `Xmeas n = cos^{2n}u · (du dω)` (`JacobiSpectrum.μ n`). -/
theorem Xmeas_eq (n : ℕ) : Xmeas n =
    (JacobiSpectrum.μ n).withDensity (fun p => ENNReal.ofReal (cos p.1 ^ (2 * n))) :=
  prod_withDensity_left (by fun_prop)

lemma cos_pow_two_mul_nonneg (n : ℕ) (u : ℝ) : 0 ≤ cos u ^ (2 * n) := by
  rw [pow_mul]; positivity

/-- `‖φ‖²_X = ∫ φ² d(cos^{2n}u du dω)` (`JacobiSpectrum.normSqX`). -/
theorem normSqX_eq (n : ℕ) (φ : ℝ × JacobiSpectrum.V n → ℝ) :
    JacobiSpectrum.normSqX n φ = ∫ p, φ (p.1, p.2) ^ 2 ∂Xmeas n := by
  rw [Xmeas_eq, show (fun p : ℝ × JacobiSpectrum.Sph n => ENNReal.ofReal (cos p.1 ^ (2 * n))) =
      fun p => (((cos p.1 ^ (2 * n)).toNNReal : NNReal) : ENNReal) from rfl,
    integral_withDensity_eq_integral_smul (by fun_prop), JacobiSpectrum.normSqX]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (cos_pow_two_mul_nonneg n p.1), smul_eq_mul]

/-- Continuous functions on `ℝ × ℂⁿ` restrict to elements of `X`. -/
theorem memLp_X_of_continuous {n : ℕ} {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : Continuous φ) :
    MemLp (fun p : ℝ × JacobiSpectrum.Sph n => φ (p.1, p.2)) 2 (Xmeas n) := by
  have hc : Continuous fun p : ℝ × JacobiSpectrum.Sph n => φ (p.1, p.2) :=
    hφ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -(π / 2)) (b := π / 2)).prod
    (isCompact_univ (X := JacobiSpectrum.Sph n))).exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  have h := (Measure.quasiMeasurePreserving_fst (μ := radMeasure n)
    (ν := JacobiSpectrum.sphereMeasure n)).ae (ae_radMeasure_mem n)
  filter_upwards [h] with p hp
  exact hC p ⟨Ioo_subset_Icc_self hp, mem_univ _⟩

/-- The map `j` from continuous functions (in particular test functions) to `X`. -/
def jX {n : ℕ} (φ : ℝ × JacobiSpectrum.V n → ℝ) (hφ : Continuous φ) : X n :=
  (memLp_X_of_continuous hφ).toLp _

lemma coeFn_jX {n : ℕ} (φ : ℝ × JacobiSpectrum.V n → ℝ) (hφ : Continuous φ) :
    jX φ hφ =ᵐ[Xmeas n] fun p => φ (p.1, p.2) :=
  MemLp.coeFn_toLp _

/-- `‖j φ‖²_X = normSqX n φ`. -/
theorem norm_jX_sq {n : ℕ} (φ : ℝ × JacobiSpectrum.V n → ℝ) (hφ : Continuous φ) :
    ‖jX φ hφ‖ ^ 2 = JacobiSpectrum.normSqX n φ := by
  rw [normSqX_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_jX φ hφ] with p hp
  rw [hp, real_inner_apply, sq]

theorem IsTest.continuous {n : ℕ} {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : JacobiSpectrum.IsTest φ) :
    Continuous φ :=
  hφ.1.continuous


/-! ### The radial exponent `ϱ_{d,m}` -/

/-- `Λ_{d,m} ≥ 0` for `m ≤ d`. -/
theorem bigΛ_nonneg {n d m : ℕ} (hn : 1 ≤ n) (hmd : m ≤ d) : 0 ≤ JacobiSpectrum.bigΛ n d m := by
  have h1 : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold JacobiSpectrum.bigΛ
  nlinarith

/-- `2(n−1) d ≤ Λ_{d,m}` for `m ≤ d`. -/
theorem le_bigΛ {n d m : ℕ} (hmd : m ≤ d) :
    2 * ((n : ℝ) - 1) * d ≤ JacobiSpectrum.bigΛ n d m := by
  have h1 : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold JacobiSpectrum.bigΛ
  nlinarith

theorem half_le_ϱ (n : ℕ) (L : ℝ) : 1 / 2 ≤ JacobiSpectrum.ϱ n L := by
  unfold JacobiSpectrum.ϱ
  have := Real.sqrt_nonneg (1 + 4 * (((n : ℝ) - 1) * ((n : ℝ) - 2) + L))
  linarith

/-- `ϱ(ϱ − 1) = (n−1)(n−2) + Λ` (the relation required by `radFun_ode`). -/
theorem ϱ_mul_ϱ_sub_one {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L) :
    JacobiSpectrum.ϱ n L * (JacobiSpectrum.ϱ n L - 1) = ((n : ℝ) - 1) * ((n : ℝ) - 2) + L := by
  have hnn : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this; norm_num
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have hpos : 0 ≤ 1 + 4 * (((n : ℝ) - 1) * ((n : ℝ) - 2) + L) := by linarith
  unfold JacobiSpectrum.ϱ
  have := Real.sq_sqrt hpos
  nlinarith

/-- The radial exponent of the angular sector of `q = (d, m, ℓ)`: `ϱ_q = ϱ(Λ_{d,m})`. -/
def ϱq {n : ℕ} (q : AngIndex n) : ℝ := JacobiSpectrum.ϱ n (JacobiSpectrum.bigΛ n q.1.1 q.1.2.1)

theorem half_le_ϱq {n : ℕ} (q : AngIndex n) : 1 / 2 ≤ ϱq q := half_le_ϱ _ _

theorem ϱq_rel {n : ℕ} (hn : 1 ≤ n) (q : AngIndex n) :
    ϱq q * (ϱq q - 1) = ((n : ℝ) - 1) * ((n : ℝ) - 2) + JacobiSpectrum.bigΛ n q.1.1 q.1.2.1 :=
  ϱ_mul_ϱ_sub_one hn (bigΛ_nonneg hn q.2.1)

/-! ### The product basis -/

instance (n : ℕ) : Countable (AngIndex n) := by unfold AngIndex; infer_instance

/-- **The eigenbasis of `X`**: `φ_{(q,k)}(u, ζ) = f_k^{(ϱ_q)}(u) Y_q(ζ)` (`n ≥ 2`). -/
def prodBasis {n : ℕ} (hn : 2 ≤ n) : HilbertBasis (AngIndex n × ℕ) ℝ (X n) :=
  prodHilbertBasis (angBasis (by omega : 1 ≤ n)) (fun q => radBasis n (half_le_ϱq q))

/-- The eigenvalue of `prodBasis (q, k)`: `µ = (ϱ_q + k)² − n² = JacobiSpectrum.eig n d m k`. -/
def prodEig {n : ℕ} (qk : AngIndex n × ℕ) : ℝ := JacobiSpectrum.eig n qk.1.1.1 qk.1.1.2.1 qk.2

theorem prodEig_eq {n : ℕ} (qk : AngIndex n × ℕ) :
    prodEig qk = (ϱq qk.1 + qk.2) ^ 2 - (n : ℝ) ^ 2 := rfl

theorem coeFn_prodBasis {n : ℕ} (hn : 2 ≤ n) (qk : AngIndex n × ℕ) :
    prodBasis hn qk =ᵐ[Xmeas n] fun p => radFun n (ϱq qk.1) qk.2 p.1 * angY qk.1 p.2 := by
  have h := coeFn_prodHilbertBasis (angBasis (by omega : 1 ≤ n))
    (fun q => radBasis n (half_le_ϱq q)) qk
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := radMeasure n)
    (ν := JacobiSpectrum.sphereMeasure n)).ae_eq_comp (coeFn_radBasis n (half_le_ϱq qk.1) qk.2)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := radMeasure n)
    (ν := JacobiSpectrum.sphereMeasure n)).ae_eq_comp (angBasis_ae (by omega : 1 ≤ n) qk.1)
  filter_upwards [h, h1, h2] with p hp hp1 hp2
  simp only [Function.comp] at hp1 hp2
  exact hp.trans (by rw [hp1, hp2])

/-- The basis functions solve the separated Jacobi equation: radial part (`radFun_ode`) with
`Λ = Λ_{d,m}`, angular part `−Δ_b Y_q = Λ_{d,m} Y_q` (`Aop_angY`). -/
theorem prodBasis_radial_ode {n : ℕ} (hn : 2 ≤ n) (qk : AngIndex n × ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    -deriv (fun v => cos v ^ (2 * n) * deriv (radFun n (ϱq qk.1) qk.2) v) u +
      (JacobiSpectrum.bigΛ n qk.1.1.1 qk.1.1.2.1 - 2 * n + 2) * cos u ^ (2 * n - 2) *
        radFun n (ϱq qk.1) qk.2 u =
      prodEig qk * cos u ^ (2 * n) * radFun n (ϱq qk.1) qk.2 u :=
  radFun_ode (by omega) (by linarith [half_le_ϱq qk.1]) (ϱq_rel (by omega) qk.1) qk.2 hu

/-! ### Counting -/

/-- `((d, m, ℓ), k) ↦ (d, m, k, ℓ)`. -/
def reidx {n : ℕ} (qk : AngIndex n × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (qk.1.1.1, qk.1.1.2.1, qk.2, qk.1.1.2.2)

theorem reidx_injective (n : ℕ) : Function.Injective (reidx (n := n)) := by
  rintro ⟨⟨⟨d, m, l⟩, hq⟩, k⟩ ⟨⟨⟨d', m', l'⟩, hq'⟩, k'⟩ h
  simp only [reidx, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem image_reidx (n : ℕ) (s : ℝ) :
    reidx '' {qk : AngIndex n × ℕ | prodEig qk < s} =
      {q : ℕ × ℕ × ℕ × ℕ | JacobiSpectrum.IsIndex n q ∧
        JacobiSpectrum.eig n q.1 q.2.1 q.2.2.1 < s} := by
  ext ⟨d, m, k, l⟩
  constructor
  · rintro ⟨⟨⟨⟨d', m', l'⟩, hq⟩, k'⟩, hs, h⟩
    simp only [reidx, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hq, hs⟩
  · rintro ⟨hq, hs⟩
    exact ⟨⟨⟨(d, m, l), hq⟩, k⟩, hs, rfl⟩

theorem finite_eig_lt {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    {q : ℕ × ℕ × ℕ × ℕ | JacobiSpectrum.IsIndex n q ∧
      JacobiSpectrum.eig n q.1 q.2.1 q.2.2.1 < s}.Finite := by
  set B := ⌈s + (n : ℝ) ^ 2⌉₊
  set L := ∑ d ∈ Finset.range (B + 1), ∑ m ∈ Finset.range (B + 1), JacobiSpectrum.mult n d m
  refine (Finset.finite_toSet (Finset.range (B + 1) ×ˢ Finset.range (B + 1) ×ˢ
    Finset.range (B + 1) ×ˢ Finset.range (L + 1))).subset ?_
  rintro ⟨d, m, k, l⟩ ⟨⟨hmd, -, hl⟩, hs⟩
  change m ≤ d at hmd
  change l < JacobiSpectrum.mult n d m at hl
  change JacobiSpectrum.eig n d m k < s at hs
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set ϱ := JacobiSpectrum.ϱ n (JacobiSpectrum.bigΛ n d m)
  have hϱ : 1 / 2 ≤ ϱ := half_le_ϱ _ _
  have hrel := ϱ_mul_ϱ_sub_one (by omega : 1 ≤ n) (bigΛ_nonneg (by omega : 1 ≤ n) hmd)
  have hlow := le_bigΛ (n := n) hmd
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs' : (ϱ + k) ^ 2 < s + (n : ℝ) ^ 2 := by
    have : JacobiSpectrum.eig n d m k = (ϱ + k) ^ 2 - (n : ℝ) ^ 2 := rfl
    linarith
  have hB : s + (n : ℝ) ^ 2 ≤ B := Nat.le_ceil _
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; norm_num
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
  have hkB : k ≤ B := by
    have : (k : ℝ) ≤ B := by nlinarith
    exact_mod_cast this
  have hnn : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
  have hdB : d ≤ B := by
    have : (d : ℝ) ≤ B := by nlinarith
    exact_mod_cast this
  have hlL : l ≤ L := by
    have h1 : JacobiSpectrum.mult n d m ≤ ∑ m ∈ Finset.range (B + 1), JacobiSpectrum.mult n d m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    have h2 : ∑ m ∈ Finset.range (B + 1), JacobiSpectrum.mult n d m ≤ L :=
      Finset.single_le_sum (f := fun d => ∑ m ∈ Finset.range (B + 1), JacobiSpectrum.mult n d m)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    omega
  simp only [Finset.coe_product, Finset.coe_range, mem_prod, mem_Iio]
  omega

/-- **Counting bridge**: `{(q, k) : µ_{q,k} < s}` is finite and has as many elements as the index
set `{(d, m, k, ℓ) : IsIndex, eig n d m k < s}` of `JacobiSpectrum.countBelow_eq`. -/
theorem finite_prodEig_lt {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    {qk : AngIndex n × ℕ | prodEig qk < s}.Finite := by
  have h := finite_eig_lt hn s
  rw [← image_reidx] at h
  exact h.of_finite_image (reidx_injective n).injOn

theorem encard_prodEig_lt (n : ℕ) (s : ℝ) :
    {qk : AngIndex n × ℕ | prodEig qk < s}.encard =
      {q : ℕ × ℕ × ℕ × ℕ | JacobiSpectrum.IsIndex n q ∧
        JacobiSpectrum.eig n q.1 q.2.1 q.2.2.1 < s}.encard := by
  rw [← image_reidx, (reidx_injective n).injOn.encard_image]


/-! ### Sanity check -/

/-- For `n = 2` the ground state `(d, m, ℓ, k) = (0, 0, 0, 0)` has `ϱ = 1`, `µ = 1 − 4 = −3`
(the index-one direction, cf. `radFun_ode`'s example). -/
example : JacobiSpectrum.eig 2 0 0 0 = -3 := by
  simp [JacobiSpectrum.eig, JacobiSpectrum.ϱ, JacobiSpectrum.bigΛ]
  norm_num

end PansuC2.Spectrum
