/-
T6 step S0 of `PLAN.md`: **an abstract counting lemma** (Hilbert space, no geometry).

Setting: `H` a real Hilbert space, `T` a real vector space (test functions), `j A : T →ₗ[ℝ] H`
(the inclusion of test functions into `H` and the classical operator), `q φ = ⟪j φ, A φ⟫`,
`b` a Hilbert basis of `H` with "eigenvalues" `μ i` in the weak sense
`⟪b i, A φ⟫ = μ i ⟪b i, j φ⟫` for all `φ ∈ T`, `{i | μ i < s}` finite for every `s`, and every
finite family `(b i)_{i ∈ J}` approximable by elements of `T` in the sense of the Gram matrices of
`j` and of `q`. Then, for every `s`, the supremum of the dimensions of the finite-dimensional
subspaces `F ⊆ T` on which `q − s‖j·‖²` is negative definite equals `#{i | μ i < s}`
(`iSup_finrank_eq_encard`).

* Upper bound (`finrank_le_card`): a negative definite `F` of dimension `> N` contains `φ ≠ 0` with
  `⟪b i, j φ⟫ = 0` whenever `μ i < s`; by Parseval `q φ = Σ μ i ⟪b i, j φ⟫² ≥ s ‖j φ‖²`.
* Lower bound: the span of approximants of `(b i)_{μ i < s}` with Gram errors `< ε` satisfies
  `s‖j ψ‖² − q ψ ≥ (δ/2) Σ a_i²` for `ψ = Σ a_i φ_i` (`δ = min (s − μ i) > 0`), hence the
  approximants are linearly independent and their span is negative definite.

The transfer lemma `iSup_finrank_subtype` rewrites a supremum over subspaces of `E` contained in a
submodule `T₀` as a supremum over subspaces of `T₀`.
-/
module

public import Mathlib

@[expose] public section

open scoped InnerProductSpace

namespace PansuC2.Spectrum

variable {ι H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [AddCommGroup T] [Module ℝ T]

/-- Parseval lower bound: if `⟪b i, A φ⟫ = μ i ⟪b i, j φ⟫` for all `i`, and the coefficients
`⟪b i, j φ⟫` vanish for `μ i < s`, then `s ‖j φ‖² ≤ ⟪j φ, A φ⟫`. -/
theorem s_mul_norm_sq_le (j A : T →ₗ[ℝ] H) (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (heig : ∀ i φ, ⟪b i, A φ⟫_ℝ = μ i * ⟪b i, j φ⟫_ℝ) (s : ℝ) (φ : T)
    (h0 : ∀ i, μ i < s → ⟪b i, j φ⟫_ℝ = 0) :
    s * ‖j φ‖ ^ 2 ≤ ⟪j φ, A φ⟫_ℝ := by
  have h1 := b.hasSum_inner_mul_inner (j φ) (j φ)
  have h2 := b.hasSum_inner_mul_inner (j φ) (A φ)
  rw [← real_inner_self_eq_norm_sq]
  refine hasSum_le (fun i => ?_) (h1.mul_left s) h2
  rw [heig, real_inner_comm (b i) (j φ)]
  by_cases h : μ i < s
  · simp [h0 i h]
  · rw [not_lt] at h
    nlinarith [sq_nonneg ⟪b i, j φ⟫_ℝ]

/-- Upper bound of the counting lemma: a finite-dimensional subspace `F ⊆ T` on which
`⟪j φ, A φ⟫ < s ‖j φ‖²` for `φ ≠ 0` has dimension at most `#{i | μ i < s}`. -/
theorem finrank_le_card (j A : T →ₗ[ℝ] H) (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (heig : ∀ i φ, ⟪b i, A φ⟫_ℝ = μ i * ⟪b i, j φ⟫_ℝ) {s : ℝ} (hfin : {i | μ i < s}.Finite)
    (F : Submodule ℝ T) [FiniteDimensional ℝ F]
    (hneg : ∀ φ ∈ F, φ ≠ 0 → ⟪j φ, A φ⟫_ℝ < s * ‖j φ‖ ^ 2) :
    Module.finrank ℝ F ≤ hfin.toFinset.card := by
  by_contra hlt
  rw [not_le] at hlt
  set S := hfin.toFinset
  let L : F →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun φ i => ⟪b i, j φ⟫_ℝ
      map_add' := fun φ ψ => by ext i; simp [inner_add_right]
      map_smul' := fun c φ => by ext i; simp [inner_smul_right] }
  have hrank : Module.finrank ℝ (S → ℝ) < Module.finrank ℝ F := by simpa using hlt
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := L) hrank)
  have hcoef : ∀ i, μ i < s → ⟪b i, j φ⟫_ℝ = 0 := by
    intro i hi
    have := congrFun (LinearMap.mem_ker.mp hφ) ⟨i, by simpa [S] using hi⟩
    simpa [L] using this
  have h1 := s_mul_norm_sq_le j A b μ heig s φ hcoef
  have h2 := hneg φ φ.2 (by simpa using hφ0)
  linarith

/-- A finite set of reals below `s` stays a positive distance below `s`. -/
theorem exists_pos_le_sub (μ : ι → ℝ) {s : ℝ} (S : Finset ι) (hS : ∀ i ∈ S, μ i < s) :
    ∃ δ > 0, ∀ i ∈ S, δ ≤ s - μ i := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · refine ⟨S.inf' h (fun i => s - μ i), ?_, fun i hi => S.inf'_le _ hi⟩
    rw [gt_iff_lt, Finset.lt_inf'_iff]
    intro i hi
    linarith [hS i hi]

/-- Lower bound of the counting lemma: for a finite set `S` of indices with `μ i < s`, the
approximation hypothesis provides a subspace of `T` of dimension `#S` on which
`⟪j φ, A φ⟫ < s ‖j φ‖²` for `φ ≠ 0`. -/
theorem exists_negDef_finrank_eq [DecidableEq ι] (j A : T →ₗ[ℝ] H) (μ : ι → ℝ) {s : ℝ} (S : Finset ι)
    (hS : ∀ i ∈ S, μ i < s)
    (happrox : ∀ (J : Finset ι) (ε : ℝ), 0 < ε → ∃ φ : ι → T, ∀ i ∈ J, ∀ k ∈ J,
      |⟪j (φ i), j (φ k)⟫_ℝ - (if i = k then 1 else 0)| < ε ∧
      |⟪j (φ i), A (φ k)⟫_ℝ - (if i = k then μ i else 0)| < ε) :
    ∃ F : Submodule ℝ T, FiniteDimensional ℝ F ∧
      (∀ φ ∈ F, φ ≠ 0 → ⟪j φ, A φ⟫_ℝ < s * ‖j φ‖ ^ 2) ∧ Module.finrank ℝ F = S.card := by
  obtain ⟨δ, hδ, hδS⟩ := exists_pos_le_sub μ S hS
  set N : ℝ := (S.card : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set C : ℝ := |s| + 1
  have hC : 0 < C := by positivity
  set ε : ℝ := δ / (2 * C * (N + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨φ, hφ⟩ := happrox S ε hε
  let v : S → T := fun i => φ i
  -- the Gram matrices and their errors
  have hdiag : ∀ i k : S, |(s * ⟪j (v i), j (v k)⟫_ℝ - ⟪j (v i), A (v k)⟫_ℝ) -
      (if i = k then s - μ i else 0)| ≤ C * ε := by
    intro i k
    obtain ⟨h1, h2⟩ := hφ i i.2 k k.2
    have hik : ((i : ι) = k) ↔ i = k := Subtype.ext_iff.symm
    have e : (s * ⟪j (v i), j (v k)⟫_ℝ - ⟪j (v i), A (v k)⟫_ℝ) -
        (if i = k then s - μ i else 0) =
        s * (⟪j (φ i), j (φ k)⟫_ℝ - (if (i : ι) = k then 1 else 0)) -
        (⟪j (φ i), A (φ k)⟫_ℝ - (if (i : ι) = k then μ i else 0)) := by
      by_cases h : i = k
      · simp only [h, ite_true, v]; ring
      · simp only [h, hik, ite_false, v]; ring
    rw [e]
    calc _ ≤ |s * (⟪j (φ i), j (φ k)⟫_ℝ - (if (i : ι) = k then 1 else 0))| +
          |⟪j (φ i), A (φ k)⟫_ℝ - (if (i : ι) = k then μ i else 0)| := abs_sub _ _
      _ ≤ |s| * ε + ε := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left h1.le (abs_nonneg s)) h2.le
      _ = C * ε := by ring
  -- the key coercivity estimate
  have key : ∀ a : S → ℝ, δ / 2 * ∑ i, a i ^ 2 ≤
      s * ‖j (∑ i, a i • v i)‖ ^ 2 - ⟪j (∑ i, a i • v i), A (∑ i, a i • v i)⟫_ℝ := by
    intro a
    have hexp : s * ‖j (∑ i, a i • v i)‖ ^ 2 - ⟪j (∑ i, a i • v i), A (∑ i, a i • v i)⟫_ℝ =
        ∑ i, ∑ k, a i * a k * (s * ⟪j (v i), j (v k)⟫_ℝ - ⟪j (v i), A (v k)⟫_ℝ) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have hterm : ∀ i k : S, (if i = k then δ * a i ^ 2 else 0) - C * ε * ((a i ^ 2 + a k ^ 2) / 2)
        ≤ a i * a k * (s * ⟪j (v i), j (v k)⟫_ℝ - ⟪j (v i), A (v k)⟫_ℝ) := by
      intro i k
      set r := (s * ⟪j (v i), j (v k)⟫_ℝ - ⟪j (v i), A (v k)⟫_ℝ) -
        (if i = k then s - μ i else 0)
      have hr := hdiag i k
      have hab : |a i * a k| ≤ (a i ^ 2 + a k ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|a i| - |a k|), sq_abs (a i), sq_abs (a k)]
      have hprod : -(C * ε * ((a i ^ 2 + a k ^ 2) / 2)) ≤ a i * a k * r := by
        have h1 : |a i * a k * r| ≤ (a i ^ 2 + a k ^ 2) / 2 * (C * ε) := by
          rw [abs_mul]
          exact mul_le_mul hab hr (abs_nonneg _) (by positivity)
        have := neg_abs_le (a i * a k * r)
        linarith
      have hsplit : a i * a k * (s * ⟪j (v i), j (v k)⟫_ℝ - ⟪j (v i), A (v k)⟫_ℝ) =
          a i * a k * (if i = k then s - μ i else 0) + a i * a k * r := by
        simp only [r]; ring
      rw [hsplit]
      by_cases h : i = k
      · subst h
        simp only [ite_true]
        have := hδS i i.2
        nlinarith [sq_nonneg (a i)]
      · simp only [h, ite_false]
        linarith
    rw [hexp]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm i k
    refine le_trans ?_ hsum
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hcard : (Fintype.card S : ℝ) = N := by simp [N]
    have hdouble : ∑ i : S, ∑ k : S, C * ε * ((a i ^ 2 + a k ^ 2) / 2) =
        C * ε * (N * ∑ i, a i ^ 2) := by
      simp only [← Finset.mul_sum, add_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hcard, ← Finset.sum_div]
      ring
    rw [hdouble]
    have hCε : C * ε * N ≤ δ / 2 := by
      have e : C * ε = δ / (2 * (N + 1)) := by simp only [ε]; field_simp
      rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hpos : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
    rw [← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_right hCε hpos]
  -- the span of the approximants
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h := key g
    rw [hg] at h
    simp only [map_zero, norm_zero, inner_zero_left] at h
    have hsum : ∑ i, g i ^ 2 = 0 := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (g i)
      nlinarith
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (g i)).mp hsum i
      (Finset.mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  refine ⟨Submodule.span ℝ (Set.range v),
    FiniteDimensional.span_of_finite ℝ (Set.finite_range v), ?_, ?_⟩
  · intro ψ hψ hψ0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hψ
    have hc : 0 < ∑ i, c i ^ 2 := by
      by_contra hle
      rw [not_lt] at hle
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) =>
        sq_nonneg (c i)).mp (le_antisymm hle (Finset.sum_nonneg fun i _ => sq_nonneg (c i)))
      apply hψ0
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (h0 i (Finset.mem_univ _)), zero_smul]
    have := key c
    nlinarith
  · rw [finrank_span_eq_card hli]
    simp

/-- **Abstract counting lemma** (T6 step S0 of `PLAN.md`). Let `H` be a real inner product space,
`T` a real vector space, `j A : T →ₗ[ℝ] H`, `b` a Hilbert basis of `H` and `μ : ι → ℝ` such that
* (eig) `⟪b i, A φ⟫ = μ i ⟪b i, j φ⟫` for all `i` and all `φ ∈ T`;
* (fin) `{i | μ i < s}` is finite for every `s`;
* (approx) for every finite `J` and `ε > 0` there are `φ_i ∈ T` (`i ∈ J`) with
  `|⟪j φ_i, j φ_k⟫ − δ_{ik}| < ε` and `|⟪j φ_i, A φ_k⟫ − μ_i δ_{ik}| < ε` for `i, k ∈ J`.

Then for every `s` the supremum of `dim F` over finite-dimensional subspaces `F ⊆ T` with
`⟪j φ, A φ⟫ < s ‖j φ‖²` for all nonzero `φ ∈ F` equals `#{i | μ i < s}` (in `ℕ∞`). -/
theorem iSup_finrank_eq_encard [DecidableEq ι] (j A : T →ₗ[ℝ] H) (b : HilbertBasis ι ℝ H)
    (μ : ι → ℝ) (heig : ∀ i φ, ⟪b i, A φ⟫_ℝ = μ i * ⟪b i, j φ⟫_ℝ)
    (hfin : ∀ s : ℝ, {i | μ i < s}.Finite)
    (happrox : ∀ (J : Finset ι) (ε : ℝ), 0 < ε → ∃ φ : ι → T, ∀ i ∈ J, ∀ k ∈ J,
      |⟪j (φ i), j (φ k)⟫_ℝ - (if i = k then 1 else 0)| < ε ∧
      |⟪j (φ i), A (φ k)⟫_ℝ - (if i = k then μ i else 0)| < ε)
    (s : ℝ) :
    (⨆ (F : Submodule ℝ T) (_ : FiniteDimensional ℝ F)
      (_ : ∀ φ ∈ F, φ ≠ 0 → ⟪j φ, A φ⟫_ℝ < s * ‖j φ‖ ^ 2), (Module.finrank ℝ F : ℕ∞)) =
      {i | μ i < s}.encard := by
  rw [(hfin s).encard_eq_coe_toFinset_card]
  apply le_antisymm
  · refine iSup_le fun F => iSup_le fun hF => iSup_le fun hneg => ?_
    have := hF
    exact_mod_cast finrank_le_card j A b μ heig (hfin s) F hneg
  · obtain ⟨F, hF, hneg, hrank⟩ := exists_negDef_finrank_eq j A μ (hfin s).toFinset
      (fun i hi => by simpa using hi) happrox
    refine le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le hneg ?_))
    rw [hrank]

/-- Transfer lemma (T6 step S0 of `PLAN.md`): for a submodule `T₀` of a real vector space `E` and any
`f : E → ℝ`, the supremum of `dim F` over finite-dimensional subspaces `F ⊆ E` contained in `T₀`
with `f < 0` on `F ∖ {0}` equals the same supremum over finite-dimensional subspaces of `T₀`
(map/comap along `T₀.subtype`). -/
theorem iSup_finrank_subtype {E : Type*} [AddCommGroup E] [Module ℝ E] (T₀ : Submodule ℝ E)
    (f : E → ℝ) :
    (⨆ (F : Submodule ℝ E) (_ : FiniteDimensional ℝ F) (_ : ∀ φ ∈ F, φ ∈ T₀)
      (_ : ∀ φ ∈ F, φ ≠ 0 → f φ < 0), (Module.finrank ℝ F : ℕ∞)) =
      ⨆ (F : Submodule ℝ T₀) (_ : FiniteDimensional ℝ F) (_ : ∀ φ ∈ F, φ ≠ 0 → f φ < 0),
        (Module.finrank ℝ F : ℕ∞) := by
  apply le_antisymm
  · refine iSup_le fun F => iSup_le fun hF => iSup_le fun hT => iSup_le fun hneg => ?_
    have hmap : (F.comap T₀.subtype).map T₀.subtype = F :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hT)
    have hFD : FiniteDimensional ℝ (F.comap T₀.subtype) := by
      have hF' : FiniteDimensional ℝ ((F.comap T₀.subtype).map T₀.subtype) := by
        rw [hmap]; exact hF
      exact LinearEquiv.finiteDimensional
        (Submodule.equivMapOfInjective T₀.subtype T₀.injective_subtype _).symm
    refine le_iSup_of_le (F.comap T₀.subtype) (le_iSup_of_le hFD (le_iSup_of_le ?_ ?_))
    · intro ψ hψ hψ0
      exact hneg ψ (Submodule.mem_comap.mp hψ) (fun h => hψ0 (by exact_mod_cast h))
    · rw [← Submodule.finrank_map_subtype_eq T₀ (F.comap T₀.subtype), hmap]
  · refine iSup_le fun F => iSup_le fun hF => iSup_le fun hneg => ?_
    have := hF
    refine le_iSup_of_le (F.map T₀.subtype) (le_iSup_of_le inferInstance
      (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_)))
    · intro φ hφ
      obtain ⟨ψ, _, rfl⟩ := Submodule.mem_map.mp hφ
      exact ψ.2
    · intro φ hφ hφ0
      obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.mp hφ
      exact hneg ψ hψ (fun h => hφ0 (by simp [h]))
    · rw [Submodule.finrank_map_subtype_eq]

/-- Sanity check (non-vacuity of the hypotheses of `iSup_finrank_eq_encard`): on
`H = T = ℝ²` with `j = A = id`, the standard basis and `μ ≡ 1`, all hypotheses hold and the count
below `s = 2` is `2`. -/
example :
    (⨆ (F : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (_ : FiniteDimensional ℝ F)
      (_ : ∀ φ ∈ F, φ ≠ 0 → ⟪φ, φ⟫_ℝ < 2 * ‖φ‖ ^ 2), (Module.finrank ℝ F : ℕ∞)) = 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  have h := iSup_finrank_eq_encard LinearMap.id LinearMap.id b (fun _ => (1 : ℝ))
    (fun i φ => by simp) (fun s => Set.toFinite _)
    (fun J ε hε => ⟨b, fun i _ k _ => by
      have := orthonormal_iff_ite.mp b.orthonormal i k
      simp only [LinearMap.id_apply, this]
      constructor <;> split_ifs <;> simpa using hε⟩) 2
  simp only [LinearMap.id_apply] at h
  rw [h]
  norm_num [Set.encard_univ]

end PansuC2.Spectrum
