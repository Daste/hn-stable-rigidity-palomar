/-
T6 step S5 of `PLAN.md`: **the Jacobi spectrum of the unit Pansu sphere** (CKL-JS Theorem 1.3,
index one and nullity `2n + 1`), on the counting formulation of `PansuC2.Spectrum.Surface`.

* `countBelow_eq`: `countBelow n s = #{(d, m, k, ℓ) : IsIndex n, µ_{d,m,k} < s}` (`n ≥ 2`).
  Proof: `iSup_finrank_subtype` (subspaces of test functions), `jacobiForm_eq_inner` and
  `norm_jX_sq` (the form and the norm are `⟪j φ, A φ⟫` and `‖j φ‖²`), the abstract counting lemma
  `iSup_finrank_eq_encard` with the eigenbasis `prodBasis` (`inner_prodBasis_AT`,
  `finite_prodEig_lt`, `happrox_prodBasis`), and `encard_prodEig_lt`.
* `eig_classify`: `µ_{0,0,0} = 1 − 2n < 0`, `µ_{0,0,1} = µ_{1,1,0} = 0`, every other
  `µ_{d,m,k} > 0` (`ϱ(Λ) ≥ n − 1`, `ϱ(0) = n − 1`, `ϱ(2n−2) = n`, `ϱ(Λ) > n` for `Λ > 2n − 2`,
  and `Λ_{d,m} ≥ 2(n−1) d`).
* `countBelow_zero`: `countBelow n 0 = 1` (index one);
  `exists_countBelow_pos`: `countBelow n δ = 2n + 2` for all `0 < δ ≤ ε` (`M_{0,0} = 1`,
  `M_{1,1} = 2n`: nullity `1 + 2n`).
-/
module

public import PansuC2.Spectrum.Counting
public import PansuC2.Spectrum.JacobiApprox
public import PansuC2.Spectrum.JacobiEigen
public import PansuC2.Spectrum.Surface
public import PansuC2.Spectrum.SurfaceSanity

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace ContDiff

noncomputable section

namespace PansuC2.Spectrum

variable {n : ℕ}

/-- **CKL-JS Theorem 1.3 (counting form)**: for `n ≥ 2` and every `s`, the number of
eigenvalues `< s` of the Jacobi operator of the unit Pansu sphere (the supremum of dimensions of
spaces of test functions on which `Q − s‖·‖²_X` is negative definite) equals the number of
indices `(d, m, k, ℓ)` with `µ_{d,m,k} < s`. -/
theorem countBelow_eq (hn : 2 ≤ n) (s : ℝ) :
    JacobiSpectrum.countBelow n s = {q : ℕ × ℕ × ℕ × ℕ | JacobiSpectrum.IsIndex n q ∧
      JacobiSpectrum.eig n q.1 q.2.1 q.2.2.1 < s}.encard := by
  set f : (ℝ × JacobiSpectrum.V n → ℝ) → ℝ :=
    fun φ => JacobiSpectrum.jacobiForm n φ - s * JacobiSpectrum.normSqX n φ
  have h1 : JacobiSpectrum.countBelow n s =
      ⨆ (F : Submodule ℝ (ℝ × JacobiSpectrum.V n → ℝ)) (_ : FiniteDimensional ℝ F)
        (_ : ∀ φ ∈ F, φ ∈ testSub n) (_ : ∀ φ ∈ F, φ ≠ 0 → f φ < 0),
        (Module.finrank ℝ F : ℕ∞) := by
    unfold JacobiSpectrum.countBelow
    simp only [f, sub_neg]
    rfl
  have hf : ∀ φ : Tst n, f φ < 0 ↔ ⟪jT n φ, AT n φ⟫_ℝ < s * ‖jT n φ‖ ^ 2 := by
    intro φ
    simp only [f]
    rw [jacobiForm_eq_inner (by omega), jT_apply, norm_jX_sq, sub_neg, ← jT_apply]
  rw [h1, iSup_finrank_subtype (testSub n) f]
  simp only [hf]
  rw [iSup_finrank_eq_encard (jT n) (AT n) (prodBasis hn) prodEig (inner_prodBasis_AT hn)
    (fun s => finite_prodEig_lt hn s) (happrox_prodBasis hn) s, encard_prodEig_lt]


/-! ### Counting the eigenvalues `≤ 0` -/

lemma ϱ_ge_of (hn : 2 ≤ n) {L : ℝ} (hL : 0 ≤ L) : (n : ℝ) - 1 ≤ JacobiSpectrum.ϱ n L := by
  have h := ϱ_mul_ϱ_sub_one (by omega : 1 ≤ n) hL
  have hh := half_le_ϱ n L
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_pos (sub_pos.2 hlt) (show (0 : ℝ) < n + JacobiSpectrum.ϱ n L - 2 by linarith)]

lemma n_lt_ϱ_of (hn : 2 ≤ n) {L : ℝ} (hL : 2 * (n : ℝ) - 2 < L) : (n : ℝ) < JacobiSpectrum.ϱ n L := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := ϱ_mul_ϱ_sub_one (by omega : 1 ≤ n) (by linarith : 0 ≤ L)
  have hh := half_le_ϱ n L
  by_contra hle
  rw [not_lt] at hle
  nlinarith [mul_nonneg (sub_nonneg.2 hle) (show (0 : ℝ) ≤ n + JacobiSpectrum.ϱ n L - 1 by linarith)]

lemma eig_eq (d m k : ℕ) : JacobiSpectrum.eig n d m k =
    (JacobiSpectrum.ϱ n (JacobiSpectrum.bigΛ n d m) + k) ^ 2 - (n : ℝ) ^ 2 := rfl

/-- The eigenvalues `≤ 0`: `µ_{0,0,0} = 1 − 2n`, `µ_{0,0,1} = µ_{1,1,0} = 0`, all others `> 0`. -/
theorem eig_classify (hn : 2 ≤ n) {d m k : ℕ} (hmd : m ≤ d) (hpar : Even (d - m)) :
    (d = 0 ∧ m = 0 ∧ k = 0 ∧ JacobiSpectrum.eig n d m k < 0) ∨
    ((d = 0 ∧ m = 0 ∧ k = 1 ∨ d = 1 ∧ m = 1 ∧ k = 0) ∧ JacobiSpectrum.eig n d m k = 0) ∨
    0 < JacobiSpectrum.eig n d m k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases Nat.lt_or_ge d 2 with hd | hd
  · rcases Nat.lt_or_ge d 1 with hd1 | hd1
    · -- d = 0
      obtain rfl : d = 0 := by omega
      obtain rfl : m = 0 := by omega
      have hΛ : JacobiSpectrum.bigΛ n 0 0 = 0 := by simp [JacobiSpectrum.bigΛ]
      rw [eig_eq, hΛ, JacobiSpectrum.ϱ_zero n hn]
      rcases Nat.lt_or_ge k 2 with hk | hk
      · rcases Nat.lt_or_ge k 1 with hk1 | hk1
        · obtain rfl : k = 0 := by omega
          left; refine ⟨rfl, rfl, rfl, ?_⟩; push_cast; nlinarith
        · obtain rfl : k = 1 := by omega
          right; left; exact ⟨Or.inl ⟨rfl, rfl, rfl⟩, by push_cast; ring⟩
      · right; right
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
    · -- d = 1, m = 1
      obtain rfl : d = 1 := by omega
      obtain rfl : m = 1 := by
        rcases Nat.lt_or_ge m 1 with h | h
        · obtain rfl : m = 0 := by omega
          exact absurd hpar (by decide)
        · omega
      rw [eig_eq, JacobiSpectrum.ϱ_one_one n hn]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; right; left; exact ⟨Or.inr ⟨rfl, rfl, rfl⟩, by push_cast; ring⟩
      · right; right
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
  · right; right
    have hlow := le_bigΛ (n := n) hmd
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hL : 2 * (n : ℝ) - 2 < JacobiSpectrum.bigΛ n d m := by nlinarith
    have hϱ := n_lt_ϱ_of hn hL
    rw [eig_eq]
    nlinarith

theorem eig_neg_set (hn : 2 ≤ n) :
    {q : ℕ × ℕ × ℕ × ℕ | JacobiSpectrum.IsIndex n q ∧ JacobiSpectrum.eig n q.1 q.2.1 q.2.2.1 < 0} =
      {(0, 0, 0, 0)} := by
  ext ⟨d, m, k, l⟩
  simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq, JacobiSpectrum.IsIndex]
  constructor
  · rintro ⟨⟨hmd, hpar, hl⟩, hs⟩
    rcases eig_classify hn hmd hpar (k := k) with ⟨rfl, rfl, rfl, -⟩ | ⟨-, h0⟩ | hpos
    · have : JacobiSpectrum.mult n 0 0 = 1 := by simp [JacobiSpectrum.mult]
      exact ⟨rfl, rfl, rfl, by omega⟩
    · linarith
    · linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨⟨le_refl 0, ⟨0, rfl⟩, by simp [JacobiSpectrum.mult]⟩, ?_⟩
    rcases eig_classify hn (le_refl 0) ⟨0, rfl⟩ (k := 0) with ⟨-, -, -, h⟩ | ⟨h, -⟩ | h
    · exact h
    · rcases h with h | h <;> omega
    · rw [eig_eq] at h
      have hΛ : JacobiSpectrum.bigΛ n 0 0 = 0 := by simp [JacobiSpectrum.bigΛ]
      rw [hΛ, JacobiSpectrum.ϱ_zero n hn] at h
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h; nlinarith

/-- **Index one**: exactly one negative eigenvalue (`n ≥ 2`). -/
theorem countBelow_zero (hn : 2 ≤ n) : JacobiSpectrum.countBelow n 0 = 1 := by
  rw [countBelow_eq hn, eig_neg_set hn, encard_singleton]


theorem eig_nonpos_set (hn : 2 ≤ n) :
    {q : ℕ × ℕ × ℕ × ℕ | JacobiSpectrum.IsIndex n q ∧ JacobiSpectrum.eig n q.1 q.2.1 q.2.2.1 ≤ 0} =
      insert (0, 0, 0, 0) (insert (0, 0, 1, 0) ((fun l => (1, 1, 0, l)) '' Iio (2 * n))) := by
  have hm00 : JacobiSpectrum.mult n 0 0 = 1 := by simp [JacobiSpectrum.mult]
  have hm11 : JacobiSpectrum.mult n 1 1 = 2 * n := by simp [JacobiSpectrum.mult]
  ext ⟨d, m, k, l⟩
  simp only [mem_ofPred_eq, mem_insert_iff, mem_image, mem_Iio, Prod.mk.injEq,
    JacobiSpectrum.IsIndex]
  constructor
  · rintro ⟨⟨hmd, hpar, hl⟩, hs⟩
    rcases eig_classify hn hmd hpar (k := k) with ⟨rfl, rfl, rfl, -⟩ | ⟨h, -⟩ | hpos
    · left; exact ⟨rfl, rfl, rfl, by omega⟩
    · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · right; left; exact ⟨rfl, rfl, rfl, by omega⟩
      · right; right; exact ⟨l, by omega, rfl, rfl, rfl, rfl⟩
    · linarith
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨l', hl', rfl, rfl, rfl, rfl⟩)
    · refine ⟨⟨le_refl 0, ⟨0, rfl⟩, by omega⟩, ?_⟩
      rcases eig_classify hn (le_refl 0) ⟨0, rfl⟩ (k := 0) with ⟨-, -, -, h⟩ | ⟨-, h⟩ | h
      · exact h.le
      · exact h.le
      · exfalso
        rw [eig_eq] at h
        have hΛ : JacobiSpectrum.bigΛ n 0 0 = 0 := by simp [JacobiSpectrum.bigΛ]
        rw [hΛ, JacobiSpectrum.ϱ_zero n hn] at h
        have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
        push_cast at h; nlinarith
    · refine ⟨⟨le_refl 0, ⟨0, rfl⟩, by omega⟩, ?_⟩
      rw [eig_eq]
      have hΛ : JacobiSpectrum.bigΛ n 0 0 = 0 := by simp [JacobiSpectrum.bigΛ]
      rw [hΛ, JacobiSpectrum.ϱ_zero n hn]
      push_cast; nlinarith
    · refine ⟨⟨le_refl 1, ⟨0, rfl⟩, by omega⟩, ?_⟩
      rw [eig_eq, JacobiSpectrum.ϱ_one_one n hn]
      push_cast; nlinarith

theorem encard_eig_nonpos (hn : 2 ≤ n) :
    {q : ℕ × ℕ × ℕ × ℕ | JacobiSpectrum.IsIndex n q ∧
      JacobiSpectrum.eig n q.1 q.2.1 q.2.2.1 ≤ 0}.encard = 2 * n + 2 := by
  have hinj : Function.Injective fun l : ℕ => ((1 : ℕ), (1 : ℕ), (0 : ℕ), l) := fun a b h => by
    simpa using h
  rw [eig_nonpos_set hn, encard_insert_of_notMem, encard_insert_of_notMem,
    hinj.injOn.encard_image,
    show Iio (2 * n) = ((Finset.range (2 * n) : Finset ℕ) : Set ℕ) by ext; simp,
    encard_coe_eq_coe_finsetCard, Finset.card_range]
  · push_cast; ring
  · simp
  · simp

/-- **Nullity `2n + 1`**: there is `ε > 0` such that for every `0 < δ ≤ ε` there are exactly
`2n + 2` eigenvalues `< δ` (the negative one and the `2n + 1`-dimensional kernel; no eigenvalue
lies in `(0, ε]`). -/
theorem exists_countBelow_pos {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε > 0, ∀ δ ∈ Set.Ioc 0 ε, JacobiSpectrum.countBelow n δ = 2 * n + 2 := by
  set P := {q : ℕ × ℕ × ℕ × ℕ | JacobiSpectrum.IsIndex n q ∧
    JacobiSpectrum.eig n q.1 q.2.1 q.2.2.1 < 1} ∩
    {q | 0 < JacobiSpectrum.eig n q.1 q.2.1 q.2.2.1}
  have hP : P.Finite := (finite_eig_lt hn 1).subset inter_subset_left
  obtain ⟨ε, hε, hε1, hεP⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ q ∈ P, ε ≤ JacobiSpectrum.eig n q.1 q.2.1 q.2.2.1 := by
    rcases P.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, le_refl _, by simp [h]⟩
    · obtain ⟨a, ha, hmin⟩ := exists_min_image P (fun q => JacobiSpectrum.eig n q.1 q.2.1 q.2.2.1) hP h
      exact ⟨min 1 (JacobiSpectrum.eig n a.1 a.2.1 a.2.2.1), lt_min one_pos ha.2, min_le_left _ _,
        fun q hq => (min_le_right _ _).trans (hmin q hq)⟩
  refine ⟨ε, hε, fun δ hδ => ?_⟩
  rw [countBelow_eq hn, ← encard_eig_nonpos hn]
  congr 1
  ext q
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hq, hs⟩
    refine ⟨hq, ?_⟩
    by_contra hpos
    rw [not_le] at hpos
    have := hεP q ⟨⟨hq, hs.trans_le (hδ.2.trans hε1)⟩, hpos⟩
    linarith [hδ.2]
  · rintro ⟨hq, hs⟩
    exact ⟨hq, hs.trans_lt hδ.1⟩


lemma choose_lt_choose_aux {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) :
    Nat.choose (n + a - 2) (a - 1) < Nat.choose (n + a - 1) a := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  rw [show k + 2 + (j + 1) - 2 = k + j + 1 by omega, show k + 2 + (j + 1) - 1 = (k + j + 1) + 1 by omega,
    show j + 1 - 1 = j by omega, Nat.choose_succ_succ]
  exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))

-- `hev` is not needed for the proof (the inequality holds for all `m ≤ d`); it is kept so that the
-- hypotheses are those of `JacobiSpectrum.IsIndex`.
set_option linter.unusedVariables false in
/-- **Every value of the spectrum formula is attained**: `M_{d,m} ≥ 1` for `m ≤ d`, `d − m` even
(`n ≥ 2`). -/
theorem mult_pos {n d m : ℕ} (hn : 2 ≤ n) (hmd : m ≤ d) (hev : Even (d - m)) :
    0 < JacobiSpectrum.mult n d m := by
  unfold JacobiSpectrum.mult
  simp only
  set a := (d + m) / 2
  set b := (d - m) / 2
  refine Nat.mul_pos (by split_ifs <;> norm_num) (Nat.sub_pos_of_lt ?_)
  split_ifs with h
  · exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  · push Not at h
    exact Nat.mul_lt_mul'' (choose_lt_choose_aux hn (by omega)) (choose_lt_choose_aux hn (by omega))

end PansuC2.Spectrum
