/-
T7 of `PLAN.md`: **the eigenfunctions of the eigenvalue `0`** (CKL-JS §6).

* the indices: `kerIdx : Option (Fin (2n)) → AngIndex n × ℕ`, `none ↦ ((0,0,0), 1)`,
  `some ℓ ↦ ((1,1,ℓ), 0)`; `prodEig_kerIdx` (`µ = 0` there) and `exists_kerIdx_of_prodEig_eq_zero`
  (and nowhere else, `eig_classify`);
* the angular factors: `angY` at `(0,0,0)` is a nonzero constant (`angY_q000`, `angY_q000_ne`); at
  `(1,1,ℓ)` it is `ζ ↦ Re⟨u_ℓ, ζ⟩` (`angY_q11`), and every `ζ ↦ Re⟨v, ζ⟩` is a combination of these
  on the sphere (`exists_angY_q11_comb`, a dimension count: `2n` orthonormal real-linear functions);
* the radial factors: `f_{(0,0,0),1} = c₁ tan u`, `f_{(1,1,ℓ),0} = c₀` (`radFun_tan`, `radFun_const`;
  `ϱ_{0,0} = n − 1`, `ϱ_{1,1} = n`, `P_0 = 1`, `P_1 = X`).
-/
module

public import PansuC2.Spectrum.JacobiApprox
public import PansuC2.Spectrum.Main
public import PansuC2.Spectrum.Product
public import PansuC2.Spectrum.SurfaceSanity

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace PansuC2.Spectrum

/-! ### Polynomials of bidegree `(1, 0)`, `(0, 1)`, `(0, 0)` -/

section Poly

open PansuC2.CR

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

lemma ev_Hb_one_zero {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V 1 0) :
    ∃ v : V, ∀ x, ev F x = inner ℂ v x := by
  refine Hb_induction (P := fun F => ∃ v : V, ∀ x, ev F x = inner ℂ v x) ?_ ?_ ?_ ?_ F hF
  · exact ⟨0, fun x => by simp [ev]⟩
  · rintro F G ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v + w, fun x => by simp [ev_add, hv, hw]⟩
  · rintro c F ⟨v, hv⟩
    exact ⟨(starRingEnd ℂ c) • v, fun x => by simp [ev_smul, hv, mul_comm]⟩
  · intro d hd
    obtain ⟨p, q, s, t, hw, he⟩ := ev_monomial_eq_mono (V := V) d
    rw [hd, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨cb V (s 0), fun x => by rw [he]; simp [mono]⟩

lemma ev_Hb_zero_one {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V 0 1) :
    ∃ w : V, ∀ x, ev F x = conj (inner ℂ w x) := by
  refine Hb_induction (P := fun F => ∃ w : V, ∀ x, ev F x = conj (inner ℂ w x)) ?_ ?_ ?_ ?_ F hF
  · exact ⟨0, fun x => by simp [ev]⟩
  · rintro F G ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v + w, fun x => by simp [ev_add, hv, hw]⟩
  · rintro c F ⟨w, hw⟩
    exact ⟨c • w, fun x => by simp [ev_smul, hw, mul_comm]⟩
  · intro d hd
    obtain ⟨p, q, s, t, hw, he⟩ := ev_monomial_eq_mono (V := V) d
    rw [hd, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨cb V (t 0), fun x => by rw [he]; simp [mono]⟩

lemma ev_Hb_zero_zero {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V 0 0) :
    ∃ c : ℂ, ∀ x, ev F x = c := by
  refine Hb_induction (P := fun F => ∃ c : ℂ, ∀ x, ev F x = c) ?_ ?_ ?_ ?_ F hF
  · exact ⟨0, fun x => by simp [ev]⟩
  · rintro F G ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun x => by simp [ev_add, ha, hb]⟩
  · rintro c F ⟨a, ha⟩
    exact ⟨c * a, fun x => by simp [ev_smul, ha]⟩
  · intro d hd
    obtain ⟨p, q, s, t, hw, he⟩ := ev_monomial_eq_mono (V := V) d
    rw [hd, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨1, fun x => by rw [he]; simp [mono]⟩

/-- A polynomial of degree one and frequency `±1` has real part `Re⟨u, x⟩`. -/
lemma re_ev_Hs_one_zero {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hs V 1 0) :
    ∃ u : V, ∀ x, (ev F x).re = (inner ℂ u x).re := by
  obtain ⟨F₁, h₁, F₂, h₂, rfl⟩ := Submodule.mem_sup.1 hF
  obtain ⟨v, hv⟩ := ev_Hb_one_zero h₁
  obtain ⟨w, hw⟩ := ev_Hb_zero_one h₂
  refine ⟨v + w, fun x => ?_⟩
  simp only [ev_add, hv, hw, inner_add_left, Complex.add_re, Complex.conj_re]

lemma ev_Hs_zero_zero {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hs V 0 0) :
    ∃ c : ℂ, ∀ x, ev F x = c := by
  obtain ⟨F₁, h₁, F₂, h₂, rfl⟩ := Submodule.mem_sup.1 hF
  obtain ⟨a, ha⟩ := ev_Hb_zero_zero h₁
  obtain ⟨b, hb⟩ := ev_Hb_zero_zero h₂
  exact ⟨a + b, fun x => by simp [ev_add, ha, hb]⟩

end Poly

variable {n : ℕ}

/-! ### The kernel indices -/

/-- `(d, m, ℓ) = (0, 0, 0)`. -/
def q000 (n : ℕ) : AngIndex n := ⟨(0, 0, 0), le_rfl, ⟨0, rfl⟩, by simp [JacobiSpectrum.mult]⟩

lemma mult_one_one (n : ℕ) : JacobiSpectrum.mult n 1 1 = 2 * n := by simp [JacobiSpectrum.mult]

/-- `(d, m, ℓ) = (1, 1, ℓ)`, `ℓ < 2n = M_{1,1}`. -/
def q11 (ℓ : Fin (2 * n)) : AngIndex n :=
  ⟨(1, 1, ℓ), le_rfl, ⟨0, rfl⟩, by rw [mult_one_one]; exact ℓ.2⟩

lemma q11_injective : Function.Injective (q11 (n := n)) := by
  intro ℓ ℓ' h
  have := congrArg (fun q : AngIndex n => q.1.2.2) h
  exact Fin.ext this

/-- The indices of the eigenvalue `0`: `((0,0,0), 1)` and `((1,1,ℓ), 0)`. -/
def kerIdx : Option (Fin (2 * n)) → AngIndex n × ℕ
  | none => (q000 n, 1)
  | some ℓ => (q11 ℓ, 0)

lemma kerIdx_injective : Function.Injective (kerIdx (n := n)) := by
  rintro (_ | ℓ) (_ | ℓ') h
  · rfl
  · simp [kerIdx] at h
  · simp [kerIdx] at h
  · simp only [kerIdx, Prod.mk.injEq, and_true] at h
    rw [q11_injective h]

lemma ϱq_q000 (hn : 2 ≤ n) : ϱq (q000 n) = n - 1 := by
  have hΛ : JacobiSpectrum.bigΛ n 0 0 = 0 := by simp [JacobiSpectrum.bigΛ]
  simp only [ϱq, q000]
  rw [hΛ, JacobiSpectrum.ϱ_zero n hn]

lemma ϱq_q11 (hn : 2 ≤ n) (ℓ : Fin (2 * n)) : ϱq (q11 ℓ) = n := by
  simp only [ϱq, q11]
  exact JacobiSpectrum.ϱ_one_one n hn

lemma prodEig_kerIdx (hn : 2 ≤ n) (r : Option (Fin (2 * n))) : prodEig (kerIdx r) = 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases r with _ | ℓ
  · simp only [kerIdx, prodEig_eq, ϱq_q000 hn]; push_cast; ring
  · simp only [kerIdx, prodEig_eq, ϱq_q11 hn]; push_cast; ring

lemma exists_kerIdx_of_prodEig_eq_zero (hn : 2 ≤ n) {i : AngIndex n × ℕ} (hi : prodEig i = 0) :
    ∃ r, kerIdx r = i := by
  obtain ⟨⟨⟨d, m, ℓ⟩, hmd, hpar, hℓ⟩, k⟩ := i
  have hc := eig_classify hn (k := k) hmd hpar
  simp only [prodEig] at hi
  rcases hc with ⟨-, -, -, hlt⟩ | ⟨h, -⟩ | hpos
  · exact absurd hi hlt.ne
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have : ℓ = 0 := by simp [JacobiSpectrum.mult] at hℓ; omega
      subst this
      exact ⟨none, rfl⟩
    · rw [mult_one_one] at hℓ
      exact ⟨some ⟨ℓ, hℓ⟩, rfl⟩
  · exact absurd hi hpos.ne'

/-! ### The radial factors -/

lemma radFun_tan (hn : 2 ≤ n) (u : ℝ) :
    radFun n (ϱq (q000 n)) 1 u = gegConst ((n : ℝ) - 1) 1 * tan u := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [ϱq_q000 hn, radFun, gegPoly_one (by linarith), Polynomial.eval_X,
    show (n : ℝ) - 1 - n = -1 by ring, Real.rpow_neg_one, Real.tan_eq_sin_div_cos]
  ring

lemma radFun_const (hn : 2 ≤ n) (ℓ : Fin (2 * n)) (u : ℝ) :
    radFun n (ϱq (q11 ℓ)) 0 u = gegConst (n : ℝ) 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [ϱq_q11 hn, radFun, gegPoly_zero (by linarith), Polynomial.eval_one, sub_self,
    Real.rpow_zero]
  ring

/-! ### The angular factors -/

lemma angY_q000 : ∃ κ : ℝ, ∀ x, angY (q000 n) x = κ := by
  obtain ⟨F, hF, he⟩ := angY_eq (q000 n)
  rw [angIdxEquiv_symm_a, angIdxEquiv_symm_b] at hF
  obtain ⟨c, hc⟩ := ev_Hs_zero_zero (by simpa [q000] using hF)
  exact ⟨c.re, fun x => by rw [he]; simp only [hc]⟩

lemma angY_q11 (ℓ : Fin (2 * n)) : ∃ u : JacobiSpectrum.V n, ∀ x,
    angY (q11 ℓ) x = (inner ℂ u x).re := by
  obtain ⟨F, hF, he⟩ := angY_eq (q11 ℓ)
  rw [angIdxEquiv_symm_a, angIdxEquiv_symm_b] at hF
  obtain ⟨u, hu⟩ := re_ev_Hs_one_zero (by simpa [q11] using hF)
  exact ⟨u, fun x => by rw [he]; exact hu x⟩

lemma angBasis_ne_zero (hn : 1 ≤ n) (q : AngIndex n) : angBasis hn q ≠ 0 := by
  intro h
  have := (angBasis hn).orthonormal.1 q
  rw [h, norm_zero] at this
  exact zero_ne_one this

lemma angY_q000_ne (hn : 2 ≤ n) {κ : ℝ} (hκ : ∀ x, angY (q000 n) x = κ) : κ ≠ 0 := by
  rintro rfl
  apply angBasis_ne_zero (by omega : 1 ≤ n) (q000 n)
  refine Lp.ext ?_
  filter_upwards [angBasis_ae (by omega) (q000 n), Lp.coeFn_zero ℝ 2 (JacobiSpectrum.sphereMeasure n)]
    with ζ h1 h2
  rw [h1, h2]
  simp [hκ]

/-- **The linear functions are combinations of the `(1,1)` harmonics** on the sphere. -/
lemma exists_angY_q11_comb (hn : 2 ≤ n) (v : JacobiSpectrum.V n) :
    ∃ α : Fin (2 * n) → ℝ, ∀ ζ : JacobiSpectrum.Sph n,
      ∑ ℓ, α ℓ * angY (q11 ℓ) (ζ : JacobiSpectrum.V n) = (inner ℂ v (ζ : JacobiSpectrum.V n)).re := by
  choose u hu using fun ℓ : Fin (2 * n) => angY_q11 (n := n) ℓ
  have hre : ∀ (a : Fin (2 * n) → ℝ) (x : JacobiSpectrum.V n),
      (inner ℂ (∑ ℓ, a ℓ • u ℓ) x).re = ∑ ℓ, a ℓ * angY (q11 ℓ) x := by
    intro a x
    rw [sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, hu]
    simp
  -- linear independence of `u` from the orthonormality of the `(1,1)` harmonics
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha ℓ
    have hn1 : 1 ≤ n := by omega
    have hY : ∀ k, Integrable (fun ζ : JacobiSpectrum.Sph n => angY (q11 k) (ζ : JacobiSpectrum.V n))
        (JacobiSpectrum.sphereMeasure n) := by
      intro k
      obtain ⟨C, -, hC⟩ := exists_bound_angY (q11 k)
      exact Integrable.of_bound ((contDiff_angY (q11 k)).continuous.comp
        continuous_subtype_val).aestronglyMeasurable C (Eventually.of_forall fun ζ => hC ζ)
    have hinner : ∀ k, ⟪angBasis hn1 (q11 ℓ), angBasis hn1 (q11 k)⟫_ℝ =
        ∫ ζ, angY (q11 ℓ) (ζ : JacobiSpectrum.V n) * angY (q11 k) (ζ : JacobiSpectrum.V n) ∂JacobiSpectrum.sphereMeasure n := by
      intro k
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [angBasis_ae hn1 (q11 ℓ), angBasis_ae hn1 (q11 k)] with ζ h1 h2
      rw [h1, h2, real_inner_apply]
      simp [mul_comm]
    have hzero : ∀ ζ : JacobiSpectrum.Sph n, ∑ k, a k * angY (q11 k) (ζ : JacobiSpectrum.V n) = 0 := by
      intro ζ
      rw [← hre, ha, inner_zero_left, Complex.zero_re]
    calc a ℓ = ∑ k, a k * ⟪angBasis hn1 (q11 ℓ), angBasis hn1 (q11 k)⟫_ℝ := by
          rw [Finset.sum_eq_single ℓ]
          · rw [real_inner_self_eq_norm_sq, (angBasis hn1).orthonormal.1, one_pow, mul_one]
          · intro k _ hk
            rw [orthonormal_iff_ite.1 (angBasis hn1).orthonormal (q11 ℓ) (q11 k)]
            split_ifs with h
            · exact absurd (q11_injective h).symm hk
            · rw [mul_zero]
          · simp
      _ = ∫ ζ, angY (q11 ℓ) (ζ : JacobiSpectrum.V n) * ∑ k, a k * angY (q11 k) (ζ : JacobiSpectrum.V n) ∂JacobiSpectrum.sphereMeasure n := by
          simp only [hinner, Finset.mul_sum]
          rw [integral_finsetSum _ fun k _ => ?_]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [← integral_const_mul]
            congr 1; funext ζ; ring
          · obtain ⟨C, -, hC⟩ := exists_bound_angY (q11 ℓ)
            obtain ⟨D, -, hD⟩ := exists_bound_angY (q11 k)
            refine Integrable.of_bound (C := C * (|a k| * D)) ((((contDiff_angY (q11 ℓ)).continuous.comp
              continuous_subtype_val).mul (continuous_const.mul ((contDiff_angY (q11 k)).continuous.comp
                continuous_subtype_val))).aestronglyMeasurable) (Eventually.of_forall fun ζ => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (hC ζ) (mul_le_mul_of_nonneg_left (hD ζ) (abs_nonneg _))
              (by positivity) ((abs_nonneg _).trans (hC ζ))
      _ = 0 := by simp [hzero]
  have hcard : Fintype.card (Fin (2 * n)) = Module.finrank ℝ (JacobiSpectrum.V n) := by
    rw [Fintype.card_fin, finrank_real_of_complex, finrank_euclideanSpace_fin]
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  have hv : v ∈ Submodule.span ℝ (Set.range u) := by rw [hspan]; trivial
  obtain ⟨α, hα⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hv
  exact ⟨α, fun ζ => by rw [← hre, hα]⟩

end PansuC2.Spectrum
