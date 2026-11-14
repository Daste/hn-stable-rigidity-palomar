/-
T6 step S2 of `PLAN.md`, part 2: **the angular pieces in `L²(S^{2n−1}; ℂ)`**.

For `b ≤ a` let `G a b ⊆ L²(S)` (`Gsp`) be the restrictions of the polynomials of bidegrees `(a, b)`
and `(b, a)` (`Hs V a b`: degree `d = a + b`, Hopf frequency `±m`, `m = a − b`), and
`C a b = G a b ⊖ G (a−1) (b−1)` (`Cpc`; `G (a−1) (b−1) ≤ G a b` by `|z|² = 1` on `S`).

* `finrank_Gsp`: restriction is injective on `Hs a b` (homogeneity), so
  `dim G a b = dim Hs a b`; `finrank_Cpc`: `dim C a b = dim G a b − dim G (a−1) (b−1)`.
* `inner_Cpc_W`: `C a b ⊥ W D` for `D < a + b` (`W D`: restrictions of degree `≤ D`, `CRSpectral`):
  monomials of another frequency are orthogonal (the Hopf field `T` is skew, `T² = −(p−q)²`,
  `inner_sres_eq_zero_of_rot2`), and those of frequency `±m` lie in `G (a−1) (b−1)` after
  multiplication by a power of `|z|²` (parity: `p + q ≡ m mod 2`).
* `Aop_eq_of_mem_Cpc`: on `C a b`, `−Δ_b = λ_{a,b} = Λ_{d,m}` pointwise on `S`
  (`Aop g − λ g ∈ W (d−1)` and is orthogonal to `W (d−1)` by the symmetry of `Aop`).
* `inner_Cpc_Cpc`: the pieces are mutually orthogonal; `Ctot_dense`: they span a dense subspace
  (Stone–Weierstrass, as in `CRPoincare`).
-/
module

public import PansuC2.Spectrum.AngularPoly
public import PansuC2.T2.CRPoincare
public import PansuC2.T2.CRSpectral

@[expose] public section

open Set Function Metric MeasureTheory Measure Filter Topology Complex
open scoped RealInnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace PansuC2.Spectrum

open PansuC2.Sphere PansuC2.CR

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

instance (a b : ℕ) : FiniteDimensional ℂ (Hs V a b) := by
  unfold Hs; infer_instance

lemma Hb_le_Hs_left (a b : ℕ) : Hb V a b ≤ Hs V a b := le_sup_left
lemma Hb_le_Hs_right (a b : ℕ) : Hb V b a ≤ Hs V a b := le_sup_right

theorem ev_smul_apply_Hs {a b : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hs V a b) (r : ℝ)
    (x : V) : ev F (r • x) = (r : ℂ) ^ (a + b) * ev F x := by
  rw [Hs, Submodule.mem_sup] at hF
  obtain ⟨F₁, h₁, F₂, h₂, rfl⟩ := hF
  rw [ev_add]
  simp only
  rw [ev_smul_apply h₁, ev_smul_apply h₂, add_comm b a]
  ring

omit [FiniteDimensional ℂ V] in
lemma exists_unit [Nontrivial V] : ∃ u : V, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- `F ↦ [ev F |_S] ∈ L²(S)`. -/
def evS : MvPolynomial (Var V) ℂ →ₗ[ℂ] L2S μ where
  toFun F := sres μ (ev F)
  map_add' F G := by
    rw [ev_add, sres_add μ (contDiff_ev F).continuous (contDiff_ev G).continuous]
  map_smul' c F := by
    rw [ev_smul, sres_smul μ c (contDiff_ev F).continuous]
    rfl

lemma evS_apply (F : MvPolynomial (Var V) ℂ) : evS μ F = sres μ (ev F) := rfl

/-- `G a b`: restrictions of `Hs a b` (degree `a + b`, frequency `±(a − b)`). -/
def Gsp (a b : ℕ) : Submodule ℂ (L2S μ) := (Hs V a b).map (evS μ)

/-- The previous space `G (a−1) (b−1)` (`⊥` if `b = 0`). -/
def Gprev : ℕ → ℕ → Submodule ℂ (L2S μ)
  | _, 0 => ⊥
  | a, b + 1 => Gsp μ (a - 1) b

/-- The angular piece `C a b = G a b ⊖ G (a−1) (b−1)`. -/
def Cpc (a b : ℕ) : Submodule ℂ (L2S μ) := Gsp μ a b ⊓ (Gprev μ a b)ᗮ

instance (a b : ℕ) : FiniteDimensional ℂ (Gsp μ a b) := by
  unfold Gsp; infer_instance

instance (a b : ℕ) : FiniteDimensional ℂ (Gprev μ a b) := by
  rcases b with _ | b
  · rw [Gprev]; infer_instance
  · rw [Gprev]; infer_instance

instance (a b : ℕ) : FiniteDimensional ℂ (Cpc μ a b) := by
  unfold Cpc; exact Submodule.finiteDimensional_inf_left _ _

/-- A continuous function whose restriction is `0` in `L²(S)` vanishes on `S`. -/
theorem eq_zero_of_sres_eq_zero {f : V → ℂ} (hf : Continuous f) (h : sres μ f = 0) {x : V}
    (hx : ‖x‖ = 1) : f x = 0 := by
  rw [sres_of_continuous μ hf] at h
  have h' := ContinuousMap.toLp_injective (p := 2) μ.toSphere (𝕜 := ℂ)
    (h.trans (map_zero _).symm)
  have := congrArg (fun g : C(sphere (0 : V) 1, ℂ) => g ⟨x, by simpa using hx⟩) h'
  simpa using this

/-- Restriction is injective on `Hs a b` (homogeneity). -/
theorem evS_injOn [Nontrivial V] {a b : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hs V a b) (h : evS μ F = 0) :
    F = 0 := by
  have hS : ∀ x : V, ‖x‖ = 1 → ev F x = 0 := fun x hx =>
    eq_zero_of_sres_eq_zero μ (contDiff_ev F).continuous h hx
  refine ev_eq_zero fun x => ?_
  by_cases hx : x = 0
  · obtain ⟨u, hu⟩ := exists_unit (V := V)
    have := ev_smul_apply_Hs hF 0 u
    rw [zero_smul, hS u hu, mul_zero] at this
    rw [hx, this]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [e, ev_smul_apply_Hs hF, hS _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]),
      mul_zero]

theorem finrank_Gsp [Nontrivial V] (a b : ℕ) : Module.finrank ℂ (Gsp μ a b) = Module.finrank ℂ (Hs V a b) := by
  have hinj : Function.Injective ((evS μ).domRestrict (Hs V a b)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro F hF
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hF
    exact (Submodule.mem_bot ℂ).2 (Subtype.ext (evS_injOn μ F.2 hF))
  rw [Gsp, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj hinj

/-- `G (a−1) (b−1) ≤ G a b` (multiply by `|z|² = 1` on `S`). -/
theorem Gprev_le {a b : ℕ} (hba : b ≤ a) : Gprev μ a b ≤ Gsp μ a b := by
  rcases b with _ | b
  · rw [Gprev]; exact bot_le
  rw [Gprev]
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨F * normQ V ^ 1, ?_, ?_⟩
  · simp only [SetLike.mem_coe] at hF ⊢
    rw [Hs, Submodule.mem_sup] at hF ⊢
    obtain ⟨F₁, h₁, F₂, h₂, rfl⟩ := hF
    refine ⟨F₁ * normQ V ^ 1, ?_, F₂ * normQ V ^ 1, ?_, by ring⟩
    · have := mul_normQ_pow_mem h₁ 1
      rwa [Nat.sub_add_cancel (by omega)] at this
    · have := mul_normQ_pow_mem h₂ 1
      rwa [Nat.sub_add_cancel (by omega)] at this
  · simp only [evS_apply]
    exact sres_congr μ (contDiff_ev _).continuous (contDiff_ev _).continuous
      fun x hx => ev_mul_normQ_pow F 1 hx

theorem finrank_Cpc {a b : ℕ} (hba : b ≤ a) :
    Module.finrank ℂ (Cpc μ a b) + Module.finrank ℂ (Gprev μ a b) =
      Module.finrank ℂ (Gsp μ a b) := by
  have := Submodule.finrank_add_inf_finrank_orthogonal (Gprev_le μ hba)
  rw [Cpc, inf_comm, ← this, add_comm]


/-! ### Orthogonality -/

/-- `T²` is symmetric: `∫_S conj(T² f) g = ∫_S conj(f) T² g`. -/
theorem integral_rot2_symm [Nontrivial V] {f g : V → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) :
    ∫ x : sphere (0 : V) 1, star (rot Jr (rot Jr f) x) * g x ∂μ.toSphere =
      ∫ x : sphere (0 : V) 1, star (f x) * rot Jr (rot Jr g) x ∂μ.toSphere := by
  have h1 := integral_star_rot_mul_rot μ (hf.of_le (by norm_num)) hg isSkew_Jr
  have h2 := integral_star_rot_mul_rot μ (hg.of_le (by norm_num)) hf isSkew_Jr
  have e1 : ∫ x : sphere (0 : V) 1, star (rot Jr (rot Jr f) x) * g x ∂μ.toSphere =
      conj (∫ x : sphere (0 : V) 1, star (g x) * rot Jr (rot Jr f) x ∂μ.toSphere) := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  have e2 : conj (∫ x : sphere (0 : V) 1, star (rot Jr g x) * rot Jr f x ∂μ.toSphere) =
      ∫ x : sphere (0 : V) 1, star (rot Jr f x) * rot Jr g x ∂μ.toSphere := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  rw [e1, show ∫ x : sphere (0 : V) 1, star (g x) * rot Jr (rot Jr f) x ∂μ.toSphere =
      -∫ x : sphere (0 : V) 1, star (rot Jr g x) * rot Jr f x ∂μ.toSphere by rw [h2, neg_neg],
    map_neg, e2, h1, neg_neg]

/-- Eigenfunctions of `T²` for different (real) eigenvalues are orthogonal. -/
theorem inner_sres_eq_zero_of_rot2 [Nontrivial V] {f g : V → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {α β : ℝ} (hα : ∀ x, rot Jr (rot Jr f) x = α * f x)
    (hβ : ∀ x, rot Jr (rot Jr g) x = β * g x) (hne : α ≠ β) :
    inner ℂ (sres μ f) (sres μ g) = 0 := by
  have h := integral_rot2_symm μ (hf.of_le (by simp)) (hg.of_le (by simp))
  have hA : ∫ x : sphere (0 : V) 1, star (rot Jr (rot Jr f) x) * g x ∂μ.toSphere =
      (α : ℂ) * ∫ x : sphere (0 : V) 1, star (f x) * g x ∂μ.toSphere := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hα, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have hB : ∫ x : sphere (0 : V) 1, star (f x) * rot Jr (rot Jr g) x ∂μ.toSphere =
      (β : ℂ) * ∫ x : sphere (0 : V) 1, star (f x) * g x ∂μ.toSphere := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hβ]
    ring
  rw [hA, hB] at h
  rw [inner_sres μ hf.continuous hg.continuous]
  have hne' : (α : ℂ) ≠ β := by exact_mod_cast hne
  have := sub_eq_zero.2 h
  rw [← sub_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne')

omit [MeasurableSpace V] [BorelSpace V] in
theorem rot2_ev_Hs {a b : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hs V a b) (x : V) :
    rot Jr (rot Jr (ev F)) x = ((-(((a : ℝ) - b) ^ 2) : ℝ) : ℂ) * ev F x := by
  rw [Hs, Submodule.mem_sup] at hF
  obtain ⟨F₁, h₁, F₂, h₂, rfl⟩ := hF
  rw [ev_add, rot_rot_add Jr ((contDiff_ev F₁).of_le (by simp)) ((contDiff_ev F₂).of_le (by simp)),
    rot_Jr_rot_Jr_ev h₁, rot_Jr_rot_Jr_ev h₂]
  push_cast; ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem rot2_ev_Hb {p q : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V p q) (x : V) :
    rot Jr (rot Jr (ev F)) x = ((-(((p : ℝ) - q) ^ 2) : ℝ) : ℂ) * ev F x := by
  rw [rot_Jr_rot_Jr_ev hF]; push_cast; ring

lemma mem_Gsp {a b : ℕ} {w : L2S μ} (hw : w ∈ Gsp μ a b) :
    ∃ F ∈ Hs V a b, w = sres μ (ev F) := by
  obtain ⟨F, hF, rfl⟩ := hw
  exact ⟨F, hF, rfl⟩

/-- **`C a b ⊥ W D` for `D < a + b`**. -/
theorem inner_Cpc_W [Nontrivial V] {a b : ℕ} (hba : b ≤ a) {w : L2S μ} (hw : w ∈ Cpc μ a b)
    {D : ℕ} (hD : D + 1 ≤ a + b) {v : L2S μ} (hv : v ∈ W μ D) : inner ℂ w v = 0 := by
  obtain ⟨F, hF, rfl⟩ := mem_Gsp μ hw.1
  have hperp := hw.2
  suffices h : W μ D ≤ (ℂ ∙ sres μ (ev F))ᗮ from
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h hv)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, ⟨p, q, s, t, hpq, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, mono_eq_ev]
  set M : MvPolynomial (Var V) ℂ :=
    (∏ i, MvPolynomial.X (Sum.inl (s i))) * ∏ i, MvPolynomial.X (Sum.inr (t i)) with hMdef
  have hM : M ∈ Hb V p q := prodX_mem_Hb s t
  by_cases hfreq : ((a : ℝ) - b) ^ 2 = ((p : ℝ) - q) ^ 2
  · -- same frequency: `mono` lies in the previous space
    have hpq' : ((p : ℤ) - q) = a - b ∨ ((p : ℤ) - q) = -(a - b) := by
      have : (((p : ℤ) - q : ℤ) : ℝ) ^ 2 = (((a : ℤ) - b : ℤ) : ℝ) ^ 2 := by
        push_cast; linarith
      have h2 : ((p : ℤ) - q) ^ 2 = (a - b) ^ 2 := by exact_mod_cast this
      exact sq_eq_sq_iff_eq_or_eq_neg.1 h2
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    set k := (a + b - 1 - (p + q)) / 2 with hk
    have hmem : M * normQ V ^ k ∈ Hs V (a - 1) b := by
      rcases hpq' with h | h
      · have := mul_normQ_pow_mem hM k
        rw [show p + k = a - 1 by omega, show q + k = b by omega] at this
        exact Hb_le_Hs_left _ _ this
      · have := mul_normQ_pow_mem hM k
        rw [show p + k = b by omega, show q + k = a - 1 by omega] at this
        exact Hb_le_Hs_right _ _ this
    have hprev : sres μ (ev M) ∈ Gprev μ a (b + 1) := by
      show sres μ (ev M) ∈ Gsp μ (a - 1) b
      refine ⟨M * normQ V ^ k, hmem, ?_⟩
      simp only [evS_apply]
      exact sres_congr μ (contDiff_ev _).continuous (contDiff_ev _).continuous
        fun x hx => ev_mul_normQ_pow M k hx
    rw [← inner_conj_symm, Submodule.inner_right_of_mem_orthogonal hprev hperp, map_zero]
  · exact inner_sres_eq_zero_of_rot2 μ (contDiff_ev F) (contDiff_ev M) (rot2_ev_Hs hF)
      (rot2_ev_Hb hM) (by intro h; apply hfreq; linarith)


/-! ### The eigenvalue on `C a b` -/

omit [MeasurableSpace V] [BorelSpace V] in
lemma lam_comm (a b : ℕ) : lam V a b = lam V b a := by
  rw [lam_eq, lam_eq]; ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem ev_mem_Poly_Hs {a b : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hs V a b) :
    ev F ∈ Poly V (a + b) := by
  rw [Hs, Submodule.mem_sup] at hF
  obtain ⟨F₁, h₁, F₂, h₂, rfl⟩ := hF
  rw [ev_add]
  exact (Poly V _).add_mem (ev_mem_Poly h₁) (by rw [add_comm a b]; exact ev_mem_Poly h₂)

omit [MeasurableSpace V] [BorelSpace V] in
theorem Aop_ev_Hs {a b : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hs V a b) :
    ∃ h ∈ Poly V (a + b - 1), (a + b = 0 → h = 0) ∧ ∀ x, Aop (ev F) x =
      (lam V a b : ℂ) * ev F x - ((‖x‖ ^ 2 : ℝ) : ℂ) * h x := by
  rw [Hs, Submodule.mem_sup] at hF
  obtain ⟨F₁, h₁, F₂, h₂, rfl⟩ := hF
  obtain ⟨g₁, hg₁, z₁, e₁⟩ := Aop_ev h₁
  obtain ⟨g₂, hg₂, z₂, e₂⟩ := Aop_ev h₂
  refine ⟨g₁ + g₂, (Poly V _).add_mem hg₁ (by rw [add_comm a b]; exact hg₂),
    fun h0 => by rw [z₁ h0, z₂ (by omega), add_zero], fun x => ?_⟩
  rw [ev_add, Aop_add ((contDiff_ev F₁).of_le (by simp)) ((contDiff_ev F₂).of_le (by simp)),
    e₁, e₂, lam_comm b a]
  simp only [Pi.add_apply]; ring

/-- **`−Δ_b = Λ_{a+b, a−b}` on `C a b`**, pointwise on the sphere. -/
theorem Aop_eq_of_mem_Cpc [Nontrivial V] {a b : ℕ} (hba : b ≤ a) {F : MvPolynomial (Var V) ℂ}
    (hF : F ∈ Hs V a b) (hw : sres μ (ev F) ∈ Cpc μ a b) {x : V} (hx : ‖x‖ = 1) :
    Aop (ev F) x = (lam V a b : ℂ) * ev F x := by
  obtain ⟨h, hm, hz, e⟩ := Aop_ev_Hs hF
  rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
  · rw [e x, hz h0]; simp
  have hcA := (contDiff_Aop (contDiff_ev F)).continuous
  have hcF := (contDiff_ev F).continuous
  have hch := (contDiff_of_mem_Poly hm).continuous
  set u := sres μ (fun y => Aop (ev F) y - (lam V a b : ℂ) * ev F y) with hu
  have hu1 : u = sres μ (fun y => -h y) := by
    refine sres_congr μ (hcA.sub (continuous_const.mul hcF)) hch.neg fun y hy => ?_
    rw [e y, hy]; simp
  have huW : u ∈ W μ (a + b - 1) := by
    rw [hu1]; exact sres_mem_W μ ((Poly V _).neg_mem hm)
  have hperp : ∀ v ∈ W μ (a + b - 1), inner ℂ u v = 0 := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := exists_of_mem_W μ hv
    have hFP := ev_mem_Poly_Hs hF
    have hgP : g ∈ Poly V (a + b) := Poly_mono (by omega) hg
    rw [hu, ← sres_sub_smul μ hcA hcF, inner_sub_left, inner_smul_left,
      inner_sres_Aop μ hFP hgP]
    obtain ⟨g', hg', hAg⟩ := Aop_mem_Poly hg
    rw [sres_congr μ (contDiff_Aop_of_mem hg).continuous (contDiff_of_mem_Poly hg').continuous hAg,
      inner_Cpc_W μ hba hw (by omega) (sres_mem_W μ hg'),
      inner_Cpc_W μ hba hw (by omega) (sres_mem_W μ hg), mul_zero, sub_zero]
  have hu0 : u = 0 := inner_self_eq_zero.1 (hperp u huW)
  have := eq_zero_of_sres_eq_zero μ (hcA.sub (continuous_const.mul hcF)) hu0 hx
  exact sub_eq_zero.1 this

/-! ### Mutual orthogonality and completeness -/

lemma ev_mem_Poly_of_Gsp {a b : ℕ} {w : L2S μ} (hw : w ∈ Gsp μ a b) : w ∈ W μ (a + b) := by
  obtain ⟨F, hF, rfl⟩ := mem_Gsp μ hw
  exact sres_mem_W μ (ev_mem_Poly_Hs hF)

/-- The pieces `C a b` (`b ≤ a`) are mutually orthogonal. -/
theorem inner_Cpc_Cpc [Nontrivial V] {a b a' b' : ℕ} (hba : b ≤ a) (hba' : b' ≤ a')
    (hne : (a, b) ≠ (a', b')) {w w' : L2S μ} (hw : w ∈ Cpc μ a b) (hw' : w' ∈ Cpc μ a' b') :
    inner ℂ w w' = 0 := by
  rcases lt_trichotomy (a + b) (a' + b') with h | h | h
  · rw [← inner_conj_symm, inner_Cpc_W μ hba' hw' (D := a + b) (by omega)
      (ev_mem_Poly_of_Gsp μ hw.1),
      map_zero]
  · obtain ⟨F, hF, rfl⟩ := mem_Gsp μ hw.1
    obtain ⟨F', hF', rfl⟩ := mem_Gsp μ hw'.1
    refine inner_sres_eq_zero_of_rot2 μ (contDiff_ev F) (contDiff_ev F') (rot2_ev_Hs hF)
      (rot2_ev_Hs hF') ?_
    intro heq
    apply hne
    have h2 : ((a : ℝ) - b) ^ 2 = ((a' : ℝ) - b') ^ 2 := by linarith
    have hab : (0 : ℝ) ≤ a - b := by
      have : (b : ℝ) ≤ a := by exact_mod_cast hba
      linarith
    have hab' : (0 : ℝ) ≤ a' - b' := by
      have : (b' : ℝ) ≤ a' := by exact_mod_cast hba'
      linarith
    have h3 : (a : ℝ) - b = a' - b' := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h4 | h4
      · exact h4
      · linarith
    have h4 : (a : ℝ) + b = a' + b' := by exact_mod_cast h
    have ha : (a : ℝ) = a' := by linarith
    have hb : (b : ℝ) = b' := by linarith
    rw [Nat.cast_inj.1 ha, Nat.cast_inj.1 hb]
  · exact inner_Cpc_W μ hba hw (D := a' + b') (by omega) (ev_mem_Poly_of_Gsp μ hw'.1)

/-- The sum of all pieces. -/
def Ctot : Submodule ℂ (L2S μ) := ⨆ ab : {ab : ℕ × ℕ // ab.2 ≤ ab.1}, Cpc μ ab.1.1 ab.1.2

theorem Cpc_le_Ctot {a b : ℕ} (hba : b ≤ a) : Cpc μ a b ≤ Ctot μ :=
  le_iSup (fun ab : {ab : ℕ × ℕ // ab.2 ≤ ab.1} => Cpc μ ab.1.1 ab.1.2) ⟨(a, b), hba⟩

theorem Gsp_le_Ctot : ∀ (b a : ℕ), b ≤ a → Gsp μ a b ≤ Ctot μ := by
  intro b
  induction b with
  | zero =>
    intro a _
    have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (Gprev_le μ (Nat.zero_le a))
    rw [← h]
    refine sup_le ?_ ?_
    · rw [Gprev]; exact bot_le
    · rw [inf_comm]; exact Cpc_le_Ctot μ (Nat.zero_le a)
  | succ b ih =>
    intro a hba
    have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (Gprev_le μ hba)
    rw [← h]
    refine sup_le ?_ ?_
    · rw [Gprev]; exact ih (a - 1) (by omega)
    · rw [inf_comm]; exact Cpc_le_Ctot μ hba

theorem W_le_Ctot (D : ℕ) : W μ D ≤ Ctot μ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, ⟨p, q, s, t, -, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, mono_eq_ev]
  have hM := prodX_mem_Hb (V := V) s t
  rcases le_total q p with h | h
  · exact Gsp_le_Ctot μ q p h ⟨_, Hb_le_Hs_left p q hM, rfl⟩
  · exact Gsp_le_Ctot μ p q h ⟨_, Hb_le_Hs_right q p hM, rfl⟩

/-- **Completeness**: the pieces `C a b` span a dense subspace of `L²(S)`. -/
theorem Ctot_dense : (Ctot μ).topologicalClosure = ⊤ := by
  have := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ.toSphere
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (polyAlg (V := V)) polyAlg_separatesPoints
  set L := (ContinuousMap.toLp (E := ℂ) 2 μ.toSphere ℂ : C(sphere (0 : V) 1, ℂ) →L[ℂ] L2S μ)
  have hsub : L '' (polyAlg (V := V) : Set C(sphere (0 : V) 1, ℂ)) ⊆ Ctot μ := by
    rintro _ ⟨g, ⟨D, f, hf, hg⟩, rfl⟩
    have hfc := (contDiff_of_mem_Poly hf).continuous
    have e : L g = sres μ f := by
      rw [sres_of_continuous μ hfc]
      congr 1
      ext x
      exact hg x
    rw [SetLike.mem_coe, e]
    exact W_le_Ctot μ D (sres_mem_W μ hf)
  have hrange : Set.range L ⊆ closure (Ctot μ : Set (L2S μ)) := by
    rintro _ ⟨g, rfl⟩
    have hg : g ∈ closure (polyAlg (V := V) : Set C(sphere (0 : V) 1, ℂ)) := by
      rw [← StarSubalgebra.topologicalClosure_coe, htop]; trivial
    exact closure_mono hsub (image_closure_subset_closure_image L.continuous ⟨g, hg, rfl⟩)
  have hd := ContinuousMap.toLp_denseRange ℂ μ.toSphere (p := 2) ℂ (by norm_num)
  rw [eq_top_iff]
  intro x _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  have := hd.closure_range ▸ (Set.mem_univ x)
  exact closure_minimal hrange isClosed_closure this

end PansuC2.Spectrum
