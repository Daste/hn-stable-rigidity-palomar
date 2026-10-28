/-
T2, step R2 (finite-dimensional spectral step): **the spectral gap of `−Δ_b` on polynomial
restrictions**.

`W D ⊆ L²(S, ω)` is the (finite-dimensional) space of restrictions to the unit sphere of polynomials
of degree `≤ D` in `(z, z̄)`. The operator `Aop` (`= −Δ_b`) induces a symmetric operator `opA D` on
`W D` (well defined because `Aop` is symmetric for the `L²` pairing, `integral_crE_eq`). It
preserves the filtration `W 0 ⊆ W 1 ⊆ ⋯` and acts on the top-degree generators of `W k` by
`λ_{p,q}` modulo `W (k−1)` (`Aop_mono_sphere`). Hence (`eigen_lt_mem_W0`) every eigenvector with
eigenvalue `< 2n−2` is constant, and (`exists_inverse`) for every `w ∈ W D` orthogonal to the
constants there is `u ∈ W D` with `opA u = w` and `re⟪u, opA u⟫ ≤ ‖w‖²/(2n−2)` (`n ≥ 2`).
-/
module

public import PansuC2.T2.CRPoly

@[expose] public section

open Set Function Metric MeasureTheory Measure Filter Topology Complex
open scoped RealInnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace PansuC2.CR

open PansuC2.Sphere

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The space `L²(S, ω; ℂ)` of the unit sphere. -/
abbrev L2S : Type _ := Lp ℂ 2 μ.toSphere

open scoped Classical in
/-- The class in `L²(S)` of the restriction of a continuous function (`0` otherwise). -/
def sres (f : V → ℂ) : L2S μ :=
  if hf : Continuous f then
    ContinuousMap.toLp 2 μ.toSphere ℂ ⟨fun x : sphere (0 : V) 1 => f x, hf.comp continuous_subtype_val⟩
  else 0

lemma sres_of_continuous {f : V → ℂ} (hf : Continuous f) :
    sres μ f = ContinuousMap.toLp 2 μ.toSphere ℂ
      ⟨fun x : sphere (0 : V) 1 => f x, hf.comp continuous_subtype_val⟩ := dif_pos hf

lemma sres_add {f g : V → ℂ} (hf : Continuous f) (hg : Continuous g) :
    sres μ (fun x => f x + g x) = sres μ f + sres μ g := by
  rw [sres_of_continuous μ (f := fun x => f x + g x) (hf.add hg), sres_of_continuous μ hf,
    sres_of_continuous μ hg, ← map_add]
  rfl

lemma sres_smul (c : ℂ) {f : V → ℂ} (hf : Continuous f) :
    sres μ (fun x => c * f x) = c • sres μ f := by
  rw [sres_of_continuous μ (f := fun x => c * f x) (continuous_const.mul hf),
    sres_of_continuous μ hf, ← map_smul]
  rfl

lemma sres_zero : sres μ (fun _ : V => (0 : ℂ)) = 0 := by
  rw [sres_of_continuous μ continuous_const]
  exact map_zero (ContinuousMap.toLp (E := ℂ) (α := sphere (0 : V) 1) 2 μ.toSphere ℂ)

lemma inner_sres {f g : V → ℂ} (hf : Continuous f) (hg : Continuous g) :
    inner ℂ (sres μ f) (sres μ g) = ∫ x : sphere (0 : V) 1, star (f x) * g x ∂μ.toSphere := by
  rw [sres_of_continuous μ hf, sres_of_continuous μ hg, ContinuousMap.inner_toLp]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

lemma sres_congr {f g : V → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : V, ‖x‖ = 1 → f x = g x) : sres μ f = sres μ g := by
  rw [sres_of_continuous μ hf, sres_of_continuous μ hg]
  congr 1
  ext x
  exact h x (by simpa using x.2)

lemma sres_sub_smul {f g : V → ℂ} (hf : Continuous f) (hg : Continuous g) (c : ℂ) :
    sres μ f - c • sres μ g = sres μ (fun x => f x - c * g x) := by
  rw [show (fun x => f x - c * g x) = fun x => f x + (-c) * g x by funext x; ring,
    sres_add μ (g := fun x => -c * g x) hf (continuous_const.mul hg), sres_smul μ _ hg, neg_smul,
    sub_eq_add_neg]

/-! ### The spaces `W D` -/

/-- Restrictions to the sphere of polynomials of degree `≤ D`. -/
def W (D : ℕ) : Submodule ℂ (L2S μ) := Submodule.span ℂ (sres μ '' genSet V D)

instance (D : ℕ) : FiniteDimensional ℂ (W μ D) :=
  FiniteDimensional.span_of_finite ℂ ((genSet_finite D).image _)

lemma sres_mem_W {D : ℕ} {f : V → ℂ} (hf : f ∈ Poly V D) : sres μ f ∈ W μ D := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact Submodule.subset_span ⟨f, hf, rfl⟩
  | zero => rw [show (0 : V → ℂ) = fun _ => 0 from rfl, sres_zero]; exact (W μ D).zero_mem
  | add f g hf' hg' hf hg =>
    rw [show f + g = fun x => f x + g x from rfl,
      sres_add μ (contDiff_of_mem_Poly hf').continuous (contDiff_of_mem_Poly hg').continuous]
    exact (W μ D).add_mem hf hg
  | smul c f hf' hf =>
    rw [show c • f = fun x => c * f x from rfl,
      sres_smul μ c (contDiff_of_mem_Poly hf').continuous]
    exact (W μ D).smul_mem c hf

lemma exists_of_mem_W {D : ℕ} {v : L2S μ} (hv : v ∈ W μ D) : ∃ f ∈ Poly V D, v = sres μ f := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f, hf, rfl⟩ := hv
    exact ⟨f, Submodule.subset_span hf, rfl⟩
  | zero => exact ⟨fun _ => 0, (Poly V D).zero_mem, (sres_zero μ).symm⟩
  | add v w _ _ hv hw =>
    obtain ⟨f, hf, rfl⟩ := hv
    obtain ⟨g, hg, rfl⟩ := hw
    exact ⟨fun x => f x + g x, (Poly V D).add_mem hf hg,
      (sres_add μ (contDiff_of_mem_Poly hf).continuous (contDiff_of_mem_Poly hg).continuous).symm⟩
  | smul c v _ hv =>
    obtain ⟨f, hf, rfl⟩ := hv
    exact ⟨fun x => c * f x, (Poly V D).smul_mem c hf,
      (sres_smul μ c (contDiff_of_mem_Poly hf).continuous).symm⟩

lemma W_mono {D D' : ℕ} (h : D ≤ D') : W μ D ≤ W μ D' :=
  Submodule.span_mono (Set.image_mono fun _ ⟨p, q, s, t, hpq, hf⟩ => ⟨p, q, s, t, hpq.trans h, hf⟩)

lemma W_zero_eq {v : L2S μ} (hv : v ∈ W μ 0) : ∃ c : ℂ, v = c • sres μ (fun _ => 1) := by
  obtain ⟨f, hf, rfl⟩ := exists_of_mem_W μ hv
  clear hv
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, q, s, t, hpq, rfl⟩ := hf
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    rw [Subsingleton.elim s Fin.elim0, Subsingleton.elim t Fin.elim0, mono_nil]
    exact ⟨1, by simp⟩
  | zero => exact ⟨0, by rw [zero_smul, show (0 : V → ℂ) = fun _ => 0 from rfl, sres_zero]⟩
  | add f g hf' hg' hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨a + b, ?_⟩
    rw [show f + g = fun x => f x + g x from rfl,
      sres_add μ (contDiff_of_mem_Poly hf').continuous (contDiff_of_mem_Poly hg').continuous,
      ha, hb, add_smul]
  | smul c f hf' hf =>
    obtain ⟨a, ha⟩ := hf
    refine ⟨c * a, ?_⟩
    rw [show c • f = fun x => c * f x from rfl,
      sres_smul μ c (contDiff_of_mem_Poly hf').continuous, ha, smul_smul]

/-! ### Symmetry of `Aop` -/

omit [MeasurableSpace V] [BorelSpace V] in
lemma crE_herm (f g : V → ℂ) (x : V) : crE f g x = star (crE g f x) := by
  simp only [crE, star_sub, star_mul', star_star, star_sum]
  rw [show star (1 / 2 : ℂ) = 1 / 2 by simp]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  · ring

omit [MeasurableSpace V] [BorelSpace V] in
lemma contDiff_Aop {f : V → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Aop f) := by
  have h1 : ContDiff ℝ ∞ (RC f) := by
    unfold RC
    exact contDiff_const.mul (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      contDiff_rot_inf (contDiff_rot_inf hf))
  exact h1.neg.add (contDiff_rot_inf (contDiff_rot_inf hf))

omit [MeasurableSpace V] [BorelSpace V] in
lemma contDiff_Aop_of_mem {D : ℕ} {f : V → ℂ} (hf : f ∈ Poly V D) : ContDiff ℝ ∞ (Aop f) :=
  contDiff_Aop (contDiff_of_mem_Poly hf)

variable [Nontrivial V]

/-- `∫_S conj(Aop f) g = ∫_S conj(f) Aop g` for `f, g ∈ C²`. -/
theorem integral_Aop_symm {f g : V → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∫ x : sphere (0 : V) 1, star (Aop f x) * g x ∂μ.toSphere =
      ∫ x : sphere (0 : V) 1, star (f x) * Aop g x ∂μ.toSphere := by
  rw [← integral_crE_eq μ (hf.of_le (by norm_num)) hg]
  have h := integral_crE_eq μ (hg.of_le (by norm_num)) hf
  have e : ∫ x : sphere (0 : V) 1, star (Aop f x) * g x ∂μ.toSphere =
      conj (∫ x : sphere (0 : V) 1, star (g x) * Aop f x ∂μ.toSphere) := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  rw [e, ← h, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [crE_herm f g]
  simp

/-! ### The operator on `W D` -/

/-- `f ↦ [f|_S]`, from `Poly D` onto `W D`. -/
def resW (D : ℕ) : Poly V D →ₗ[ℂ] W μ D where
  toFun f := ⟨sres μ f, sres_mem_W μ f.2⟩
  map_add' f g := by
    ext1
    exact sres_add μ (contDiff_of_mem_Poly f.2).continuous (contDiff_of_mem_Poly g.2).continuous
  map_smul' c f := by
    ext1
    exact sres_smul μ c (contDiff_of_mem_Poly f.2).continuous

lemma resW_surjective (D : ℕ) : Function.Surjective (resW μ D) := by
  rintro ⟨v, hv⟩
  obtain ⟨f, hf, rfl⟩ := exists_of_mem_W μ hv
  exact ⟨⟨f, hf⟩, rfl⟩

lemma sres_Aop_mem {D : ℕ} {f : V → ℂ} (hf : f ∈ Poly V D) : sres μ (Aop f) ∈ W μ D := by
  obtain ⟨g, hg, hAg⟩ := Aop_mem_Poly hf
  rw [sres_congr μ (contDiff_Aop_of_mem hf).continuous (contDiff_of_mem_Poly hg).continuous hAg]
  exact sres_mem_W μ hg

/-- `f ↦ [Aop f|_S]`, from `Poly D` to `W D`. -/
def aopW (D : ℕ) : Poly V D →ₗ[ℂ] W μ D where
  toFun f := ⟨sres μ (Aop f), sres_Aop_mem μ f.2⟩
  map_add' f g := by
    apply Subtype.ext
    show sres μ (Aop ((f + g : Poly V D) : V → ℂ)) = sres μ (Aop f) + sres μ (Aop g)
    rw [← sres_add μ (contDiff_Aop_of_mem f.2).continuous (contDiff_Aop_of_mem g.2).continuous]
    congr 1
    funext x
    exact Aop_add (contDiff_two_of_mem_Poly f.2) (contDiff_two_of_mem_Poly g.2) x
  map_smul' c f := by
    apply Subtype.ext
    show sres μ (Aop ((c • f : Poly V D) : V → ℂ)) = c • sres μ (Aop f)
    rw [← sres_smul μ c (contDiff_Aop_of_mem f.2).continuous]
    congr 1
    funext x
    exact Aop_const_mul c (contDiff_two_of_mem_Poly f.2) x

lemma inner_sres_Aop {D : ℕ} {f g : V → ℂ} (hf : f ∈ Poly V D) (hg : g ∈ Poly V D) :
    inner ℂ (sres μ (Aop f)) (sres μ g) = inner ℂ (sres μ f) (sres μ (Aop g)) := by
  rw [inner_sres μ (contDiff_Aop_of_mem hf).continuous (contDiff_of_mem_Poly hg).continuous,
    inner_sres μ (contDiff_of_mem_Poly hf).continuous (contDiff_Aop_of_mem hg).continuous]
  exact integral_Aop_symm μ (contDiff_two_of_mem_Poly hf) (contDiff_two_of_mem_Poly hg)

lemma sres_Aop_eq_zero {D : ℕ} {f : V → ℂ} (hf : f ∈ Poly V D) (h0 : sres μ f = 0) :
    sres μ (Aop f) = 0 := by
  have hAA : ContDiff ℝ 2 (Aop f) := (contDiff_Aop_of_mem hf).of_le (by simp)
  have e : inner ℂ (sres μ (Aop f)) (sres μ (Aop f)) = 0 := by
    rw [inner_sres μ (contDiff_Aop_of_mem hf).continuous (contDiff_Aop_of_mem hf).continuous,
      integral_Aop_symm μ (contDiff_two_of_mem_Poly hf) hAA,
      ← inner_sres μ (contDiff_of_mem_Poly hf).continuous
        (contDiff_Aop (contDiff_Aop_of_mem hf)).continuous, h0, inner_zero_left]
  exact inner_self_eq_zero.1 e

lemma ker_resW_le (D : ℕ) : LinearMap.ker (resW μ D) ≤ LinearMap.ker (aopW μ D) := by
  intro f hf
  rw [LinearMap.mem_ker] at hf ⊢
  exact Subtype.ext (sres_Aop_eq_zero μ f.2 (congrArg Subtype.val hf))

/-- The operator `−Δ_b` on `W D`. -/
def opA (D : ℕ) : Module.End ℂ (W μ D) :=
  ((LinearMap.ker (resW μ D)).liftQ (aopW μ D) (ker_resW_le μ D)) ∘ₗ
    ((resW μ D).quotKerEquivOfSurjective (resW_surjective μ D)).symm.toLinearMap

lemma opA_resW (D : ℕ) (f : Poly V D) : opA μ D (resW μ D f) = aopW μ D f := by
  have : ((resW μ D).quotKerEquivOfSurjective (resW_surjective μ D)).symm (resW μ D f) =
      Submodule.Quotient.mk f := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [opA, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, this,
    Submodule.liftQ_apply]

/-- `opA` acts as `Aop` on representatives. -/
lemma coe_opA {D : ℕ} {f : V → ℂ} (hf : f ∈ Poly V D) :
    ((opA μ D ⟨sres μ f, sres_mem_W μ hf⟩ : W μ D) : L2S μ) = sres μ (Aop f) := by
  have := opA_resW μ D ⟨f, hf⟩
  exact congrArg Subtype.val this

lemma opA_isSymmetric (D : ℕ) : (opA μ D).IsSymmetric := by
  intro v w
  obtain ⟨f, rfl⟩ := resW_surjective μ D v
  obtain ⟨g, rfl⟩ := resW_surjective μ D w
  rw [opA_resW, opA_resW, Submodule.coe_inner, Submodule.coe_inner]
  exact inner_sres_Aop μ f.2 g.2

/-! ### The filtration and the eigenvalue bound -/

open Polynomial in
/-- An `opA`-invariant submodule is invariant under every polynomial in `opA`. -/
lemma aeval_mem_of_invariant {D : ℕ} {U : Submodule ℂ (W μ D)} (hU : ∀ v ∈ U, opA μ D v ∈ U)
    (P : ℂ[X]) {v : W μ D} (hv : v ∈ U) : aeval (opA μ D) P v ∈ U := by
  have hpow : ∀ i : ℕ, ∀ v ∈ U, (opA μ D ^ i) v ∈ U := by
    intro i
    induction i with
    | zero => intro v hv; simpa using hv
    | succ i ih => intro v hv; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hU v hv)
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact U.sum_mem fun i _ => U.smul_mem _ (hpow i v hv)

/-- `W k` as a subspace of `W D`. -/
def Wsub (D k : ℕ) : Submodule ℂ (W μ D) := (W μ k).comap (W μ D).subtype

lemma opA_mem_Wsub {D k : ℕ} (hk : k ≤ D) {v : W μ D} (hv : v ∈ Wsub μ D k) :
    opA μ D v ∈ Wsub μ D k := by
  obtain ⟨g, hg, hgv⟩ := exists_of_mem_W μ hv
  have hv' : v = resW μ D ⟨g, Poly_mono hk hg⟩ := Subtype.ext hgv
  rw [hv', opA_resW]
  exact sres_Aop_mem μ hg

lemma mono_resW_mem {D p q : ℕ} (hk : p + q ≤ D) (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)) :
    opA μ D (resW μ D ⟨mono s t, mono_mem_Poly s t hk⟩) -
      (lam V p q : ℂ) • resW μ D ⟨mono s t, mono_mem_Poly s t hk⟩ ∈ Wsub μ D (p + q - 1) := by
  obtain ⟨h, hmem, hA⟩ := Aop_mono_sphere (V := V) s t
  rw [opA_resW]
  show sres μ (Aop (mono s t)) - (lam V p q : ℂ) • sres μ (mono s t) ∈ W μ (p + q - 1)
  have hc := (contDiff_mono (V := V) s t).continuous
  have hAc := (contDiff_Aop (contDiff_mono (V := V) s t)).continuous
  have e : sres μ (Aop (mono s t)) - (lam V p q : ℂ) • sres μ (mono s t) =
      (-1 : ℂ) • sres μ h := by
    rw [sres_sub_smul μ hAc hc, ← sres_smul μ _ (contDiff_of_mem_Poly hmem).continuous]
    refine sres_congr μ (hAc.sub (continuous_const.mul hc))
      (continuous_const.mul (contDiff_of_mem_Poly hmem).continuous) fun x hx => ?_
    rw [hA x hx]; ring
  rw [e]
  exact (W μ _).smul_mem _ (sres_mem_W μ hmem)

open Polynomial in
/-- The polynomial `Π_{p+q=k} (X − λ_{p,q})`. -/
def topPoly (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (k : ℕ) : ℂ[X] :=
  ∏ p ∈ Finset.range (k + 1), (X - C (lam V p (k - p) : ℂ))

open Polynomial in
/-- **Top-degree step**: `topPoly k (opA)` maps `W k` into `W (k−1)`. -/
lemma aeval_topPoly_mem {D k : ℕ} (hk : k ≤ D) {v : W μ D} (hv : v ∈ Wsub μ D k) :
    aeval (opA μ D) (topPoly V k) v ∈ Wsub μ D (k - 1) := by
  have hinv : ∀ v ∈ Wsub μ D (k - 1), opA μ D v ∈ Wsub μ D (k - 1) :=
    fun v hv => opA_mem_Wsub μ (by omega) hv
  -- induction over the span of the generators of `W k`
  have key : ∀ x ∈ W μ k, ∀ hx : x ∈ W μ D,
      aeval (opA μ D) (topPoly V k) ⟨x, hx⟩ ∈ Wsub μ D (k - 1) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, ⟨p, q, s, t, hpq, rfl⟩, rfl⟩ := hx
      intro hx
      have hgen : (⟨sres μ (mono s t), hx⟩ : W μ D) = resW μ D ⟨mono s t,
          mono_mem_Poly s t (hpq.trans hk)⟩ := rfl
      rcases lt_or_eq_of_le hpq with hlt | heq
      · refine aeval_mem_of_invariant μ hinv _ ?_
        show sres μ (mono s t) ∈ W μ (k - 1)
        exact sres_mem_W μ (mono_mem_Poly s t (by omega))
      · subst heq
        have hp : p ∈ Finset.range (p + q + 1) := Finset.mem_range.2 (by omega)
        rw [topPoly, ← Finset.prod_erase_mul _ _ hp, aeval_mul, Module.End.mul_apply, hgen]
        refine aeval_mem_of_invariant μ hinv _ ?_
        have := mono_resW_mem μ (hpq.trans hk) s t
        simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
          Nat.add_sub_cancel_left]
        exact this
    | zero =>
      intro hx
      have e : (⟨0, hx⟩ : W μ D) = 0 := rfl
      rw [e, map_zero]
      exact (Wsub μ D (k - 1)).zero_mem
    | add x y _ _ ihx ihy =>
      intro hxy
      have e : (⟨x + y, hxy⟩ : W μ D) = ⟨x, W_mono μ hk ‹_›⟩ + ⟨y, W_mono μ hk ‹_›⟩ := rfl
      rw [e, map_add]
      exact (Wsub μ D (k - 1)).add_mem (ihx _) (ihy _)
    | smul c x _ ihx =>
      intro hcx
      have e : (⟨c • x, hcx⟩ : W μ D) = c • ⟨x, W_mono μ hk ‹_›⟩ := rfl
      rw [e, map_smul]
      exact (Wsub μ D (k - 1)).smul_mem c (ihx _)
  exact key v hv v.2

open Polynomial in
lemma eval_topPoly_ne_zero (hn : 1 ≤ Module.finrank ℂ V) {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr : r < 2 * (Module.finrank ℂ V : ℝ) - 2) : (topPoly V k).eval (r : ℂ) ≠ 0 := by
  rw [topPoly, eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
  simp only [eval_sub, eval_X, eval_C]
  rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
  have h := lam_ge (V := V) p (k - p) hn
  have hp' : p ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
  have hpk : ((p : ℝ) + ((k - p : ℕ) : ℝ)) = k := by
    rw [Nat.cast_sub hp']; ring
  rw [hpk] at h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : (0 : ℝ) ≤ 2 * (Module.finrank ℂ V : ℝ) - 2 := by
    have : (1 : ℝ) ≤ Module.finrank ℂ V := by exact_mod_cast hn
    linarith
  nlinarith

/-- **Eigenvectors with eigenvalue `< 2n−2` are constant.** -/
theorem eigen_lt_mem_W0 (hn : 1 ≤ Module.finrank ℂ V) {D : ℕ} {v : W μ D} {r : ℝ}
    (hv : opA μ D v = (r : ℂ) • v) (hr : r < 2 * (Module.finrank ℂ V : ℝ) - 2) :
    (v : L2S μ) ∈ W μ 0 := by
  by_cases hv0 : v = 0
  · rw [hv0]; exact (W μ 0).zero_mem
  have hev : (opA μ D).HasEigenvector (r : ℂ) v :=
    Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hv, hv0⟩
  suffices h : ∀ k ≤ D, v ∈ Wsub μ D k → v ∈ Wsub μ D 0 from h D le_rfl v.2
  intro k
  induction k with
  | zero => intro _ h; exact h
  | succ k ih =>
    intro hk hvk
    have h := aeval_topPoly_mem μ hk hvk
    rw [Module.End.aeval_apply_of_hasEigenvector hev, Nat.add_sub_cancel] at h
    have hne := eval_topPoly_ne_zero (V := V) hn (Nat.succ_pos k) hr
    have : v = ((topPoly V (k + 1)).eval (r : ℂ))⁻¹ • ((topPoly V (k + 1)).eval (r : ℂ) • v) := by
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    exact ih (by omega) (this ▸ (Wsub μ D k).smul_mem _ h)

/-- **The finite-dimensional inverse bound** (`n ≥ 2`): for `w ∈ W D` orthogonal to the
constants there is `u ∈ W D` with `opA u = w` and `re⟪u, opA u⟫ ≤ ‖w‖² / (2n−2)`. -/
theorem exists_inverse (hn : 2 ≤ Module.finrank ℂ V) (D : ℕ) (w : W μ D)
    (hw : inner ℂ (sres μ (fun _ => (1 : ℂ))) (w : L2S μ) = 0) :
    ∃ u : W μ D, opA μ D u = w ∧
      (inner ℂ u (opA μ D u)).re ≤ ‖w‖ ^ 2 / (2 * (Module.finrank ℂ V : ℝ) - 2) := by
  set c : ℝ := 2 * (Module.finrank ℂ V : ℝ) - 2
  have hc : 0 < c := by
    have : (2 : ℝ) ≤ Module.finrank ℂ V := by exact_mod_cast hn
    simp only [c]; linarith
  have hT := opA_isSymmetric μ D
  set b := hT.eigenvectorBasis rfl
  set ev := hT.eigenvalues rfl
  have hb : ∀ i, opA μ D (b i) = (ev i : ℂ) • b i := fun i => hT.apply_eigenvectorBasis rfl i
  have hz : ∀ i, ev i < c → inner ℂ (b i) w = 0 := by
    intro i hi
    obtain ⟨α, hα⟩ := W_zero_eq μ (eigen_lt_mem_W0 μ (by omega) (hb i) hi)
    rw [Submodule.coe_inner, hα, inner_smul_left, hw, mul_zero]
  set a : Fin (Module.finrank ℂ (W μ D)) → ℂ := fun i => if c ≤ ev i then ((ev i)⁻¹ : ℂ) else 0
  refine ⟨∑ i, (a i * inner ℂ (b i) w) • b i, ?_, ?_⟩
  · have hu : opA μ D (∑ i, (a i * inner ℂ (b i) w) • b i) = ∑ i, inner ℂ (b i) w • b i := by
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hb, smul_smul]
      congr 1
      by_cases hi : c ≤ ev i
      · have hne : (ev i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
        simp only [a, if_pos hi]
        field_simp
      · rw [hz i (not_le.1 hi)]; ring
    rw [hu, b.sum_repr']
  · have hu : opA μ D (∑ i, (a i * inner ℂ (b i) w) • b i) = w := by
      rw [_root_.map_sum]
      conv_rhs => rw [← b.sum_repr' w]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hb, smul_smul]
      congr 1
      by_cases hi : c ≤ ev i
      · have hne : (ev i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
        simp only [a, if_pos hi]
        field_simp
      · rw [hz i (not_le.1 hi)]; ring
    rw [hu, sum_inner]
    have hsm : ∀ i, inner ℂ ((a i * inner ℂ (b i) w) • b i) w =
        starRingEnd ℂ (a i * inner ℂ (b i) w) * inner ℂ (b i) w := fun i => by
      rw [Submodule.coe_inner, Submodule.coe_smul, inner_smul_left, ← Submodule.coe_inner]
    simp only [hsm]
    have hterm : ∀ i, (starRingEnd ℂ (a i * inner ℂ (b i) w) * inner ℂ (b i) w).re ≤
        c⁻¹ * ‖inner ℂ (b i) w‖ ^ 2 := by
      intro i
      have e : starRingEnd ℂ (a i * inner ℂ (b i) w) * inner ℂ (b i) w =
          starRingEnd ℂ (a i) * ((‖inner ℂ (b i) w‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_mul, mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [e]
      by_cases hi : c ≤ ev i
      · simp only [a, if_pos hi]
        rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hi) (sq_nonneg _)
      · simp only [a, if_neg hi, map_zero, zero_mul, Complex.zero_re]
        positivity
    rw [Complex.re_sum]
    calc ∑ i, (starRingEnd ℂ (a i * inner ℂ (b i) w) * inner ℂ (b i) w).re
        ≤ ∑ i, c⁻¹ * ‖inner ℂ (b i) w‖ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = ‖w‖ ^ 2 / c := by
        rw [← Finset.mul_sum, b.sum_sq_norm_inner_right, div_eq_inv_mul]

end PansuC2.CR
