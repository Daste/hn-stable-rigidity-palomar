/-
T6 step S2 of `PLAN.md`, part 1: **formal polynomials in `(z, z̄)`** for the angular basis.

With the unitary coordinates `z_j = ⟪b_j, ·⟫_ℂ` of `PansuC2.T2.CRPoly` (`zr`, `zc`), a formal
polynomial `F ∈ ℂ[z_1, …, z_N, z̄_1, …, z̄_N]` (`MvPolynomial (Var V) ℂ`) is evaluated on `V` by
`ev F x = F(z(x), z̄(x))`. Bidegree `(p, q)` is the weighted degree for the weights
`z_j ↦ (1, 0)`, `z̄_j ↦ (0, 1)` (`Hb V p q`); `Hs V a b = Hb a b ⊔ Hb b a` collects the bidegrees of
total degree `a + b` and Hopf frequency `±(a − b)`.

* `ev_injective`: a polynomial in `(z, z̄)` vanishing on `V` is zero (substitute `z = u + iv`,
  `z̄ = u − iv`, an invertible change of variables, and use the combinatorial Nullstellensatz on a
  grid of real points);
* `finrank_Hb`: `dim_ℂ Hb a b = C(N+a−1, a) C(N+b−1, b)` (monomials ↔ `Sym(N, a) × Sym(N, b)`),
  `finrank_Hs`: `dim_ℂ Hs a b = (2 − δ_{ab}) C(N+a−1, a) C(N+b−1, b)`;
* on bidegree `(p, q)` (from the inductive invariants `Good` of `CRPoly`): the Hopf field acts by
  `i(p − q)` (`rot_Jr_ev`), `Aop = λ_{p,q} − |x|² h` with `h` of degree `< p + q`
  (`Aop_ev`), and `ev F (r x) = r^{p+q} ev F x` (`ev_smul_apply`);
* `normQ = Σ z_j z̄_j` evaluates to `|x|²` (`ev_normQ`) and raises the bidegree by `(1, 1)`;
* `starSwap` (conjugate coefficients, swap `z ↔ z̄`) realizes complex conjugation:
  `ev (starSwap F) = conj (ev F)` and `starSwap (Hb a b) ⊆ Hb b a`.
-/
module

public import PansuC2.T2.CRPoincare

@[expose] public section

open Set Function Metric MeasureTheory Measure Filter Topology Complex
open scoped RealInnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace PansuC2.Spectrum

open PansuC2.Sphere PansuC2.CR

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The variables `z_1, …, z_N, z̄_1, …, z̄_N`. -/
abbrev Var (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    Type := Fin (Module.finrank ℂ V) ⊕ Fin (Module.finrank ℂ V)

/-- The point `(z(x), z̄(x))`. -/
def pt (x : V) : Var V → ℂ := Sum.elim (fun j => zr j x) (fun j => zc j x)

/-- Evaluation of a formal polynomial in `(z, z̄)` as a function on `V`. -/
def ev (F : MvPolynomial (Var V) ℂ) (x : V) : ℂ := MvPolynomial.aeval (pt x) F

lemma ev_add (F G : MvPolynomial (Var V) ℂ) : ev (F + G) = fun x => ev F x + ev G x := by
  funext x; simp [ev]

lemma ev_mul (F G : MvPolynomial (Var V) ℂ) : ev (F * G) = fun x => ev F x * ev G x := by
  funext x; simp [ev]

lemma ev_smul (c : ℂ) (F : MvPolynomial (Var V) ℂ) : ev (c • F) = fun x => c * ev F x := by
  funext x; simp [ev]

lemma ev_C (c : ℂ) : ev (MvPolynomial.C c : MvPolynomial (Var V) ℂ) = fun _ => c := by
  funext x; simp [ev]

lemma ev_zero : ev (0 : MvPolynomial (Var V) ℂ) = fun _ => 0 := by
  funext x; simp [ev]

lemma ev_one : ev (1 : MvPolynomial (Var V) ℂ) = fun _ => 1 := by
  funext x; simp [ev]

lemma ev_X_inl (j : Fin (Module.finrank ℂ V)) :
    ev (MvPolynomial.X (Sum.inl j) : MvPolynomial (Var V) ℂ) = fun x => zr j x := by
  funext x; simp [ev, pt]

lemma ev_X_inr (j : Fin (Module.finrank ℂ V)) :
    ev (MvPolynomial.X (Sum.inr j) : MvPolynomial (Var V) ℂ) = fun x => zc j x := by
  funext x; simp [ev, pt]

/-- The bidegree weight: `z_j ↦ (1, 0)`, `z̄_j ↦ (0, 1)`. -/
def bw (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    Var V → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

/-- Bihomogeneous polynomials of bidegree `(p, q)`. -/
def Hb (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (p q : ℕ) : Submodule ℂ (MvPolynomial (Var V) ℂ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ (bw V) (p, q)

lemma weight_bw (d : Var V →₀ ℕ) :
    Finsupp.weight (bw V) d = (∑ j, d (Sum.inl j), ∑ j, d (Sum.inr j)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  ext <;> simp [bw, Prod.fst_sum, Prod.snd_sum]

/-- Induction principle for `Hb p q`: it is spanned by the monomials of bidegree `(p, q)`. -/
lemma Hb_induction {p q : ℕ} {P : MvPolynomial (Var V) ℂ → Prop} (h0 : P 0)
    (hadd : ∀ F G, P F → P G → P (F + G)) (hsmul : ∀ (c : ℂ) F, P F → P (c • F))
    (hmon : ∀ d : Var V →₀ ℕ, Finsupp.weight (bw V) d = (p, q) →
      P (MvPolynomial.monomial d 1)) :
    ∀ F ∈ Hb V p q, P F := by
  intro F hF
  rw [Hb, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    exact hmon d hd
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx


/-! ### Monomials -/

lemma ev_X_mul_mono (i : Var V) {p q : ℕ} (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)) :
    ∃ (p' q' : ℕ) (s' : Fin p' → Fin (Module.finrank ℂ V)) (t' : Fin q' → Fin (Module.finrank ℂ V)),
      (p', q') = bw V i + (p, q) ∧
        (fun x => ev (MvPolynomial.X i) x * mono s t x) = mono s' t' := by
  rcases i with j | j
  · refine ⟨p + 1, q, Fin.cons j s, t, ?_, ?_⟩
    · simp [bw, add_comm]
    · rw [mono_cons_left, ev_X_inl]
  · refine ⟨p, q + 1, s, Fin.cons j t, ?_, ?_⟩
    · simp [bw, add_comm]
    · rw [mono_cons_right, ev_X_inr]

lemma ev_X_pow_mul_mono (i : Var V) (b : ℕ) : ∀ {p q : ℕ} (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)),
    ∃ (p' q' : ℕ) (s' : Fin p' → Fin (Module.finrank ℂ V)) (t' : Fin q' → Fin (Module.finrank ℂ V)),
      (p', q') = b • bw V i + (p, q) ∧
        (fun x => ev (MvPolynomial.X i ^ b) x * mono s t x) = mono s' t' := by
  induction b with
  | zero =>
    intro p q s t
    exact ⟨p, q, s, t, by simp, by funext x; simp [ev]⟩
  | succ b ih =>
    intro p q s t
    obtain ⟨p₁, q₁, s₁, t₁, h₁, e₁⟩ := ih s t
    obtain ⟨p₂, q₂, s₂, t₂, h₂, e₂⟩ := ev_X_mul_mono i s₁ t₁
    refine ⟨p₂, q₂, s₂, t₂, by rw [h₂, h₁, succ_nsmul]; abel, ?_⟩
    rw [← e₂, ← e₁]
    funext x
    simp only [pow_succ, ev_mul]
    ring

/-- Every formal monomial evaluates to some `mono s t` of the same bidegree. -/
lemma ev_monomial_eq_mono (d : Var V →₀ ℕ) :
    ∃ (p q : ℕ) (s : Fin p → Fin (Module.finrank ℂ V)) (t : Fin q → Fin (Module.finrank ℂ V)),
      Finsupp.weight (bw V) d = (p, q) ∧ ev (MvPolynomial.monomial d 1) = mono s t := by
  induction d using Finsupp.induction with
  | zero =>
    refine ⟨0, 0, Fin.elim0, Fin.elim0, by simp; rfl, ?_⟩
    rw [mono_nil, MvPolynomial.monomial_zero', ev_C]
  | single_add i b f _ _ ih =>
    obtain ⟨p, q, s, t, hw, he⟩ := ih
    obtain ⟨p', q', s', t', hw', he'⟩ := ev_X_pow_mul_mono i b s t
    refine ⟨p', q', s', t', ?_, ?_⟩
    · rw [map_add, hw, hw', Finsupp.weight_single]
    · rw [MvPolynomial.monomial_single_add, ev_mul, he, he']

/-- `mono s t` is the evaluation of a formal monomial of bidegree `(p, q)`. -/
lemma mono_eq_ev {p q : ℕ} (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)) :
    mono s t = ev ((∏ i, MvPolynomial.X (Sum.inl (s i))) * ∏ i, MvPolynomial.X (Sum.inr (t i))) := by
  funext x
  simp [mono, ev, pt]

lemma prodX_mem_Hb {p q : ℕ} (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)) :
    ((∏ i, MvPolynomial.X (Sum.inl (s i))) * ∏ i, MvPolynomial.X (Sum.inr (t i)) :
      MvPolynomial (Var V) ℂ) ∈ Hb V p q := by
  have h1 : MvPolynomial.IsWeightedHomogeneous (bw V)
      (∏ i, MvPolynomial.X (Sum.inl (s i)) : MvPolynomial (Var V) ℂ) (∑ _i : Fin p, ((1, 0) : ℕ × ℕ)) :=
    MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ =>
      MvPolynomial.isWeightedHomogeneous_X ℂ (bw V) (Sum.inl (s i))
  have h2 : MvPolynomial.IsWeightedHomogeneous (bw V)
      (∏ i, MvPolynomial.X (Sum.inr (t i)) : MvPolynomial (Var V) ℂ) (∑ _i : Fin q, ((0, 1) : ℕ × ℕ)) :=
    MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ =>
      MvPolynomial.isWeightedHomogeneous_X ℂ (bw V) (Sum.inr (t i))
  have h3 := h1.mul h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h3
  rw [Hb, MvPolynomial.mem_weightedHomogeneousSubmodule]
  convert h3 using 1
  ext <;> simp


lemma good_ev_monomial {p q : ℕ} {d : Var V →₀ ℕ} (hd : Finsupp.weight (bw V) d = (p, q)) :
    Good (V := V) (p + q) ((p : ℤ) - q) (ev (MvPolynomial.monomial d 1)) := by
  obtain ⟨p', q', s, t, hw, he⟩ := ev_monomial_eq_mono (V := V) d
  rw [hd, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  rw [he]
  exact good_mono s q t

/-- `Good.aop`, keeping track of `h = 0` in degree `0`. -/
theorem good_aop' {k : ℕ} {m : ℤ} {g : V → ℂ} (hg : Good k m g) :
    ∃ h ∈ Poly V (k - 1), (k = 0 → h = 0) ∧ ∀ x, Aop g x =
      ((k : ℂ) * ((k : ℂ) + (Module.finrank ℝ V : ℂ) - 2) - (m : ℂ) ^ 2) * g x -
        ((‖x‖ ^ 2 : ℝ) : ℂ) * h x := by
  obtain ⟨h, hmem, h0, hRC⟩ := hg.cas
  refine ⟨h, hmem, h0, fun x => ?_⟩
  have hgd : Differentiable ℝ g := hg.smooth.differentiable (by simp)
  rw [Aop, hRC, rot_Jr_eq hg, rot_const_mul Jr _ (hgd x), hg.hopf]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Properties of bihomogeneous polynomials -/

theorem ev_mem_Poly {p q : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V p q) :
    ev F ∈ Poly V (p + q) := by
  refine Hb_induction (P := fun F => ev F ∈ Poly V (p + q)) ?_ ?_ ?_ ?_ F hF
  · rw [ev_zero]; exact (Poly V _).zero_mem
  · intro F G hF hG; rw [ev_add]; exact (Poly V _).add_mem hF hG
  · intro c F hF; rw [ev_smul]; exact (Poly V _).smul_mem c hF
  · intro d hd; exact (good_ev_monomial hd).mem

theorem contDiff_ev_of_mem {p q : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V p q) :
    ContDiff ℝ ∞ (ev F) :=
  contDiff_of_mem_Poly (ev_mem_Poly hF)

theorem contDiff_ev (F : MvPolynomial (Var V) ℂ) : ContDiff ℝ ∞ (ev F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [ev_C]; exact contDiff_const
  | add F G hF hG => rw [ev_add]; exact hF.add hG
  | mul_X F i hF =>
    rw [ev_mul]
    refine hF.mul ?_
    rcases i with j | j
    · rw [ev_X_inl]; exact (zr j).contDiff
    · rw [ev_X_inr]; exact (zc j).contDiff

/-- The Hopf field acts on bidegree `(p, q)` by `i(p − q)`. -/
theorem rot_Jr_ev {p q : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V p q) :
    rot Jr (ev F) = fun x => I * ((p : ℂ) - q) * ev F x := by
  refine Hb_induction (P := fun F => rot Jr (ev F) = fun x => I * ((p : ℂ) - q) * ev F x)
    ?_ ?_ ?_ ?_ F hF
  · rw [ev_zero, rot_const]; funext x; simp
  · intro F G hF hG
    rw [ev_add, rot_add_fun Jr ((contDiff_ev F).differentiable (by simp))
      ((contDiff_ev G).differentiable (by simp)), hF, hG]
    funext x; ring
  · intro c F hF
    rw [ev_smul, rot_const_mul_fun Jr c ((contDiff_ev F).differentiable (by simp)), hF]
    funext x; ring
  · intro d hd
    funext x
    rw [(good_ev_monomial hd).hopf x]
    push_cast; ring

/-- `T² = −(p − q)²` on bidegree `(p, q)`. -/
theorem rot_Jr_rot_Jr_ev {p q : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V p q) (x : V) :
    rot Jr (rot Jr (ev F)) x = -(((p : ℂ) - q) ^ 2) * ev F x := by
  rw [rot_Jr_ev hF, rot_const_mul_fun Jr _ ((contDiff_ev F).differentiable (by simp)),
    rot_Jr_ev hF]
  ring_nf
  rw [I_sq]
  ring

/-- `Aop = λ_{p,q} − |x|² h` on bidegree `(p, q)`, with `h` of degree `≤ p + q − 1`. -/
theorem Aop_ev {p q : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V p q) :
    ∃ h ∈ Poly V (p + q - 1), (p + q = 0 → h = 0) ∧ ∀ x, Aop (ev F) x =
      (lam V p q : ℂ) * ev F x - ((‖x‖ ^ 2 : ℝ) : ℂ) * h x := by
  refine Hb_induction (P := fun F => ∃ h ∈ Poly V (p + q - 1), (p + q = 0 → h = 0) ∧ ∀ x,
      Aop (ev F) x = (lam V p q : ℂ) * ev F x - ((‖x‖ ^ 2 : ℝ) : ℂ) * h x) ?_ ?_ ?_ ?_ F hF
  · refine ⟨0, (Poly V _).zero_mem, fun _ => rfl, fun x => ?_⟩
    rw [ev_zero, Aop_zero]; simp
  · rintro F G ⟨h₁, hm₁, z₁, e₁⟩ ⟨h₂, hm₂, z₂, e₂⟩
    refine ⟨h₁ + h₂, (Poly V _).add_mem hm₁ hm₂, fun h0 => by rw [z₁ h0, z₂ h0, add_zero],
      fun x => ?_⟩
    rw [ev_add, Aop_add ((contDiff_ev F).of_le (by simp)) ((contDiff_ev G).of_le (by simp)),
      e₁, e₂]
    simp only [Pi.add_apply]; ring
  · rintro c F ⟨h, hm, z, e⟩
    refine ⟨c • h, (Poly V _).smul_mem c hm, fun h0 => by rw [z h0, smul_zero], fun x => ?_⟩
    rw [ev_smul, Aop_const_mul c ((contDiff_ev F).of_le (by simp)), e]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro d hd
    obtain ⟨h, hm, z, e⟩ := good_aop' (good_ev_monomial hd)
    refine ⟨h, hm, z, fun x => ?_⟩
    rw [e x, lam]
    push_cast
    ring

/-- Homogeneity: `ev F (r x) = r^{p+q} ev F x` for real `r`. -/
theorem ev_smul_apply {p q : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V p q) (r : ℝ)
    (x : V) : ev F (r • x) = (r : ℂ) ^ (p + q) * ev F x := by
  refine Hb_induction (P := fun F => ev F (r • x) = (r : ℂ) ^ (p + q) * ev F x) ?_ ?_ ?_ ?_ F hF
  · simp [ev]
  · intro F G hF hG; simp only [ev_add] at *; rw [hF, hG]; ring
  · intro c F hF; simp only [ev_smul] at *; rw [hF]; ring
  · intro d hd
    obtain ⟨p', q', s, t, hw, he⟩ := ev_monomial_eq_mono (V := V) d
    rw [hd, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rw [he]
    have hzr : ∀ j, zr j (r • x) = (r : ℂ) * zr j x := fun j => by
      simp [zr_apply, ← Complex.coe_smul]
    have hzc : ∀ j, zc j (r • x) = (r : ℂ) * zc j x := fun j => by
      simp [zc_apply, ← Complex.coe_smul]
    simp only [mono, hzr, hzc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring


/-! ### `|x|²` -/

/-- `|z|² = Σ z_j z̄_j`. -/
def normQ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    MvPolynomial (Var V) ℂ :=
  ∑ j, MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j)

lemma ev_normQ (x : V) : ev (normQ V) x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [normQ, ev, _root_.map_sum, map_mul, MvPolynomial.aeval_X, pt, Sum.elim_inl, Sum.elim_inr,
    zr_apply, zc_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← (cb V).sum_sq_norm_inner_right x]
  push_cast; rfl

lemma normQ_mem : normQ V ∈ Hb V 1 1 := by
  rw [Hb, MvPolynomial.mem_weightedHomogeneousSubmodule, normQ]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
  have := (MvPolynomial.isWeightedHomogeneous_X ℂ (bw V) (Sum.inl j)).mul
    (MvPolynomial.isWeightedHomogeneous_X ℂ (bw V) (Sum.inr j))
  convert this using 1
  rfl

lemma mul_normQ_pow_mem {a b : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V a b) (k : ℕ) :
    F * normQ V ^ k ∈ Hb V (a + k) (b + k) := by
  rw [Hb, MvPolynomial.mem_weightedHomogeneousSubmodule] at hF ⊢
  have h := hF.mul ((show MvPolynomial.IsWeightedHomogeneous (bw V) (normQ V) (1, 1) from
    normQ_mem).pow k)
  convert h using 1
  ext <;> simp

lemma ev_mul_normQ_pow (F : MvPolynomial (Var V) ℂ) (k : ℕ) {x : V} (hx : ‖x‖ = 1) :
    ev (F * normQ V ^ k) x = ev F x := by
  rw [ev_mul]
  simp only
  rw [show ev (normQ V ^ k) x = (ev (normQ V) x) ^ k by simp [ev], ev_normQ, hx]
  simp

/-! ### Injectivity of evaluation -/

/-- The real-coordinate substitution `z ↦ u + i v`, `z̄ ↦ u − i v`. -/
def realSub (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    MvPolynomial (Var V) ℂ →ₐ[ℂ] MvPolynomial (Var V) ℂ :=
  MvPolynomial.aeval (Sum.elim
    (fun j => MvPolynomial.X (Sum.inl j) + I • MvPolynomial.X (Sum.inr j))
    (fun j => MvPolynomial.X (Sum.inl j) - I • MvPolynomial.X (Sum.inr j)))

/-- Its inverse. -/
def realSubInv (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    MvPolynomial (Var V) ℂ →ₐ[ℂ] MvPolynomial (Var V) ℂ :=
  MvPolynomial.aeval (Sum.elim
    (fun j => (2 : ℂ)⁻¹ • (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j)))
    (fun j => (2 * I)⁻¹ • (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j))))

lemma realSubInv_comp : (realSubInv V).comp (realSub V) = AlgHom.id ℂ _ := by
  have hI : I * (2 * I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp
  refine MvPolynomial.algHom_ext fun i => ?_
  rcases i with j | j
  · simp only [realSub, realSubInv, AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl,
      Sum.elim_inr, map_add, map_smul, AlgHom.id_apply]
    rw [smul_smul, hI]
    module
  · simp only [realSub, realSubInv, AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl,
      Sum.elim_inr, map_sub, map_smul, AlgHom.id_apply]
    rw [smul_smul, hI]
    module

lemma exists_zr_eq (z : Fin (Module.finrank ℂ V) → ℂ) : ∃ x : V, ∀ j, zr j x = z j := by
  refine ⟨(cb V).repr.symm (WithLp.toLp 2 z), fun j => ?_⟩
  rw [zr_apply, ← OrthonormalBasis.repr_apply_apply]
  simp

lemma eval_realSub (y : Var V → ℂ) (F : MvPolynomial (Var V) ℂ) :
    MvPolynomial.eval y (realSub V F) =
      MvPolynomial.aeval (fun i => MvPolynomial.eval y (realSub V (MvPolynomial.X i))) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F i hF => simp [hF]

/-- **Evaluation on `V` is injective**: a polynomial in `(z, z̄)` vanishing on `V` is zero. -/
theorem ev_eq_zero {F : MvPolynomial (Var V) ℂ} (hF : ∀ x : V, ev F x = 0) : F = 0 := by
  set G := realSub V F
  have hG : ∀ y : Var V → ℂ, (∀ i, y i = ((y i).re : ℂ)) → MvPolynomial.eval y G = 0 := by
    intro y hy
    obtain ⟨x, hx⟩ := exists_zr_eq (V := V)
      (fun j => ((y (Sum.inl j)).re : ℂ) + I * (y (Sum.inr j)).re)
    have e : MvPolynomial.eval y G = ev F x := by
      rw [eval_realSub, ev]
      congr 2
      funext i
      have hre : ∀ i, (y i).im = 0 := fun i => by rw [hy i]; simp
      rcases i with j | j
      · simp only [realSub, MvPolynomial.aeval_X, Sum.elim_inl, map_add,
          MvPolynomial.eval_X, pt, hx]
        apply Complex.ext <;> simp [hre]
      · simp only [realSub, MvPolynomial.aeval_X, Sum.elim_inr, map_sub,
          MvPolynomial.eval_X, pt, zc_apply]
        rw [← zr_apply, hx]
        apply Complex.ext <;> simp [hre]
    rw [e, hF]
  have hG0 : G = 0 := by
    classical
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset G
      (fun _ => (Finset.range (G.totalDegree + 1)).image (fun k : ℕ => (k : ℂ))) ?_ ?_
    · intro i
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree G i)
    · intro y hy
      refine hG y fun i => ?_
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hy i)
      rw [← hk]; simp
  have := congrArg (realSubInv V) hG0
  rw [map_zero] at this
  rw [← this]
  exact (congrArg (fun φ => φ F) realSubInv_comp).symm


theorem ev_injective : Function.Injective (ev : MvPolynomial (Var V) ℂ → V → ℂ) := by
  intro F G h
  rw [← sub_eq_zero]
  refine ev_eq_zero fun x => ?_
  have := congrFun h x
  simp only [ev, map_sub] at this ⊢
  rw [this, sub_self]

/-! ### Dimensions -/

/-- The exponents of bidegree `(a, b)`. -/
def bideg (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (a b : ℕ) : Set (Var V →₀ ℕ) :=
  {d | Finsupp.weight (bw V) d = (a, b)}

/-- `bideg a b ≃ {P : Σ P = a} × {Q : Σ Q = b}`. -/
def bidegEquiv (a b : ℕ) :
    bideg V a b ≃ {P : Fin (Module.finrank ℂ V) → ℕ // ∑ i, P i = a} ×
      {Q : Fin (Module.finrank ℂ V) → ℕ // ∑ i, Q i = b} :=
  { toFun := fun d => (⟨fun j => d.1 (Sum.inl j), by
          have := d.2; simp only [bideg, Set.mem_ofPred_eq, weight_bw, Prod.mk.injEq] at this
          exact this.1⟩,
        ⟨fun j => d.1 (Sum.inr j), by
          have := d.2; simp only [bideg, Set.mem_ofPred_eq, weight_bw, Prod.mk.injEq] at this
          exact this.2⟩)
    invFun := fun PQ => ⟨Finsupp.equivFunOnFinite.symm (Sum.elim PQ.1.1 PQ.2.1), by
          simp [bideg, weight_bw, PQ.1.2, PQ.2.2]⟩
    left_inv := fun d => by
      apply Subtype.ext
      ext i
      rcases i with j | j <;> simp
    right_inv := fun PQ => by
      ext1 <;> simp }

/-- The number of monomials of bidegree `(a, b)`. -/
def bidegEquivSym (a b : ℕ) :
    bideg V a b ≃ Sym (Fin (Module.finrank ℂ V)) a × Sym (Fin (Module.finrank ℂ V)) b :=
  (bidegEquiv a b).trans ((Sym.equivNatSumOfFintype _ a).symm.prodCongr
    (Sym.equivNatSumOfFintype _ b).symm)

instance (a b : ℕ) : Fintype (bideg V a b) := Fintype.ofEquiv _ (bidegEquivSym a b).symm

theorem card_bideg (a b : ℕ) :
    Fintype.card (bideg V a b) =
      Nat.choose (Module.finrank ℂ V + a - 1) a * Nat.choose (Module.finrank ℂ V + b - 1) b := by
  rw [Fintype.card_congr (bidegEquivSym a b), Fintype.card_prod, Sym.card_sym_eq_multichoose,
    Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq, Nat.multichoose_eq]

lemma Hb_eq_supported (a b : ℕ) : Hb V a b = AddMonoidAlgebra.supported ℂ ℂ (bideg V a b) :=
  MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported (R := ℂ) (bw V) (a, b)

/-- `Hb a b ≃ (bideg a b →₀ ℂ)`. -/
def HbEquiv (a b : ℕ) : Hb V a b ≃ₗ[ℂ] (bideg V a b →₀ ℂ) :=
  (LinearEquiv.ofEq _ _ (Hb_eq_supported a b)).trans
    (AddMonoidAlgebra.supportedEquivFinsupp (bideg V a b))

instance (a b : ℕ) : FiniteDimensional ℂ (Hb V a b) :=
  Module.Finite.equiv (HbEquiv a b).symm

theorem finrank_Hb (a b : ℕ) :
    Module.finrank ℂ (Hb V a b) =
      Nat.choose (Module.finrank ℂ V + a - 1) a * Nat.choose (Module.finrank ℂ V + b - 1) b := by
  rw [(HbEquiv a b).finrank_eq, Module.finrank_finsupp_self, card_bideg]

/-- Polynomials of degree `a + b` and frequency `±(a − b)`: bidegrees `(a, b)` and `(b, a)`. -/
def Hs (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (a b : ℕ) : Submodule ℂ (MvPolynomial (Var V) ℂ) :=
  Hb V a b ⊔ Hb V b a

theorem Hb_inf_Hb {a b : ℕ} (h : a ≠ b) : Hb V a b ⊓ Hb V b a = ⊥ := by
  rw [eq_bot_iff]
  intro F hF'
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hF'
  rw [Submodule.mem_bot]
  by_contra hF
  rw [Hb, MvPolynomial.mem_weightedHomogeneousSubmodule] at h1 h2
  have := MvPolynomial.IsWeightedHomogeneous.inj_right hF h1 h2
  exact h (Prod.mk.injEq _ _ _ _ ▸ this).1

theorem finrank_Hs (a b : ℕ) :
    Module.finrank ℂ (Hs V a b) = (if a = b then 1 else 2) *
      (Nat.choose (Module.finrank ℂ V + a - 1) a * Nat.choose (Module.finrank ℂ V + b - 1) b) := by
  rcases eq_or_ne a b with rfl | h
  · rw [Hs, sup_idem, finrank_Hb]; simp
  · have := Submodule.finrank_sup_add_finrank_inf_eq (Hb V a b) (Hb V b a)
    rw [Hb_inf_Hb h, finrank_bot, add_zero, finrank_Hb, finrank_Hb] at this
    rw [Hs, this]
    simp only [h, ite_false]
    ring

/-! ### Complex conjugation -/

/-- `F ↦ F̄`: conjugate the coefficients and swap `z ↔ z̄`. -/
def starSwap (F : MvPolynomial (Var V) ℂ) : MvPolynomial (Var V) ℂ :=
  MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.rename Sum.swap F)

theorem ev_starSwap (F : MvPolynomial (Var V) ℂ) (x : V) : ev (starSwap F) x = conj (ev F x) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [starSwap, ev]
  | add F G hF hG =>
    simp only [starSwap, map_add] at *
    rw [ev_add, ev_add]
    simp only [hF, hG, map_add]
  | mul_X F i hF =>
    simp only [starSwap, map_mul] at *
    rw [ev_mul, ev_mul]
    simp only [hF, map_mul]
    congr 1
    rcases i with j | j <;> simp [ev, pt]

theorem starSwap_mem {a b : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hb V a b) :
    starSwap F ∈ Hb V b a := by
  refine Hb_induction (P := fun F => starSwap F ∈ Hb V b a) ?_ ?_ ?_ ?_ F hF
  · simp [starSwap]
  · intro F G hF hG; simp only [starSwap, map_add] at *; exact add_mem hF hG
  · intro c F hF
    have e : starSwap (c • F) = conj c • starSwap F := by
      simp only [starSwap, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.rename_C,
        MvPolynomial.map_C]
    rw [e]; exact Submodule.smul_mem _ _ hF
  · intro d hd
    rw [starSwap, MvPolynomial.rename_monomial, MvPolynomial.map_monomial, map_one, Hb,
      MvPolynomial.mem_weightedHomogeneousSubmodule]
    refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    rw [weight_bw] at hd ⊢
    simp only [Prod.mk.injEq] at hd ⊢
    have hl : ∀ j, (Finsupp.mapDomain Sum.swap d) (Sum.inl j) = d (Sum.inr j) := fun j =>
      Finsupp.mapDomain_apply_of_injective Sum.swap_leftInverse.injective d (Sum.inr j)
    have hr : ∀ j, (Finsupp.mapDomain Sum.swap d) (Sum.inr j) = d (Sum.inl j) := fun j =>
      Finsupp.mapDomain_apply_of_injective Sum.swap_leftInverse.injective d (Sum.inl j)
    simp only [hl, hr]
    exact ⟨hd.2, hd.1⟩

theorem starSwap_mem_Hs {a b : ℕ} {F : MvPolynomial (Var V) ℂ} (hF : F ∈ Hs V a b) :
    starSwap F ∈ Hs V a b := by
  rw [Hs, Submodule.mem_sup] at hF
  obtain ⟨F₁, h₁, F₂, h₂, rfl⟩ := hF
  have e : starSwap (F₁ + F₂) = starSwap F₂ + starSwap F₁ := by
    simp only [starSwap, map_add]; abel
  rw [e]
  exact Submodule.add_mem_sup (starSwap_mem h₂) (starSwap_mem h₁)

end PansuC2.Spectrum
