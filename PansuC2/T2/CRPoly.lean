/-
T2, step R2 (polynomials): **the action of the CR sub-Laplacian on polynomials in `(z, z̄)`**.

With unitary coordinates `z_j(x) = ⟪b_j, x⟫_ℂ` (`b` an orthonormal basis of `V`), the monomials
`mono s t = Π_i z_{s_i} · Π_i conj(z_{t_i})` of bidegree `(p, q)` span the spaces `Poly D`
(total degree `≤ D`). Main result (`aop_mono`): on all of `V`,
`Aop (mono s t) = λ_{p,q} mono s t − |x|² h`, `h ∈ Poly (p+q−1)`,
`λ_{p,q} = (p+q)(p+q+N−2) − (p−q)²` (`N = 2n`; `= 4pq + (2n−2)(p+q)`, the eigenvalue of `−Δ_b` on
bidegree `(p,q)`, CKL-JS Proposition 4.2, `Λ_{d,m}` with `d = p+q`, `m = p−q`).

The proof is by induction on the number of factors, using only first-order calculus: the
Hopf field acts by `T(mono) = i(p−q) mono`, and the round Casimir `RC = ½ Σ L_{ab}²` satisfies
`RC g = −k(k+N−2) g + |x|² h` for homogeneous `g` of degree `k` (Lagrange identity and Euler's
identity in the inductive step `g ↦ ℓ g`). The structure `Good` collects the inductive invariants.
-/
module

public import PansuC2.T2.CRForms

@[expose] public section

open Set Function Metric MeasureTheory Measure Filter Topology Complex
open scoped RealInnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace PansuC2.CR

open PansuC2.Sphere

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### Coordinates and monomials -/

/-- The unitary basis defining the coordinates. -/
def cb (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V :=
  stdOrthonormalBasis ℂ V

/-- The coordinate `z_j(x) = ⟪b_j, x⟫_ℂ`, as a real-linear map. -/
def zr (j : Fin (Module.finrank ℂ V)) : V →L[ℝ] ℂ := (innerSL ℂ (cb V j)).restrictScalars ℝ

/-- The conjugate coordinate `conj z_j`. -/
def zc (j : Fin (Module.finrank ℂ V)) : V →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (zr j)

@[simp] lemma zr_apply (j : Fin (Module.finrank ℂ V)) (x : V) :
    zr j x = inner ℂ (cb V j) x := rfl

@[simp] lemma zc_apply (j : Fin (Module.finrank ℂ V)) (x : V) :
    zc j x = conj (inner ℂ (cb V j) x) := rfl

lemma zr_I (j : Fin (Module.finrank ℂ V)) (x : V) : zr j (I • x) = I * (1 : ℤ) * zr j x := by
  simp [inner_smul_right]

lemma zc_I (j : Fin (Module.finrank ℂ V)) (x : V) : zc j (I • x) = I * (-1 : ℤ) * zc j x := by
  simp [inner_smul_right]

/-- The monomial `Π_i z_{s_i} · Π_i conj z_{t_i}` of bidegree `(p, q)`. -/
def mono {p q : ℕ} (s : Fin p → Fin (Module.finrank ℂ V)) (t : Fin q → Fin (Module.finrank ℂ V))
    (x : V) : ℂ :=
  (∏ i, zr (s i) x) * ∏ i, zc (t i) x

lemma mono_cons_left {p q : ℕ} (j : Fin (Module.finrank ℂ V)) (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)) :
    mono (V := V) (Fin.cons j s) t = fun x => zr j x * mono s t x := by
  funext x; simp only [mono, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

lemma mono_cons_right {p q : ℕ} (j : Fin (Module.finrank ℂ V)) (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)) :
    mono (V := V) s (Fin.cons j t) = fun x => zc j x * mono s t x := by
  funext x; simp only [mono, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

lemma mono_nil : mono (V := V) (Fin.elim0 : Fin 0 → _) (Fin.elim0 : Fin 0 → _) = fun _ => 1 := by
  funext x; simp [mono]

/-! ### The spaces `Poly D` -/

/-- The generating monomials of total degree `≤ D`. -/
def genSet (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (D : ℕ) : Set (V → ℂ) :=
  {f | ∃ (p q : ℕ) (s : Fin p → Fin (Module.finrank ℂ V)) (t : Fin q → Fin (Module.finrank ℂ V)),
    p + q ≤ D ∧ f = mono s t}

/-- Polynomials in `(z, z̄)` of total degree `≤ D`. -/
def Poly (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (D : ℕ) : Submodule ℂ (V → ℂ) :=
  Submodule.span ℂ (genSet V D)

lemma mono_mem_Poly {p q D : ℕ} (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)) (h : p + q ≤ D) : mono s t ∈ Poly V D :=
  Submodule.subset_span ⟨p, q, s, t, h, rfl⟩

lemma Poly_mono {D D' : ℕ} (h : D ≤ D') : Poly V D ≤ Poly V D' :=
  Submodule.span_mono fun _ ⟨p, q, s, t, hpq, hf⟩ => ⟨p, q, s, t, hpq.trans h, hf⟩

lemma one_mem_Poly (D : ℕ) : (fun _ : V => (1 : ℂ)) ∈ Poly V D := by
  rw [← mono_nil]; exact mono_mem_Poly _ _ (by omega)

/-- Multiplication by a function maps spans of generators as soon as it maps generators. -/
lemma mul_mem_of_gen {ℓ : V → ℂ} {D D' : ℕ}
    (hgen : ∀ f ∈ genSet V D, (fun x => ℓ x * f x) ∈ Poly V D') {f : V → ℂ} (hf : f ∈ Poly V D) :
    (fun x => ℓ x * f x) ∈ Poly V D' := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact hgen f hf
  | zero => convert (Poly V D').zero_mem using 1; funext x; simp
  | add f g _ _ hf hg =>
    have := (Poly V D').add_mem hf hg
    convert this using 1; funext x; simp [mul_add]
  | smul c f _ hf =>
    have := (Poly V D').smul_mem c hf
    convert this using 1; funext x; simp; ring

lemma mul_zr_mem (j : Fin (Module.finrank ℂ V)) {D : ℕ} {f : V → ℂ} (hf : f ∈ Poly V D) :
    (fun x => zr j x * f x) ∈ Poly V (D + 1) := by
  refine mul_mem_of_gen (fun f ⟨p, q, s, t, h, hf⟩ => ?_) hf
  subst hf
  rw [← mono_cons_left]
  exact mono_mem_Poly _ _ (by omega)

lemma mul_zc_mem (j : Fin (Module.finrank ℂ V)) {D : ℕ} {f : V → ℂ} (hf : f ∈ Poly V D) :
    (fun x => zc j x * f x) ∈ Poly V (D + 1) := by
  refine mul_mem_of_gen (fun f ⟨p, q, s, t, h, hf⟩ => ?_) hf
  subst hf
  rw [← mono_cons_right]
  exact mono_mem_Poly _ _ (by omega)

lemma contDiff_mono {p q : ℕ} (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)) : ContDiff ℝ ∞ (mono (V := V) s t) := by
  unfold mono
  exact (contDiff_prod fun i _ => (zr (s i)).contDiff).mul
    (contDiff_prod fun i _ => (zc (t i)).contDiff)

lemma contDiff_of_mem_Poly {D : ℕ} {f : V → ℂ} (hf : f ∈ Poly V D) : ContDiff ℝ ∞ f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, q, s, t, _, rfl⟩ := hf
    exact contDiff_mono s t
  | zero => exact contDiff_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact contDiff_const.smul hf

/-! ### Calculus of `rot` -/

lemma rot_add (M : V →L[ℝ] V) {f g : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : rot M (fun y => f y + g y) x = rot M f x + rot M g x := by
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  simp only [rot]
  rw [h.fderiv]
  rfl

lemma rot_const_mul (M : V →L[ℝ] V) (c : ℂ) {f : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x) :
    rot M (fun y => c * f y) x = c * rot M f x := by
  simp only [rot]
  rw [fderiv_const_mul hf]
  simp

lemma rot_mul' (M : V →L[ℝ] V) {f g : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    rot M (fun y => f y * g y) x = rot M f x * g x + f x * rot M g x :=
  rot_mul hf hg

/-- `rot M (ℓ g) = (ℓ ∘ M) g + ℓ rot M g` as functions (`ℓ` real-linear, `g` differentiable). -/
lemma rot_clm_mul (M : V →L[ℝ] V) (ℓ : V →L[ℝ] ℂ) {g : V → ℂ} (hg : Differentiable ℝ g) :
    rot M (fun y => ℓ y * g y) = fun y => (ℓ.comp M) y * g y + ℓ y * rot M g y := by
  funext y
  rw [rot_mul' M ℓ.differentiableAt (hg y), rot_clm]
  rfl

lemma rot_const (M : V →L[ℝ] V) (c : ℂ) : rot M (fun _ : V => c) = fun _ => 0 := by
  funext x; simp [rot]

/-! ### The inductive invariants -/

/-- The inductive invariants of a homogeneous polynomial `g` of degree `k` and Hopf frequency `m`. -/
structure Good (k : ℕ) (m : ℤ) (g : V → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ g
  mem : g ∈ Poly V k
  dmem : ∀ v : V, (fun x => fderiv ℝ g x v) ∈ Poly V k
  euler : ∀ x, fderiv ℝ g x x = (k : ℂ) * g x
  hopf : ∀ x, rot Jr g x = I * (m : ℂ) * g x
  mabs : |m| ≤ k
  cas : ∃ h ∈ Poly V (k - 1), (k = 0 → h = 0) ∧ ∀ x, RC g x =
    -((k : ℂ) * ((k : ℂ) + (Module.finrank ℝ V : ℂ) - 2)) * g x + ((‖x‖ ^ 2 : ℝ) : ℂ) * h x

lemma good_one : Good (V := V) 0 0 (fun _ => 1) where
  smooth := contDiff_const
  mem := one_mem_Poly 0
  dmem v := by convert (Poly V 0).zero_mem using 1; funext x; simp
  euler x := by simp
  hopf x := by simp [rot]
  mabs := by simp
  cas := ⟨0, (Poly V _).zero_mem, fun _ => rfl, fun x => by simp [RC, rot_const]⟩

lemma fderiv_clm_mul (ℓ : V →L[ℝ] ℂ) {g : V → ℂ} (hg : Differentiable ℝ g) (x v : V) :
    fderiv ℝ (fun y => ℓ y * g y) x v = ℓ x * fderiv ℝ g x v + g x * ℓ v := by
  rw [fderiv_fun_mul ℓ.differentiableAt (hg x), ContinuousLinearMap.fderiv]
  simp

/-- Second rotation derivative of a product with a linear factor. -/
lemma rot_rot_clm_mul (M : V →L[ℝ] V) (ℓ : V →L[ℝ] ℂ) {g : V → ℂ} (hg : ContDiff ℝ ∞ g)
    (x : V) : rot M (rot M (fun y => ℓ y * g y)) x =
      ℓ (M (M x)) * g x + 2 * (ℓ (M x) * rot M g x) + ℓ x * rot M (rot M g) x := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hrd : Differentiable ℝ (rot M g) := (contDiff_rot_inf (M := M) hg).differentiable (by simp)
  rw [rot_clm_mul M ℓ hgd]
  rw [rot_add M (f := fun y => (ℓ.comp M) y * g y) (g := fun y => ℓ y * rot M g y)
    (((ℓ.comp M).differentiableAt).mul (hgd x)) (ℓ.differentiableAt.mul (hrd x)),
    rot_clm_mul M (ℓ.comp M) hgd, rot_clm_mul M ℓ hrd]
  simp only [ContinuousLinearMap.comp_apply]
  ring

/-- **The inductive step**: multiplying a `Good` polynomial by a coordinate (`σ = 1`) or a
conjugate coordinate (`σ = −1`). -/
theorem good_step {k : ℕ} {m : ℤ} {g : V → ℂ} (hg : Good k m g) (ℓ : V →L[ℝ] ℂ) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1)
    (hℓP : ∀ (D : ℕ) (f : V → ℂ), f ∈ Poly V D → (fun x => ℓ x * f x) ∈ Poly V (D + 1))
    (hℓJ : ∀ x, ℓ (I • x) = I * (σ : ℂ) * ℓ x) :
    Good (k + 1) (m + σ) (fun x => ℓ x * g x) := by
  have hgd : Differentiable ℝ g := hg.smooth.differentiable (by simp)
  refine ⟨ℓ.contDiff.mul hg.smooth, hℓP k g hg.mem, fun v => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · have e : (fun x => fderiv ℝ (fun y => ℓ y * g y) x v) =
        fun x => ℓ x * (fun x => fderiv ℝ g x v) x + ℓ v • g x := by
      funext x; rw [fderiv_clm_mul ℓ hgd]; simp; ring
    rw [e]
    exact (Poly V (k + 1)).add_mem (hℓP k _ (hg.dmem v))
      ((Poly V (k + 1)).smul_mem (ℓ v) (Poly_mono (by omega) hg.mem))
  · rw [fderiv_clm_mul ℓ hgd, hg.euler]; push_cast; ring
  · rw [rot_clm_mul Jr ℓ hgd]
    simp only [ContinuousLinearMap.comp_apply, Jr_apply, hℓJ, hg.hopf]
    push_cast; ring
  · have h1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    have := abs_add_le m σ
    have hm := hg.mabs
    push_cast; omega
  · obtain ⟨h, hmem, h0, hRC⟩ := hg.cas
    refine ⟨fun x => 2 * ∑ c, ℓ (rb V c) * fderiv ℝ g x (rb V c) + ℓ x * h x, ?_,
      fun h0 => absurd h0 (by omega), fun x => ?_⟩
    · refine (Poly V _).add_mem ?_ ?_
      · have : (fun x => 2 * ∑ c, ℓ (rb V c) * fderiv ℝ g x (rb V c)) =
            (2 : ℂ) • ∑ c, ℓ (rb V c) • (fun x => fderiv ℝ g x (rb V c)) := by
          funext x; simp [Finset.sum_apply]
        rw [this]
        refine (Poly V _).smul_mem _ (Submodule.sum_mem _ fun c _ => (Poly V _).smul_mem _ ?_)
        simpa using hg.dmem (rb V c)
      · rcases Nat.eq_zero_or_pos k with hk | hk
        · have := h0 hk
          subst this
          convert (Poly V _).zero_mem using 1; funext x; simp
        · have := hℓP (k - 1) h hmem
          rwa [Nat.sub_add_cancel hk] at this
    · have hsum : RC (fun y => ℓ y * g y) x =
          ℓ ((1 / 2 : ℝ) • ∑ a, ∑ b, Mab a b (Mab a b x)) * g x +
            2 * ((1 / 2 : ℂ) * ∑ a, ∑ b, ℓ (Mab a b x) * fderiv ℝ g x (Mab a b x)) +
              ℓ x * RC g x := by
        simp only [RC, rot_rot_clm_mul _ ℓ hg.smooth, map_smul, _root_.map_sum, Complex.real_smul]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [rot]
        push_cast
        ring
      rw [hsum, half_sum_rotSq, lagrange, hg.euler, hRC]
      simp only [map_smul, map_neg, Complex.real_smul]
      push_cast
      ring

lemma good_zr_step {k : ℕ} {m : ℤ} {g : V → ℂ} (hg : Good k m g) (j : Fin (Module.finrank ℂ V)) :
    Good (k + 1) (m + 1) (fun x => zr j x * g x) :=
  good_step hg (zr j) 1 (Or.inl rfl) (fun _ _ hf => mul_zr_mem j hf) (zr_I j)

lemma good_zc_step {k : ℕ} {m : ℤ} {g : V → ℂ} (hg : Good k m g) (j : Fin (Module.finrank ℂ V)) :
    Good (k + 1) (m - 1) (fun x => zc j x * g x) := by
  have h := good_step hg (zc j) (-1) (Or.inr rfl) (fun _ _ hf => mul_zc_mem j hf) (zc_I j)
  simpa [sub_eq_add_neg] using h

/-- Holomorphic monomials are `Good` of degree and frequency `p`. -/
theorem good_mono_left : ∀ (p : ℕ) (s : Fin p → Fin (Module.finrank ℂ V)),
    Good (V := V) p p (mono s (Fin.elim0 : Fin 0 → _))
  | 0, s => by
    rw [Subsingleton.elim s Fin.elim0, mono_nil]
    exact good_one
  | p + 1, s => by
    rw [← Fin.cons_self_tail s, mono_cons_left]
    have h := good_zr_step (good_mono_left p (Fin.tail s)) (s 0)
    push_cast at h ⊢
    exact h

/-- **Every monomial of bidegree `(p, q)` is `Good` of degree `p + q` and frequency `p − q`.** -/
theorem good_mono {p : ℕ} (s : Fin p → Fin (Module.finrank ℂ V)) :
    ∀ (q : ℕ) (t : Fin q → Fin (Module.finrank ℂ V)),
      Good (V := V) (p + q) ((p : ℤ) - q) (mono s t)
  | 0, t => by
    rw [Subsingleton.elim t Fin.elim0]
    simpa using good_mono_left p s
  | q + 1, t => by
    rw [← Fin.cons_self_tail t, mono_cons_right]
    have h := good_zc_step (good_mono s q (Fin.tail t)) (t 0)
    rw [show p + (q + 1) = p + q + 1 by omega]
    push_cast at h ⊢
    rw [show (p : ℤ) - ((q : ℤ) + 1) = p - q - 1 by ring]
    exact h

lemma rot_Jr_eq {k : ℕ} {m : ℤ} {g : V → ℂ} (hg : Good k m g) :
    rot Jr g = fun x => (I * (m : ℂ)) * g x := funext hg.hopf

/-- **`−Δ_b` on a `Good` polynomial**:
`Aop g = (k(k+N−2) − m²) g − |x|² h` with `h ∈ Poly (k−1)`. -/
theorem Good.aop {k : ℕ} {m : ℤ} {g : V → ℂ} (hg : Good k m g) :
    ∃ h ∈ Poly V (k - 1), ∀ x, Aop g x =
      ((k : ℂ) * ((k : ℂ) + (Module.finrank ℝ V : ℂ) - 2) - (m : ℂ) ^ 2) * g x -
        ((‖x‖ ^ 2 : ℝ) : ℂ) * h x := by
  obtain ⟨h, hmem, -, hRC⟩ := hg.cas
  refine ⟨h, hmem, fun x => ?_⟩
  have hgd : Differentiable ℝ g := hg.smooth.differentiable (by simp)
  rw [Aop, hRC, rot_Jr_eq hg, rot_const_mul Jr _ (hgd x), hg.hopf]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Linearity of `Aop` and its action on `Poly D` -/

lemma rot_add_fun (M : V →L[ℝ] V) {f g : V → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : rot M (fun y => f y + g y) = fun y => rot M f y + rot M g y :=
  funext fun _ => rot_add M (hf _) (hg _)

lemma rot_const_mul_fun (M : V →L[ℝ] V) (c : ℂ) {f : V → ℂ} (hf : Differentiable ℝ f) :
    rot M (fun y => c * f y) = fun y => c * rot M f y :=
  funext fun _ => rot_const_mul M c (hf _)

lemma rot_rot_add (M : V →L[ℝ] V) {f g : V → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : V) : rot M (rot M (fun y => f y + g y)) x =
      rot M (rot M f) x + rot M (rot M g) x := by
  rw [rot_add_fun M (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
  exact rot_add M ((contDiff_rot_two hf).differentiable one_ne_zero x)
    ((contDiff_rot_two hg).differentiable one_ne_zero x)

lemma rot_rot_const_mul (M : V →L[ℝ] V) (c : ℂ) {f : V → ℂ} (hf : ContDiff ℝ 2 f) (x : V) :
    rot M (rot M (fun y => c * f y)) x = c * rot M (rot M f) x := by
  rw [rot_const_mul_fun M c (hf.differentiable (by norm_num))]
  exact rot_const_mul M c ((contDiff_rot_two hf).differentiable one_ne_zero x)

lemma Aop_add {f g : V → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : V) :
    Aop (fun y => f y + g y) x = Aop f x + Aop g x := by
  simp only [Aop, RC, rot_rot_add _ hf hg, Finset.sum_add_distrib]
  ring

lemma Aop_const_mul (c : ℂ) {f : V → ℂ} (hf : ContDiff ℝ 2 f) (x : V) :
    Aop (fun y => c * f y) x = c * Aop f x := by
  simp only [Aop, RC, rot_rot_const_mul _ c hf, ← Finset.mul_sum]
  ring

lemma Aop_zero (x : V) : Aop (fun _ : V => (0 : ℂ)) x = 0 := by
  simp [Aop, RC, rot_const]

lemma contDiff_two_of_mem_Poly {D : ℕ} {f : V → ℂ} (hf : f ∈ Poly V D) : ContDiff ℝ 2 f :=
  (contDiff_of_mem_Poly hf).of_le (by simp)

/-- **`Aop` maps `Poly D` into itself on the unit sphere.** -/
theorem Aop_mem_Poly {D : ℕ} {f : V → ℂ} (hf : f ∈ Poly V D) :
    ∃ g ∈ Poly V D, ∀ x : V, ‖x‖ = 1 → Aop f x = g x := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, q, s, t, hpq, rfl⟩ := hf
    obtain ⟨h, hmem, hA⟩ := (good_mono s q t).aop
    refine ⟨fun x => ((((p + q : ℕ) : ℂ) * (((p + q : ℕ) : ℂ) + (Module.finrank ℝ V : ℂ) - 2) -
      (((p : ℤ) - q : ℤ) : ℂ) ^ 2)) • mono s t x - h x, ?_, fun x hx => ?_⟩
    · exact (Poly V D).sub_mem ((Poly V D).smul_mem _ (mono_mem_Poly s t hpq))
        (Poly_mono (by omega) hmem)
    · rw [hA x, hx]; simp
  | zero => exact ⟨0, (Poly V D).zero_mem, fun x _ => Aop_zero x⟩
  | add f g hf hg ihf ihg =>
    obtain ⟨F, hF, hFe⟩ := ihf
    obtain ⟨G, hG, hGe⟩ := ihg
    refine ⟨F + G, (Poly V D).add_mem hF hG, fun x hx => ?_⟩
    rw [show f + g = fun y => f y + g y from rfl,
      Aop_add (contDiff_two_of_mem_Poly hf) (contDiff_two_of_mem_Poly hg), hFe x hx, hGe x hx]
    rfl
  | smul c f hf ih =>
    obtain ⟨F, hF, hFe⟩ := ih
    refine ⟨c • F, (Poly V D).smul_mem c hF, fun x hx => ?_⟩
    rw [show c • f = fun y => c * f y from rfl, Aop_const_mul c (contDiff_two_of_mem_Poly hf),
      hFe x hx]
    rfl

/-- The eigenvalue of `−Δ_b` on bidegree `(p, q)`: `λ = (p+q)(p+q+N−2) − (p−q)²`. -/
def lam (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (p q : ℕ) : ℝ :=
  ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) + (Module.finrank ℝ V : ℝ) - 2) - ((p : ℝ) - q) ^ 2

lemma lam_eq (p q : ℕ) :
    lam V p q = 4 * p * q + (2 * (Module.finrank ℂ V : ℝ) - 2) * (p + q) := by
  rw [lam, finrank_real_of_complex]; push_cast; ring

/-- `λ_{p,q} ≥ (2n−2)(p+q)`. -/
lemma lam_ge (p q : ℕ) (hn : 1 ≤ Module.finrank ℂ V) :
    (2 * (Module.finrank ℂ V : ℝ) - 2) * (p + q) ≤ lam V p q := by
  rw [lam_eq]
  have : (0 : ℝ) ≤ 4 * p * q := by positivity
  linarith

/-- **Graded action**: on the unit sphere, `Aop (mono) = λ_{p,q} mono − h` with
`h ∈ Poly (p+q−1)`. -/
theorem Aop_mono_sphere {p q : ℕ} (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)) :
    ∃ h ∈ Poly V (p + q - 1), ∀ x : V, ‖x‖ = 1 →
      Aop (mono s t) x = (lam V p q : ℂ) * mono s t x - h x := by
  obtain ⟨h, hmem, hA⟩ := (good_mono s q t).aop
  refine ⟨h, hmem, fun x hx => ?_⟩
  rw [hA x, hx, lam]
  push_cast
  ring

/-! ### Finiteness, products, conjugation -/

lemma genSet_finite (D : ℕ) : (genSet V D).Finite := by
  have : genSet V D ⊆ ⋃ p ∈ Finset.range (D + 1), ⋃ q ∈ Finset.range (D + 1),
      Set.range (fun st : (Fin p → Fin (Module.finrank ℂ V)) × (Fin q → Fin (Module.finrank ℂ V)) =>
        mono (V := V) st.1 st.2) := by
    rintro f ⟨p, q, s, t, h, rfl⟩
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_range]
    exact ⟨p, by omega, q, by omega, (s, t), rfl⟩
  refine Set.Finite.subset ?_ this
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun p _ =>
    Set.Finite.biUnion (Finset.finite_toSet _) fun q _ => Set.finite_range _

lemma mono_mul {p q p' q' : ℕ} (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)) (s' : Fin p' → Fin (Module.finrank ℂ V))
    (t' : Fin q' → Fin (Module.finrank ℂ V)) :
    (fun x => mono (V := V) s t x * mono s' t' x) = mono (Fin.append s s') (Fin.append t t') := by
  funext x
  simp only [mono, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

lemma mul_mem_Poly {k l : ℕ} {f g : V → ℂ} (hf : f ∈ Poly V k) (hg : g ∈ Poly V l) :
    (fun x => f x * g x) ∈ Poly V (k + l) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, q, s, t, hpq, rfl⟩ := hf
    have : (fun x => mono s t x * g x) ∈ Poly V (k + l) := by
      refine mul_mem_of_gen (D := l) (D' := k + l) (fun g' ⟨p', q', s', t', h', hg'⟩ => ?_) hg
      subst hg'
      rw [mono_mul s t s' t']
      exact mono_mem_Poly _ _ (by omega)
    exact this
  | zero => convert (Poly V (k + l)).zero_mem using 1; funext x; simp
  | add f f' _ _ hf hf' =>
    convert (Poly V (k + l)).add_mem hf hf' using 1; funext x; simp [add_mul]
  | smul c f _ hf =>
    convert (Poly V (k + l)).smul_mem c hf using 1; funext x; simp; ring

lemma star_mono {p q : ℕ} (s : Fin p → Fin (Module.finrank ℂ V))
    (t : Fin q → Fin (Module.finrank ℂ V)) :
    (fun x => star (mono (V := V) s t x)) = mono t s := by
  funext x
  simp [mono, star_prod, mul_comm]

lemma star_mem_Poly {k : ℕ} {f : V → ℂ} (hf : f ∈ Poly V k) :
    (fun x => star (f x)) ∈ Poly V k := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, q, s, t, hpq, rfl⟩ := hf
    rw [star_mono]
    exact mono_mem_Poly _ _ (by omega)
  | zero => convert (Poly V k).zero_mem using 1; funext x; simp
  | add f f' _ _ hf hf' =>
    convert (Poly V k).add_mem hf hf' using 1; funext x; simp
  | smul c f _ hf =>
    convert (Poly V k).smul_mem (star c) hf using 1; funext x; simp

lemma zr_mem_Poly (j : Fin (Module.finrank ℂ V)) : (fun x => zr j x) ∈ Poly V 1 := by
  have h := mul_zr_mem j (one_mem_Poly (V := V) 0)
  simpa using h

lemma zr_separates {x y : V} (h : x ≠ y) : ∃ j, zr j x ≠ zr j y := by
  by_contra hc
  push_neg at hc
  apply h
  rw [← (cb V).sum_repr' x, ← (cb V).sum_repr' y]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hc j
  simp only [zr_apply] at this
  rw [this]

end PansuC2.CR
