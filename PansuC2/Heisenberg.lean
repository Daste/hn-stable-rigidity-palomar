/-
The Heisenberg group `ℍⁿ = ℂⁿ × ℝ` .

* group law `(z,t)·(w,s) = (z+w, t+s+Im Σ z_j \bar w_j)`;
* dilations `δ_r(z,t) = (rz, r²t)`;
* tangent vectors are coordinate vectors `(ż,ṫ) ∈ V × ℝ`; the contact form is
  `Θ = dt − Σ(y_j dx_j − x_j dy_j)`, i.e. `Θ_{(z,t)}(ż,ṫ) = ṫ + ⟨Jz,ż⟩` (proof of CKL-RIG Proposition 2.1);
* the frame coordinates of `(ż,ṫ)` at `p` are `(ż, Θ_p(ż,ṫ))` (horizontal part, `T`-component),
  and `g₁` is the Euclidean metric in frame coordinates.
-/
module

public import PansuC2.Basic

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A point `(z,t)` of the Heisenberg group. -/
@[ext] structure Heis (V : Type*) where
  z : V
  t : ℝ

namespace Heis

instance : Mul (Heis V) := ⟨fun p q => ⟨p.z + q.z, p.t + q.t + ω p.z q.z⟩⟩
instance : One (Heis V) := ⟨⟨0, 0⟩⟩
instance : Inv (Heis V) := ⟨fun p => ⟨-p.z, -p.t⟩⟩

@[simp] lemma mul_z (p q : Heis V) : (p * q).z = p.z + q.z := rfl
@[simp] lemma mul_t (p q : Heis V) : (p * q).t = p.t + q.t + ω p.z q.z := rfl
@[simp] lemma one_z : (1 : Heis V).z = 0 := rfl
@[simp] lemma one_t : (1 : Heis V).t = 0 := rfl
@[simp] lemma inv_z (p : Heis V) : (p⁻¹).z = -p.z := rfl
@[simp] lemma inv_t (p : Heis V) : (p⁻¹).t = -p.t := rfl

instance : Group (Heis V) where
  mul_assoc p q r := by
    ext
    · simp [add_assoc]
    · simp [ω_add_left, ω_add_right]; ring
  one_mul p := by ext <;> simp [ω_zero_left]
  mul_one p := by ext <;> simp [ω_zero_right]
  inv_mul_cancel p := by ext <;> simp [ω_neg_left, ω_self]

/-- Dilations `δ_r(z,t) = (rz, r²t)`. -/
def dil (r : ℝ) (p : Heis V) : Heis V := ⟨(r : ℂ) • p.z, r ^ 2 * p.t⟩

/-- Dilations are group homomorphisms. -/
lemma dil_mul (r : ℝ) (p q : Heis V) : dil r (p * q) = dil r p * dil r q := by
  ext
  · simp [dil, smul_add]
  · simp [dil, ω_rsmul_left, ω_rsmul_right]; ring

lemma dil_dil (r s : ℝ) (p : Heis V) : dil r (dil s p) = dil (r * s) p := by
  ext
  · show ((r:ℂ) • ((s:ℂ) • p.z)) = ((r*s : ℝ) : ℂ) • p.z
    rw [smul_smul]; push_cast; ring_nf
  · simp [dil]; ring

lemma dil_one (p : Heis V) : dil 1 p = p := by ext <;> simp [dil]

/-! ### Tangent vectors and the frame -/

/-- The contact form: `Θ_p(ż,ṫ) = ṫ + ⟨Jz,ż⟩` for `p = (z,t)`. -/
def Θ (p : Heis V) (v : V × ℝ) : ℝ := v.2 + rip (I • p.z) v.1

/-- Frame coordinates `(horizontal part, T-component)` of a coordinate tangent vector. -/
def frame (p : Heis V) (v : V × ℝ) : V × ℝ := (v.1, Θ p v)

/-- The `g₁` pairing of a vector `N = (N_H, N_T)` given in frame coordinates with a coordinate
tangent vector `v` at `p`. -/
def g1pair (p : Heis V) (N : V × ℝ) (v : V × ℝ) : ℝ := rip N.1 v.1 + N.2 * Θ p v

/-- `g₁` inner product of two coordinate tangent vectors at `p`. -/
def g1 (p : Heis V) (v w : V × ℝ) : ℝ := rip v.1 w.1 + Θ p v * Θ p w

/-- The coordinates of `p` as an element of `V × ℝ`. -/
def toProd (p : Heis V) : V × ℝ := (p.z, p.t)

/-- The straight line through `p` with coordinate velocity `v`. -/
def line (p : Heis V) (v : V × ℝ) (s : ℝ) : Heis V := ⟨p.z + s • v.1, p.t + s * v.2⟩

/-- The differential of the left translation `L_a` (which is affine in coordinates). -/
def dL (a : Heis V) (v : V × ℝ) : V × ℝ := (v.1, v.2 + ω a.z v.1)

/-- `dL a v` is the derivative of `s ↦ a · (p + s v)`. -/
lemma hasDerivAt_mul_line (a p : Heis V) (v : V × ℝ) :
    HasDerivAt (fun s : ℝ => toProd (a * line p v s)) (dL a v) 0 := by
  have h : (fun s : ℝ => toProd (a * line p v s)) =
      fun s => toProd (a * p) + s • dL a v := by
    funext s
    simp only [toProd, line, mul_z, mul_t, dL, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    ext
    · simp; abel
    · simp [ω_add_right, ω_rsmul_right]; ring
  rw [h]
  have := ((hasDerivAt_id (0 : ℝ)).smul_const (dL a v)).const_add (toProd (a * p))
  simpa using this

/-- Left translations preserve the frame coordinates of tangent vectors
(the reconstructed centre: "left translations are isometries of `g₁` that preserve the frame"). -/
lemma frame_dL (a p : Heis V) (v : V × ℝ) : frame (a * p) (dL a v) = frame p v := by
  simp only [frame, dL, Θ, mul_z, Prod.mk.injEq, true_and]
  rw [smul_add, rip_add_left, ω_eq_neg_rip_I]; ring

lemma g1pair_dL (a p : Heis V) (N v : V × ℝ) : g1pair (a * p) N (dL a v) = g1pair p N v := by
  have := congrArg Prod.snd (frame_dL a p v)
  simp only [frame] at this
  unfold g1pair; rw [this]; rfl

/-! ### The frame `X_j, Y_j, T` on `ℂⁿ` -/

section Frame
variable {n : ℕ}

end Frame

/-! ### Lie bracket of left-invariant horizontal fields -/

/-! ### Dilation field -/

/-- The dilation field `Dil = Σ (x_j ∂_{x_j} + y_j ∂_{y_j}) + 2t ∂_t` in coordinates
(the dilation field D). -/
def Dil (p : Heis V) : V × ℝ := (p.z, 2 * p.t)

/-- The frame coordinates of `Dil` at `(z,t)` are `(z, 2t)`: horizontal part `z`, vertical part `2t`
(the dilation field D). -/
lemma frame_Dil (p : Heis V) : frame p (Dil p) = (p.z, 2 * p.t) := by
  simp [frame, Dil, Θ, rip_I_self]

/-- The dilation field about `a`: generator of `τ ↦ a · δ_{e^τ}(a⁻¹ · x)` (the test field). -/
def DilAt (a x : Heis V) : V × ℝ := dL a (Dil (a⁻¹ * x))

/-- The frame coordinates of `Dil_a` at `x` are those of `Dil` at `a⁻¹ x`. -/
lemma frame_DilAt (a x : Heis V) : frame x (DilAt a x) = ((a⁻¹ * x).z, 2 * (a⁻¹ * x).t) := by
  have h : a * (a⁻¹ * x) = x := by group
  have := frame_dL a (a⁻¹ * x) (Dil (a⁻¹ * x))
  rw [h] at this
  rw [DilAt, this, frame_Dil]

end Heis

end PansuC2
