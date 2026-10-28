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

/-- Sanity check: the group is not abelian, the commutator is vertical:
`p q = q p · (0, 2 ω(p,q))`. -/
lemma mul_comm_defect (p q : Heis V) : (p * q).t - (q * p).t = 2 * ω p.z q.z := by
  simp [ω_antisymm q.z p.z]; ring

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

/-- Inverse of `frame`: the coordinate vector with given frame coordinates. -/
def ofFrame (p : Heis V) (w : V × ℝ) : V × ℝ := (w.1, w.2 - rip (I • p.z) w.1)

lemma frame_ofFrame (p : Heis V) (w : V × ℝ) : frame p (ofFrame p w) = w := by
  simp [frame, ofFrame, Θ]

lemma ofFrame_frame (p : Heis V) (v : V × ℝ) : ofFrame p (frame p v) = v := by
  simp [frame, ofFrame, Θ]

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

/-- `X_j = ∂_{x_j} + y_j ∂_t` in coordinates (the conventions for ℍⁿ). -/
def Xj (j : Fin n) (p : Heis (EuclideanSpace ℂ (Fin n))) : EuclideanSpace ℂ (Fin n) × ℝ :=
  (EuclideanSpace.single j 1, (p.z j).im)

/-- `Y_j = ∂_{y_j} − x_j ∂_t` in coordinates (the conventions for ℍⁿ). -/
def Yj (j : Fin n) (p : Heis (EuclideanSpace ℂ (Fin n))) : EuclideanSpace ℂ (Fin n) × ℝ :=
  (EuclideanSpace.single j I, -(p.z j).re)

/-- `X_j` is the left-invariant field equal to `∂_{x_j}` at the origin. -/
lemma Xj_leftInvariant (j : Fin n) (p : Heis (EuclideanSpace ℂ (Fin n))) :
    dL p (EuclideanSpace.single j 1, 0) = Xj j p := by
  simp [dL, Xj, ω_euclidean_single]

/-- `Y_j` is the left-invariant field equal to `∂_{y_j}` at the origin. -/
lemma Yj_leftInvariant (j : Fin n) (p : Heis (EuclideanSpace ℂ (Fin n))) :
    dL p (EuclideanSpace.single j I, 0) = Yj j p := by
  simp [dL, Yj, ω_euclidean_single]

/-- `X_j, Y_j` are horizontal (`Θ = 0`), with frame coordinates `e_j` and `i e_j`:
in the identification `𝒟 ≅ ℂⁿ`, `J X_j = Y_j`. -/
lemma frame_Xj (j : Fin n) (p : Heis (EuclideanSpace ℂ (Fin n))) :
    frame p (Xj j p) = (EuclideanSpace.single j 1, 0) := by
  rw [← Xj_leftInvariant]
  have := frame_dL p 1 (EuclideanSpace.single j 1, 0)
  simp only [mul_one] at this
  rw [this]; simp [frame, Θ]

lemma frame_Yj (j : Fin n) (p : Heis (EuclideanSpace ℂ (Fin n))) :
    frame p (Yj j p) = (EuclideanSpace.single j I, 0) := by
  rw [← Yj_leftInvariant]
  have := frame_dL p 1 (EuclideanSpace.single j I, 0)
  simp only [mul_one] at this
  rw [this]; simp [frame, Θ]

end Frame

/-! ### Lie bracket of left-invariant horizontal fields -/

/-- The left-invariant field with frame coordinates `(X, 0)`, in coordinates on `V × ℝ`. -/
def liField (X : V) (q : V × ℝ) : V × ℝ := (X, ω q.1 X)

/-- The Lie bracket of two vector fields on `V × ℝ`, `[A,B] = DB·A − DA·B`. -/
def bracket (A B : V × ℝ → V × ℝ) (q : V × ℝ) : V × ℝ :=
  fderiv ℝ B q (A q) - fderiv ℝ A q (B q)

/-- The continuous ℝ-linear map `q ↦ (0, ω(q.1, X))`. -/
def liLin (X : V) : (V × ℝ) →L[ℝ] (V × ℝ) :=
  ContinuousLinearMap.prod 0
    (Complex.imCLM.comp (((innerSL ℂ X).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ V ℝ)))

lemma liField_eq (X : V) : liField X = fun q => ((X, 0) : V × ℝ) + liLin X q := by
  funext q; simp [liField, liLin, ω]

lemma fderiv_liField (X : V) (q : V × ℝ) : fderiv ℝ (liField X) q = liLin X := by
  rw [liField_eq]
  rw [fderiv_const_add]
  exact (liLin X).fderiv

/-- `[X̃, Ỹ] = −2⟨JX,Y⟩ T` for left-invariant horizontal fields (proof of the horizontal shape operator of a level set). -/
lemma bracket_liField (X Y : V) (q : V × ℝ) :
    bracket (liField X) (liField Y) q = (0, -2 * rip (I • X) Y) := by
  simp only [bracket, fderiv_liField]
  simp only [liLin, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, liField, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_restrictScalars',
    innerSL_apply_apply, Complex.imCLM_apply, zero_apply, Prod.mk_sub_mk, sub_zero]
  have h1 : (inner ℂ Y X).im = ω X Y := rfl
  have h2 : (inner ℂ X Y).im = ω Y X := rfl
  rw [h1, h2, ω_antisymm Y X, ω_eq_neg_rip_I]
  ext <;> simp; ring

/-- In particular `[X_j, Y_j] = −2T` (the conventions for ℍⁿ, "Conventions"). -/
lemma bracket_Xj_Yj {n : ℕ} (j : Fin n) (q : EuclideanSpace ℂ (Fin n) × ℝ) :
    bracket (liField (EuclideanSpace.single j 1)) (liField (EuclideanSpace.single j I)) q = (0, -2) := by
  rw [bracket_liField]
  simp [rip_smul_left, EuclideanSpace.inner_single_left]

/-- The coordinate field `liField X` is the left translate of `X` (consistency with `dL`). -/
lemma liField_eq_dL (X : V) (p : Heis V) : liField X (toProd p) = dL p (X, 0) := by
  simp [liField, dL, toProd]

/-! ### Dilation field -/

/-- The dilation field `Dil = Σ (x_j ∂_{x_j} + y_j ∂_{y_j}) + 2t ∂_t` in coordinates
(the dilation field D). -/
def Dil (p : Heis V) : V × ℝ := (p.z, 2 * p.t)

/-- `Dil` generates the dilations `δ_{e^τ}`. -/
lemma hasDerivAt_dil_exp (p : Heis V) :
    HasDerivAt (fun τ : ℝ => toProd (dil (Real.exp τ) p)) (Dil p) 0 := by
  simp only [toProd, dil, Dil]
  refine HasDerivAt.prodMk ?_ ?_
  · have h1 : HasDerivAt (fun τ : ℝ => ((Real.exp τ : ℝ) : ℂ)) ((Real.exp 0 : ℝ) : ℂ) 0 :=
      (Real.hasDerivAt_exp 0).ofReal_comp
    have := h1.smul_const p.z
    simpa using this
  · have h1 := ((Real.hasDerivAt_exp 0).pow 2).mul_const p.t
    refine HasDerivAt.congr_deriv h1 ?_
    simp

/-- The frame coordinates of `Dil` at `(z,t)` are `(z, 2t)`: horizontal part `z`, vertical part `2t`
(the dilation field D). -/
lemma frame_Dil (p : Heis V) : frame p (Dil p) = (p.z, 2 * p.t) := by
  simp [frame, Dil, Θ, rip_I_self]

/-- The dilation field about `a`: generator of `τ ↦ a · δ_{e^τ}(a⁻¹ · x)` (the test field). -/
def DilAt (a x : Heis V) : V × ℝ := dL a (Dil (a⁻¹ * x))

lemma hasDerivAt_DilAt (a x : Heis V) :
    HasDerivAt (fun τ : ℝ => toProd (a * dil (Real.exp τ) (a⁻¹ * x))) (DilAt a x) 0 := by
  -- `a * q` is affine in the coordinates of `q`
  have hq := hasDerivAt_dil_exp (a⁻¹ * x)
  have h : (fun τ : ℝ => toProd (a * dil (Real.exp τ) (a⁻¹ * x))) =
      fun τ => (fun w : V × ℝ => (a.z + w.1, a.t + w.2 + ω a.z w.1))
        (toProd (dil (Real.exp τ) (a⁻¹ * x))) := by
    funext τ; simp [toProd]
  rw [h]
  have hL : HasFDerivAt (fun w : V × ℝ => (a.z + w.1, a.t + w.2 + ω a.z w.1))
      (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ V ℝ)
        (ContinuousLinearMap.snd ℝ V ℝ -
          Complex.imCLM.comp (((innerSL ℂ a.z).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ V ℝ))))
      (toProd (dil (Real.exp 0) (a⁻¹ * x))) := by
    have e : (fun w : V × ℝ => (a.z + w.1, a.t + w.2 + ω a.z w.1)) = fun w => (a.z, a.t) +
        (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ V ℝ)
          (ContinuousLinearMap.snd ℝ V ℝ -
            Complex.imCLM.comp (((innerSL ℂ a.z).restrictScalars ℝ).comp
              (ContinuousLinearMap.fst ℝ V ℝ)))) w := by
      funext w; ext
      · simp
      · simp [ω, im_inner_comm w.1 a.z]; ring
    rw [e]
    exact (ContinuousLinearMap.hasFDerivAt _).const_add _
  refine HasDerivAt.congr_deriv (hL.comp_hasDerivAt (0 : ℝ) hq) ?_
  have hn : ((‖a.z‖ : ℂ) ^ 2).im = 0 := by norm_cast
  simp only [DilAt, dL, Dil, ω, mul_z, mul_t, inv_z, inv_t]
  simp [im_inner_comm _ a.z, inner_add_right, inner_neg_right, inner_add_left, inner_neg_left]
  rw [hn]; ring

/-- The frame coordinates of `Dil_a` at `x` are those of `Dil` at `a⁻¹ x`. -/
lemma frame_DilAt (a x : Heis V) : frame x (DilAt a x) = ((a⁻¹ * x).z, 2 * (a⁻¹ * x).t) := by
  have h : a * (a⁻¹ * x) = x := by group
  have := frame_dL a (a⁻¹ * x) (Dil (a⁻¹ * x))
  rw [h] at this
  rw [DilAt, this, frame_Dil]

end Heis

end PansuC2
