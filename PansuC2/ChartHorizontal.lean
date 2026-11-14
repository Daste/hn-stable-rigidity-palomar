/-
Horizontal derivatives along a chart: `horD`, the tangential projection `projT`, the vector `a`
(`aFun`) and the perimeter flux field `pVec` (setting of CKL-JS §2 and CKL-RIG §2).
-/
module

public import PansuC2.ChartDivergence
public import PansuC2.ChartPartition

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff
open Matrix (vecCons)

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

/-- `(0, −⟨J u_z, X⟩)`: the derivative of `hor(p, X)` in the point `p` along `u`. -/
def horD (u : V × ℝ) (X : V) : V × ℝ := ((0 : V), -rip (I • u.1) X)

omit [FiniteDimensional ℂ V] in
lemma Θc_horD (p u : V × ℝ) (X : V) : Θc p (horD u X) = -rip (I • u.1) X := by
  simp [Θc, horD]

/-! ### The endomorphism `T_L = D⁻¹ ∘ π ∘ L` -/

section ProjT

variable (D : E →ₗ[ℝ] V × ℝ) (hinj : Function.Injective D) (ℓ : (V × ℝ) →ₗ[ℝ] ℝ) (n0 : V × ℝ)
  (hr : LinearMap.range D = LinearMap.ker ℓ) (hn : ℓ n0 = 1)

/-- `T_L = D⁻¹ ∘ π ∘ L`, `π = id − ℓ(·) n₀`. -/
def projT (L : E →ₗ[ℝ] V × ℝ) : E →ₗ[ℝ] E :=
  (LinearEquiv.ofInjective D hinj).symm.toLinearMap ∘ₗ
    (((LinearMap.id - ℓ.smulRight n0) ∘ₗ L).codRestrict (LinearMap.range D) fun v => by
      rw [hr, LinearMap.mem_ker]
      simp [hn])

omit [FiniteDimensional ℂ V] in
lemma projT_spec (L : E →ₗ[ℝ] V × ℝ) (v : E) :
    D (projT D hinj ℓ n0 hr hn L v) = L v - ℓ (L v) • n0 := by
  simp only [projT, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [← LinearEquiv.ofInjective_apply (h := hinj), LinearEquiv.apply_symm_apply]
  simp

end ProjT

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- `Σ_k det[L b_k, ∂φ, n₀ (slot k)] = −det[n₀, ∂φ] tr T_L`. -/
lemma sum_detCol_update_n0 (D : E →ₗ[ℝ] V × ℝ) (hinj : Function.Injective D)
    (ℓ : (V × ℝ) →ₗ[ℝ] ℝ) (n0 : V × ℝ) (hr : LinearMap.range D = LinearMap.ker ℓ)
    (hn : ℓ n0 = 1) (L : E →ₗ[ℝ] V × ℝ) :
    ∑ k, detCol (Function.update (fun j => D (b j)) k n0) (L (b k)) =
      -detCol (fun j => D (b j)) n0 * LinearMap.trace ℝ E (projT D hinj ℓ n0 hr hn L) := by
  set T := projT D hinj ℓ n0 hr hn L
  set w : Fin 𝔪 → V × ℝ := fun j => D (b j)
  have hL : ∀ k, L (b k) = (∑ l, b.repr (T (b k)) l • w l) + ℓ (L (b k)) • n0 := by
    intro k
    have h1 := projT_spec D hinj ℓ n0 hr hn L (b k)
    have h2 : D (T (b k)) = ∑ l, b.repr (T (b k)) l • w l := by
      conv_lhs => rw [← b.sum_repr (T (b k)), map_sum]
      simp only [map_smul, w]
    rw [← h2, h1, sub_add_cancel]
  have hk : ∀ k, detCol (Function.update w k n0) (L (b k)) =
      -detCol w n0 * b.repr (T (b k)) k := by
    intro k
    rw [hL k, map_add, map_smul]
    have hself : detCol (Function.update w k n0) n0 = 0 := by
      have := detCol_self (Function.update w k n0) k
      rwa [Function.update_self] at this
    rw [hself, smul_zero, add_zero, map_sum, Finset.sum_eq_single k]
    · rw [map_smul, smul_eq_mul]
      have := detCol_update_swap w k n0
      rw [this]; ring
    · intro l _ hl
      have : detCol (Function.update w k n0) (w l) = 0 := by
        have := detCol_self (Function.update w k n0) l
        rwa [Function.update_of_ne hl] at this
      rw [map_smul, this, smul_zero]
    · simp
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.mul_sum,
    LinearMap.trace_eq_matrix_trace ℝ b T, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]

/-- The tangential part: for `L v = hor(p, L_g v) + horD(Dv, g)`,
`−det[horD(Dv, g), ∂φ] + Σ_k det[L b_k, ∂φ, Dv (slot k)] = det[hor(p, L_g v), ∂φ]`. -/
lemma detCol_tan (D : E →ₗ[ℝ] V × ℝ) (p : V × ℝ) (g : V) (Lg : E →ₗ[ℝ] V)
    (L : E →ₗ[ℝ] V × ℝ) (hL : ∀ v, L v = hor p (Lg v) + horD (D v) g) (v : E) :
    -detCol (fun j => D (b j)) (horD (D v) g) +
        ∑ k, detCol (Function.update (fun j => D (b j)) k (D v)) (L (b k)) =
      detCol (fun j => D (b j)) (hor p (Lg v)) := by
  have hDv : D v = ∑ l, b.repr v l • D (b l) := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp only [map_smul]
  have hsum : ∑ k, detCol (Function.update (fun j => D (b j)) k (D v)) (L (b k)) =
      detCol (fun j => D (b j)) (L v) := by
    rw [hDv]
    simp only [detCol_update_comb]
    conv_rhs => rw [← b.sum_repr v]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
  rw [hsum, hL, map_add]
  ring

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma g1Lin_ofFrameC {p M : V × ℝ} (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) :
    g1Lin p M (ofFrameC p M) = 1 := by
  rw [g1Lin_apply, g1pair_eq]
  simp only [Θc, ofFrameC, sub_add_cancel, rip_self]
  rw [← hM]; ring

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma Θc_add (p x y : V × ℝ) : Θc p (x + y) = Θc p x + Θc p y := by
  simp only [Θc, Prod.fst_add, Prod.snd_add, rip_add_right]; ring

/-- **The frame sum defining `H₀` is a trace**: if `L v = hor(p, L_ν v) + horD(Dv, ν_H)` (the derivative
of `z ↦ hor(φ(z), ν_H(z))`) with `⟨ν_H, L_ν v⟩ = 0`, then `tr T_L = Σ_a ⟨L_ν(D⁻¹ hor(p, E_a)), E_a⟩`
over the orthonormal frame `E_a` of `𝒟 ∩ T_pΣ`. -/
lemma trace_projT_eq (p M : V × ℝ) (hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1) (hreg : M.1 ≠ 0)
    (D : E →ₗ[ℝ] V × ℝ) (hinj : Function.Injective D)
    (hr : LinearMap.range D = LinearMap.ker (g1Lin p M)) (hn : g1Lin p M (ofFrameC p M) = 1)
    (Lν : E →ₗ[ℝ] V) (hunit : ∀ v, rip (nuOf M) (Lν v) = 0) (L : E →ₗ[ℝ] V × ℝ)
    (hL : ∀ v, L v = hor p (Lν v) + horD (D v) (nuOf M)) :
    LinearMap.trace ℝ E (projT D hinj (g1Lin p M) (ofFrameC p M) hr hn L) =
      frameSum M fun X => rip (Lν (Function.invFun D (hor p X))) X := by
  classical
  set ℓ := g1Lin p M with hℓ
  set n0 := ofFrameC p M with hn0
  set T := projT D hinj ℓ n0 hr hn L
  set ν := nuOf M with hνdef
  have hnM : ‖M.1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hMν : M.1 = ‖M.1‖ • ν := by
    rw [hνdef, nuOf_eq_smul, smul_smul, mul_inv_cancel₀ hnM, one_smul]
  have hIν : ∀ r : ℝ, rip (I • (r • ν)) ν = 0 := by
    intro r; rw [smul_comm, rip_rsmul_left, rip_I_self, mul_zero]
  have hℓhor : ∀ X, ℓ (hor p X) = rip M.1 X := fun X => by rw [hℓ, g1Lin_apply, g1pair_hor]
  set θ : E →ₗ[ℝ] ℝ := LinearMap.snd ℝ V ℝ ∘ₗ frameLin p ∘ₗ D
  have hθ : ∀ v, θ v = Θc p (D v) := fun v => rfl
  set c : ℝ := -(M.2 / ‖M.1‖ ^ 2)
  set Y : V := c • M.1 with hYdef
  have hY : Y = (c * ‖M.1‖) • ν := by rw [mul_smul, ← hMν]
  have hMY : rip M.1 Y = -M.2 := by
    rw [hYdef, rip_rsmul_right, rip_self]; simp only [c]; field_simp
  set u0 : V × ℝ := (Y, 1 - rip (I • p.1) Y) with hu0def
  have hΘu0 : Θc p u0 = 1 := by simp [Θc, u0]
  have hker : ∀ x, ℓ x = 0 → ∃ v, D v = x := by
    intro x hx
    have : x ∈ LinearMap.range D := by rw [hr]; exact hx
    exact this
  have hu0 : ℓ u0 = 0 := by
    rw [hℓ, g1Lin_apply, g1pair_eq, hΘu0]
    show rip M.1 Y + M.2 * 1 = 0
    rw [hMY]; ring
  obtain ⟨e0, he0⟩ := hker u0 hu0
  -- lift of horizontal vectors
  have hlift : ∀ X ∈ horSpace M, D (Function.invFun D (hor p X)) = hor p X := by
    intro X hX
    apply Function.invFun_eq
    apply hker
    rw [hℓhor]
    exact mem_horSpace.mp hX
  set liftL : horSpace M →ₗ[ℝ] E :=
    { toFun := fun X => Function.invFun D (hor p X)
      map_add' := fun X Y => hinj (by
        rw [map_add, hlift _ X.2, hlift _ Y.2, hlift _ (X + Y).2, Submodule.coe_add, hor_add])
      map_smul' := fun r X => hinj (by
        rw [map_smul, hlift _ X.2, hlift _ (r • X).2, Submodule.coe_smul, hor_smul,
          RingHom.id_apply]) }
  have hDlift : ∀ X : horSpace M, D (liftL X) = hor p X := fun X => hlift _ X.2
  have hQmem : ∀ v, (D v).1 - θ v • Y ∈ horSpace M := by
    intro v
    rw [mem_horSpace, rip_sub_right, rip_rsmul_right, hMY]
    have h0 : ℓ (D v) = 0 := by
      have : D v ∈ LinearMap.ker ℓ := by rw [← hr]; exact ⟨v, rfl⟩
      exact this
    rw [hℓ, g1Lin_apply, g1pair_eq] at h0
    rw [hθ]
    linear_combination h0
  set Q : E →ₗ[ℝ] horSpace M :=
    { toFun := fun v => ⟨(D v).1 - θ v • Y, hQmem v⟩
      map_add' := fun v w => by ext; simp [add_smul]; abel
      map_smul' := fun r v => by ext; simp [smul_sub, smul_smul] }
  have hQv : ∀ v, (Q v : V) = (D v).1 - θ v • Y := fun v => rfl
  have hdecomp : ∀ v, liftL (Q v) + θ v • e0 = v := by
    intro v
    apply hinj
    rw [map_add, map_smul, hDlift, he0]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, hor, hQv, u0]; abel
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hor, hQv, u0, hθ, Θc, rip_sub_right,
        rip_rsmul_right]
      ring
  have hid : (LinearMap.id : E →ₗ[ℝ] E) = liftL ∘ₗ Q + θ.smulRight e0 := by
    ext v; simp [hdecomp v]
  have hsplit : LinearMap.trace ℝ E T =
      LinearMap.trace ℝ E ((T ∘ₗ liftL) ∘ₗ Q) + LinearMap.trace ℝ E (θ.smulRight (T e0)) := by
    have : T = (T ∘ₗ liftL) ∘ₗ Q + θ.smulRight (T e0) := by
      conv_lhs => rw [← LinearMap.comp_id T, hid]
      ext v; simp
    conv_lhs => rw [this]
    rw [map_add]
  -- the rank-one part vanishes
  have hA : LinearMap.trace ℝ E (θ.smulRight (T e0)) = 0 := by
    rw [LinearMap.trace_smulRight, hθ, projT_spec, hL, he0]
    have h1 : Θc p (horD u0 ν) = 0 := by
      rw [Θc_horD]
      show -rip (I • Y) ν = 0
      rw [hY, hIν, neg_zero]
    have h2 : ℓ (hor p (Lν e0) + horD u0 ν) = 0 := by
      rw [map_add, hℓhor, hMν, rip_rsmul_left, hunit, mul_zero, zero_add, hℓ, g1Lin_apply,
        g1pair_eq, h1]
      simp [horD]
    rw [h2, zero_smul, sub_zero, Θc_add, Θc_hor, h1, add_zero]
  rw [hsplit, hA, add_zero, LinearMap.trace_comp_comm',
    LinearMap.trace_eq_sum_inner _ (hframe M)]
  unfold frameSum
  refine Finset.sum_congr rfl fun k _ => ?_
  set X : horSpace M := hframe M k
  have hXM : rip (X : V) M.1 = 0 := by rw [rip_comm]; exact mem_horSpace.mp X.2
  have hXY : rip (X : V) Y = 0 := by rw [hYdef, rip_rsmul_right, hXM, mul_zero]
  rw [Submodule.coe_inner, ← rip_eq_real_inner, rip_comm]
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [hQv, projT_spec, hL]
  simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_add, hor, horD, add_zero, hn0, ofFrameC,
    rip_sub_left, rip_rsmul_left]
  rw [rip_comm _ (X : V), rip_comm M.1 (X : V), hXM, rip_comm Y (X : V), hXY]
  simp only [mul_zero, sub_zero]
  rw [rip_comm]
  rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma horD_add (u u' : V × ℝ) (X : V) : horD (u + u') X = horD u X + horD u' X := by
  ext <;> simp [horD, smul_add, rip_add_left]; ring

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma horD_smul (r : ℝ) (u : V × ℝ) (X : V) : horD (r • u) X = r • horD u X := by
  ext <;> simp [horD, smul_comm (I : ℂ) r, rip_rsmul_left]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma horD_smul_right (r : ℝ) (u : V × ℝ) (X : V) : horD u (r • X) = r • horD u X := by
  ext <;> simp [horD, rip_rsmul_right]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma projT_smul (D : E →ₗ[ℝ] V × ℝ) (hinj : Function.Injective D) (ℓ : (V × ℝ) →ₗ[ℝ] ℝ)
    (n0 : V × ℝ) (hr : LinearMap.range D = LinearMap.ker ℓ) (hn : ℓ n0 = 1) (r : ℝ)
    (L : E →ₗ[ℝ] V × ℝ) : projT D hinj ℓ n0 hr hn (r • L) = r • projT D hinj ℓ n0 hr hn L := by
  ext v
  apply hinj
  rw [projT_spec]
  simp only [LinearMap.smul_apply, map_smul, projT_spec, smul_eq_mul, smul_sub, smul_smul]

/-! ### Derivatives along a chart -/

section Deriv

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
/-- The derivative of `z ↦ hor(φ(z), X(z))`. -/
lemma hasFDerivAt_hor_comp {φ : E → V × ℝ} {X : E → V} {y : E} (hφ : DifferentiableAt ℝ φ y)
    (hX : DifferentiableAt ℝ X y) :
    ∃ L : E →L[ℝ] V × ℝ, HasFDerivAt (fun z => hor (φ z) (X z)) L y ∧
      ∀ v, L v = hor (φ y) (fderiv ℝ X y v) + horD (fderiv ℝ φ y v) (X y) := by
  have h1 : HasFDerivAt (fun z => I • (φ z).1)
      ((I : ℂ) • ((ContinuousLinearMap.fst ℝ V ℝ).comp (fderiv ℝ φ y))) y :=
    hφ.hasFDerivAt.fst.const_smul I
  have h2 := h1.inner ℝ hX.hasFDerivAt
  have h3 := hX.hasFDerivAt.prodMk h2.neg
  have h4 : HasFDerivAt (fun z => hor (φ z) (X z)) _ y :=
    h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      simp [hor, rip_eq_real_inner])
  refine ⟨_, h4, fun v => ?_⟩
  simp only [ContinuousLinearMap.prod_apply, neg_apply,
    ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, smul_apply,
    ContinuousLinearMap.coe_fst']
  ext
  · simp [hor, horD]
  · simp [hor, horD, rip_eq_real_inner]; ring

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma fderiv_hor_comp {φ : E → V × ℝ} {X : E → V} {y : E} (hφ : DifferentiableAt ℝ φ y)
    (hX : DifferentiableAt ℝ X y) (v : E) :
    fderiv ℝ (fun z => hor (φ z) (X z)) y v =
      hor (φ y) (fderiv ℝ X y v) + horD (fderiv ℝ φ y v) (X y) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_hor_comp hφ hX
  rw [hL.fderiv, hLv]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma differentiableAt_hor_comp {φ : E → V × ℝ} {X : E → V} {y : E}
    (hφ : DifferentiableAt ℝ φ y) (hX : DifferentiableAt ℝ X y) :
    DifferentiableAt ℝ (fun z => hor (φ z) (X z)) y := by
  obtain ⟨L, hL, -⟩ := hasFDerivAt_hor_comp hφ hX
  exact hL.differentiableAt

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
/-- A unit vector field is orthogonal to its derivative. -/
lemma rip_fderiv_eq_zero {f : E → V} {y : E} (hf : DifferentiableAt ℝ f y)
    (h1 : ∀ᶠ z in 𝓝 y, ‖f z‖ = 1) (v : E) : rip (f y) (fderiv ℝ f y v) = 0 := by
  have h2 := hf.hasFDerivAt.inner ℝ hf.hasFDerivAt
  have hev : (fun z => inner ℝ (f z) (f z)) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [h1] with z hz
    rw [real_inner_self_eq_norm_sq, hz, one_pow]
  have h0 := h2.fderiv
  rw [hev.fderiv_eq, fderiv_const_apply] at h0
  have := congrArg (fun L => L v) h0
  simp only [zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at this
  rw [real_inner_comm (fderiv ℝ f y v) (f y)] at this
  rw [rip_eq_real_inner, real_inner_comm]
  linarith

end Deriv

/-! ### The normalized cofactor vector and the perimeter flux field -/

section Chart

variable {S : Set (V × ℝ)} {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

variable (ch) in
/-- `Ĝ = G/|G|` (`0` where `G = 0`). -/
def ghat (z : E) : V := ‖gdens0 ch b z‖⁻¹ • gdens0 ch b z

variable (ch) in
/-- `a = hor(φ, Ĝ)`, the horizontal coordinate vector field `Σ_a Ĝ_a D_a` along the chart. -/
def aFun (z : E) : V × ℝ := hor (ch.φ z) (ghat b ch z)

variable (ch) in
/-- The vector field of the perimeter flux, `A = −Σ_k det[a, ∂φ, W∘φ (slot k)] b_k`. -/
def pVec (W : V × ℝ → V × ℝ) (z : E) : E := -colVec b (aFun b ch) (W ∘ ch.φ) ch.φ z
