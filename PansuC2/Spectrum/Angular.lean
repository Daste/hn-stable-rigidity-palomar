/-
T6 step S2 of `PLAN.md`, part 3: **the real angular Hilbert basis of `L²(S^{2n−1})`**
(CKL-JS Proposition 4.2).

From the complex pieces `C a b` of `AngularL2` (`b ≤ a`, `d = a + b`, `m = a − b`):

* `conjL_mem_Cpc`: `C a b` is invariant under complex conjugation (`starSwap` maps bidegree
  `(a, b)` to `(b, a)`), so its real part `R a b = Re (C a b) ⊆ L²(S; ℝ)` (`Rpc`) is a real form:
  `dim_ℝ R a b = dim_ℂ C a b` (`finrank_Rpc`, via `x ↦ (Re x, Re(−ix))`);
* `finrank_Cpc_eq_mult`: `dim_ℂ C a b = dim Hs a b − dim Hs (a−1) (b−1) = M_{d,m}`
  (`JacobiSpectrum.mult`; no harmonic polynomials or Fischer decomposition needed: the
  restriction to `S` is injective on homogeneous polynomials, and `C a b` is the orthogonal
  complement of `G (a−1) (b−1)` in `G a b`);
* `inner_Rpc_Rpc`, `Rtot_dense`: the real pieces are mutually orthogonal and span a dense subspace.

Assembling orthonormal bases of the `R a b` gives, for `V = ℂⁿ`, `n ≥ 1`:

* `angBasis hn : HilbertBasis (AngIndex n) ℝ (Lp ℝ 2 (sphereMeasure n))`, indexed by
  `(d, m, ℓ)` with `m ≤ d`, `d − m` even, `ℓ < M_{d,m}`;
* `angY q : ℂⁿ → ℝ`, the real part of a polynomial in `(z, z̄)` of bidegrees `((d±m)/2, (d∓m)/2)`
  (`angY_eq`), smooth (`contDiff_angY`), with `angBasis q = angY q` a.e. on `S`
  (`angBasis_ae`) and `−Δ_b angY q = Λ_{d,m} angY q` pointwise on `S` (`Aop_angY`).
-/
module

public import PansuC2.Spectrum.AngularL2
public import PansuC2.Spectrum.Surface

@[expose] public section

open Set Function Metric MeasureTheory Measure Filter Topology Complex
open scoped RealInnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace PansuC2.Spectrum

open PansuC2.Sphere PansuC2.CR

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [MeasurableSpace V]
  (μ : Measure V)

/-- The real `L²(S)`. -/
abbrev L2R : Type _ := Lp ℝ 2 μ.toSphere

/-- Real part `L²(S; ℂ) → L²(S; ℝ)`. -/
def reL : L2S μ →L[ℝ] L2R μ := Complex.reCLM.compLpL 2 μ.toSphere

/-- Inclusion `L²(S; ℝ) → L²(S; ℂ)`. -/
def ofReL : L2R μ →L[ℝ] L2S μ := Complex.ofRealCLM.compLpL 2 μ.toSphere

/-- Complex conjugation on `L²(S; ℂ)`. -/
def conjL : L2S μ →L[ℝ] L2S μ := Complex.conjCLE.toContinuousLinearMap.compLpL 2 μ.toSphere

lemma coeFn_reL (x : L2S μ) : reL μ x =ᵐ[μ.toSphere] fun ζ => (x ζ).re :=
  ContinuousLinearMap.coeFn_compLpL _ _

lemma coeFn_ofReL (u : L2R μ) : ofReL μ u =ᵐ[μ.toSphere] fun ζ => ((u ζ : ℝ) : ℂ) :=
  ContinuousLinearMap.coeFn_compLpL _ _

lemma coeFn_conjL (x : L2S μ) : conjL μ x =ᵐ[μ.toSphere] fun ζ => conj (x ζ) :=
  ContinuousLinearMap.coeFn_compLpL _ _

lemma reL_ofReL (u : L2R μ) : reL μ (ofReL μ u) = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reL μ (ofReL μ u), coeFn_ofReL μ u] with ζ h1 h2
  rw [h1, h2]; simp

lemma ofReL_reL (x : L2S μ) : ofReL μ (reL μ x) = (2⁻¹ : ℂ) • (x + conjL μ x) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ofReL μ (reL μ x), coeFn_reL μ x, Lp.coeFn_smul (2⁻¹ : ℂ) (x + conjL μ x),
    Lp.coeFn_add x (conjL μ x), coeFn_conjL μ x] with ζ h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, h4, Pi.add_apply, h5, smul_eq_mul, Complex.re_eq_add_conj]
  ring

lemma reL_neg_I_smul (x : L2S μ) : reL μ (-(I • x)) =ᵐ[μ.toSphere] fun ζ => (x ζ).im := by
  filter_upwards [coeFn_reL μ (-(I • x)), Lp.coeFn_neg (I • x), Lp.coeFn_smul I x] with ζ h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, Pi.smul_apply, smul_eq_mul]
  simp

lemma eq_zero_of_reL {x : L2S μ} (h1 : reL μ x = 0) (h2 : reL μ (-(I • x)) = 0) : x = 0 := by
  have e1 : (fun ζ => (x ζ).re) =ᵐ[μ.toSphere] 0 :=
    (coeFn_reL μ x).symm.trans (by rw [h1]; exact Lp.coeFn_zero ℝ 2 μ.toSphere)
  have e2 : (fun ζ => (x ζ).im) =ᵐ[μ.toSphere] 0 :=
    (reL_neg_I_smul μ x).symm.trans (by rw [h2]; exact Lp.coeFn_zero ℝ 2 μ.toSphere)
  refine Lp.ext ?_
  filter_upwards [e1, e2, Lp.coeFn_zero ℂ 2 μ.toSphere] with ζ h1 h2 h3
  rw [h3]
  apply Complex.ext <;> simpa using ‹_›

lemma inner_ofReL (u v : L2R μ) :
    inner ℂ (ofReL μ u) (ofReL μ v) = ((inner ℝ u v : ℝ) : ℂ) := by
  calc inner ℂ (ofReL μ u) (ofReL μ v)
      = ∫ a, inner ℂ ((ofReL μ u : sphere (0 : V) 1 → ℂ) a) ((ofReL μ v : sphere (0 : V) 1 → ℂ) a)
          ∂μ.toSphere := L2.inner_def _ _
    _ = ∫ a, ((inner ℝ ((u : sphere (0 : V) 1 → ℝ) a) ((v : sphere (0 : V) 1 → ℝ) a) : ℝ) : ℂ)
          ∂μ.toSphere := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_ofReL μ u, coeFn_ofReL μ v] with ζ h1 h2
        rw [h1, h2]
        simp [mul_comm]
    _ = ((∫ a, inner ℝ ((u : sphere (0 : V) 1 → ℝ) a) ((v : sphere (0 : V) 1 → ℝ) a)
          ∂μ.toSphere : ℝ) : ℂ) := integral_ofReal
    _ = ((inner ℝ u v : ℝ) : ℂ) := by rw [L2.inner_def]

lemma inner_conjL (x y : L2S μ) : inner ℂ (conjL μ x) (conjL μ y) = conj (inner ℂ x y) := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjL μ x, coeFn_conjL μ y] with ζ h1 h2
  rw [h1, h2]
  simp

lemma conjL_conjL (x : L2S μ) : conjL μ (conjL μ x) = x := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjL μ (conjL μ x), coeFn_conjL μ x] with ζ h1 h2
  rw [h1, h2]; simp

variable [FiniteDimensional ℂ V] [BorelSpace V] [μ.IsAddHaarMeasure]

lemma conjL_sres {f : V → ℂ} (hf : Continuous f) :
    conjL μ (sres μ f) = sres μ (fun x => conj (f x)) := by
  have hf' : Continuous fun x => conj (f x) := Complex.continuous_conj.comp hf
  rw [sres_of_continuous μ hf, sres_of_continuous μ hf']
  refine Lp.ext ?_
  filter_upwards [coeFn_conjL μ _, ContinuousMap.coeFn_toLp (E := ℂ) (p := 2)
    (μ := μ.toSphere) (𝕜 := ℂ) ⟨fun x : sphere (0 : V) 1 => f x, hf.comp continuous_subtype_val⟩,
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := μ.toSphere) (𝕜 := ℂ)
      ⟨fun x : sphere (0 : V) 1 => conj (f x), hf'.comp continuous_subtype_val⟩] with ζ h1 h2 h3
  rw [h1, h2, h3]
  rfl


/-! ### Conjugation invariance of the pieces -/

lemma conjL_mem_Gsp {a b : ℕ} {w : L2S μ} (hw : w ∈ Gsp μ a b) : conjL μ w ∈ Gsp μ a b := by
  obtain ⟨F, hF, rfl⟩ := mem_Gsp μ hw
  refine ⟨starSwap F, starSwap_mem_Hs hF, ?_⟩
  rw [evS_apply, conjL_sres μ (contDiff_ev F).continuous]
  congr 1
  funext x
  exact ev_starSwap F x

lemma conjL_mem_Gprev {a b : ℕ} {w : L2S μ} (hw : w ∈ Gprev μ a b) : conjL μ w ∈ Gprev μ a b := by
  rcases b with _ | b
  · rw [Gprev, Submodule.mem_bot] at hw ⊢
    rw [hw, map_zero]
  · exact conjL_mem_Gsp μ hw

lemma conjL_mem_Cpc {a b : ℕ} {w : L2S μ} (hw : w ∈ Cpc μ a b) : conjL μ w ∈ Cpc μ a b := by
  refine ⟨conjL_mem_Gsp μ hw.1, ?_⟩
  show conjL μ w ∈ (Gprev μ a b)ᗮ
  rw [Submodule.mem_orthogonal]
  intro v hv
  have h := Submodule.inner_right_of_mem_orthogonal (conjL_mem_Gprev μ hv) hw.2
  rw [← conjL_conjL μ v, inner_conjL, h, map_zero]

/-! ### The real pieces -/

/-- The real piece `R a b = Re (C a b) ⊆ L²(S; ℝ)`. -/
def Rpc (a b : ℕ) : Submodule ℝ (L2R μ) := ((Cpc μ a b).restrictScalars ℝ).map (reL μ).toLinearMap

lemma ofReL_reL_mem {a b : ℕ} {x : L2S μ} (hx : x ∈ Cpc μ a b) :
    ofReL μ (reL μ x) ∈ Cpc μ a b := by
  rw [ofReL_reL]
  exact (Cpc μ a b).smul_mem _ ((Cpc μ a b).add_mem hx (conjL_mem_Cpc μ hx))

lemma ofReL_mem_of_mem_Rpc {a b : ℕ} {u : L2R μ} (hu : u ∈ Rpc μ a b) :
    ofReL μ u ∈ Cpc μ a b := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact ofReL_reL_mem μ hx

instance (a b : ℕ) : FiniteDimensional ℝ ((Cpc μ a b).restrictScalars ℝ) :=
  FiniteDimensional.complexToReal (Cpc μ a b)

instance (a b : ℕ) : FiniteDimensional ℝ (Rpc μ a b) := by
  unfold Rpc; infer_instance

/-- `x ↦ (Re x, Re(−i x))` identifies `C a b` with `R a b × R a b` over `ℝ`. -/
def splitRe (a b : ℕ) : (Cpc μ a b).restrictScalars ℝ →ₗ[ℝ] Rpc μ a b × Rpc μ a b where
  toFun x := (⟨reL μ x, x, x.2, rfl⟩, ⟨reL μ (-(I • (x : L2S μ))), -(I • (x : L2S μ)),
    (Cpc μ a b).neg_mem ((Cpc μ a b).smul_mem I x.2), rfl⟩)
  map_add' x y := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact map_add (reL μ) _ _
    · show reL μ (-(I • ((x : L2S μ) + y))) =
        reL μ (-(I • (x : L2S μ))) + reL μ (-(I • (y : L2S μ)))
      rw [smul_add, neg_add, map_add]
  map_smul' c x := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact map_smul (reL μ) c (x : L2S μ)
    · show reL μ (-(I • (c • (x : L2S μ)))) = c • reL μ (-(I • (x : L2S μ)))
      rw [smul_comm I c, ← smul_neg, map_smul]

lemma splitRe_bijective (a b : ℕ) : Function.Bijective (splitRe μ a b) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Prod.ext_iff] at hx
    have h1 : reL μ x = 0 := congrArg Subtype.val hx.1
    have h2 : reL μ (-(I • (x : L2S μ))) = 0 := congrArg Subtype.val hx.2
    exact (Submodule.mem_bot ℝ).2 (Subtype.ext (eq_zero_of_reL μ h1 h2))
  · rintro ⟨⟨_, y, hy, rfl⟩, ⟨_, z, hz, rfl⟩⟩
    have hy' := ofReL_reL_mem μ hy
    have hz' := ofReL_reL_mem μ hz
    refine ⟨⟨ofReL μ (reL μ y) + I • ofReL μ (reL μ z),
      (Cpc μ a b).add_mem hy' ((Cpc μ a b).smul_mem I hz')⟩, ?_⟩
    ext1
    · apply Subtype.ext
      show reL μ (ofReL μ (reL μ y) + I • ofReL μ (reL μ z)) = reL μ y
      rw [map_add, reL_ofReL]
      refine (add_eq_left).2 (Lp.ext ?_)
      filter_upwards [coeFn_reL μ (I • ofReL μ (reL μ z)), Lp.coeFn_smul I (ofReL μ (reL μ z)),
        coeFn_ofReL μ (reL μ z), Lp.coeFn_zero ℝ 2 μ.toSphere] with ζ e1 e2 e3 e4
      rw [e1, e2, Pi.smul_apply, e3, e4]; simp
    · apply Subtype.ext
      show reL μ (-(I • (ofReL μ (reL μ y) + I • ofReL μ (reL μ z)))) = reL μ z
      conv_rhs => rw [← reL_ofReL μ (reL μ z)]
      refine Lp.ext ?_
      filter_upwards [reL_neg_I_smul μ (ofReL μ (reL μ y) + I • ofReL μ (reL μ z)),
        Lp.coeFn_add (ofReL μ (reL μ y)) (I • ofReL μ (reL μ z)),
        Lp.coeFn_smul I (ofReL μ (reL μ z)), coeFn_ofReL μ (reL μ y), coeFn_ofReL μ (reL μ z),
        coeFn_reL μ (ofReL μ (reL μ z))] with ζ e1 e2 e3 e4 e5 e6
      rw [e1, e2, Pi.add_apply, e3, Pi.smul_apply, e4, e5, e6, e5]
      simp

/-- `dim_ℝ R a b = dim_ℂ C a b`. -/
theorem finrank_Rpc (a b : ℕ) :
    Module.finrank ℝ (Rpc μ a b) = Module.finrank ℂ (Cpc μ a b) := by
  have e := (LinearEquiv.ofBijective _ (splitRe_bijective μ a b)).finrank_eq
  rw [Module.finrank_prod] at e
  have h2 : Module.finrank ℝ ((Cpc μ a b).restrictScalars ℝ) =
      2 * Module.finrank ℂ (Cpc μ a b) := finrank_real_of_complex _
  omega


/-! ### Dimensions, orthogonality and completeness of the real pieces -/

/-- **`dim_ℂ C a b = M_{a+b, a−b}`** (`JacobiSpectrum.mult`). -/
theorem finrank_Cpc_eq_mult [Nontrivial V] {a b : ℕ} (hba : b ≤ a) :
    Module.finrank ℂ (Cpc μ a b) = JacobiSpectrum.mult (Module.finrank ℂ V) (a + b) (a - b) := by
  have h := finrank_Cpc μ hba
  rw [finrank_Gsp, finrank_Hs] at h
  have ha : (a + b + (a - b)) / 2 = a := by omega
  have hb : (a + b - (a - b)) / 2 = b := by omega
  have hm : (a - b = 0) ↔ a = b := by omega
  simp only [JacobiSpectrum.mult, ha, hb, hm]
  rcases b with _ | b
  · rw [Gprev, finrank_bot] at h
    simp only [or_true, ↓reduceIte, Nat.sub_zero]
    omega
  · rw [Gprev, finrank_Gsp, finrank_Hs] at h
    have ha1 : 1 ≤ a := by omega
    have e1 : Module.finrank ℂ V + (a - 1) - 1 = Module.finrank ℂ V + a - 2 := by omega
    have e2 : Module.finrank ℂ V + (b + 1) - 2 = Module.finrank ℂ V + b - 1 := by omega
    have e3 : (a - 1 = b) ↔ (a = b + 1) := by omega
    have ha0 : ¬(a = 0 ∨ b + 1 = 0) := by omega
    simp only [e1, e3, ha0, ↓reduceIte, e2, Nat.add_sub_cancel] at h ⊢
    rw [Nat.mul_sub]
    omega

theorem finrank_Rpc_eq_mult [Nontrivial V] {a b : ℕ} (hba : b ≤ a) :
    Module.finrank ℝ (Rpc μ a b) = JacobiSpectrum.mult (Module.finrank ℂ V) (a + b) (a - b) := by
  rw [finrank_Rpc, finrank_Cpc_eq_mult μ hba]

theorem inner_Rpc_Rpc [Nontrivial V] {a b a' b' : ℕ} (hba : b ≤ a) (hba' : b' ≤ a')
    (hne : (a, b) ≠ (a', b')) {u u' : L2R μ} (hu : u ∈ Rpc μ a b) (hu' : u' ∈ Rpc μ a' b') :
    inner ℝ u u' = 0 := by
  have h := inner_Cpc_Cpc μ hba hba' hne (ofReL_mem_of_mem_Rpc μ hu) (ofReL_mem_of_mem_Rpc μ hu')
  rw [inner_ofReL] at h
  exact_mod_cast h

/-- The sum of the real pieces. -/
def Rtot : Submodule ℝ (L2R μ) := ⨆ ab : {ab : ℕ × ℕ // ab.2 ≤ ab.1}, Rpc μ ab.1.1 ab.1.2

theorem reL_mem_Rtot {x : L2S μ} (hx : x ∈ Ctot μ) : reL μ x ∈ Rtot μ := by
  refine Submodule.iSup_induction (fun ab : {ab : ℕ × ℕ // ab.2 ≤ ab.1} => Cpc μ ab.1.1 ab.1.2)
    (motive := fun x => reL μ x ∈ Rtot μ) hx ?_ ?_ ?_
  · intro ab x hx
    exact le_iSup (fun ab : {ab : ℕ × ℕ // ab.2 ≤ ab.1} => Rpc μ ab.1.1 ab.1.2) ab ⟨x, hx, rfl⟩
  · rw [map_zero]; exact (Rtot μ).zero_mem
  · intro x y hx hy; rw [map_add]; exact (Rtot μ).add_mem hx hy

theorem Rtot_dense : (Rtot μ).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hu : ofReL μ u ∈ closure (Ctot μ : Set (L2S μ)) := by
    rw [← Submodule.topologicalClosure_coe, Ctot_dense]; trivial
  have h := image_closure_subset_closure_image (reL μ).continuous ⟨_, hu, rfl⟩
  rw [reL_ofReL] at h
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine closure_mono ?_ h
  rintro _ ⟨x, hx, rfl⟩
  exact reL_mem_Rtot μ hx


/-! ### The real Hilbert basis -/

/-- Indices `(d, m, ℓ)`: `m ≤ d`, `d − m` even, `ℓ < M_{d,m}` (`N = dim_ℂ V`). -/
def AngIdx (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    Type :=
  {q : ℕ × ℕ × ℕ // q.2.1 ≤ q.1 ∧ Even (q.1 - q.2.1) ∧
    q.2.2 < JacobiSpectrum.mult (Module.finrank ℂ V) q.1 q.2.1}

/-- `a = (d + m)/2`. -/
def AngIdx.a (q : AngIdx V) : ℕ := (q.1.1 + q.1.2.1) / 2
/-- `b = (d − m)/2`. -/
def AngIdx.b (q : AngIdx V) : ℕ := (q.1.1 - q.1.2.1) / 2

omit [MeasurableSpace V] [BorelSpace V] in
lemma AngIdx.b_le (q : AngIdx V) : q.b ≤ q.a := by
  unfold AngIdx.a AngIdx.b; omega

omit [MeasurableSpace V] [BorelSpace V] in
lemma AngIdx.a_add_b (q : AngIdx V) : q.a + q.b = q.1.1 := by
  obtain ⟨k, hk⟩ := q.2.2.1
  have := q.2.1
  unfold AngIdx.a AngIdx.b; omega

omit [MeasurableSpace V] [BorelSpace V] in
lemma AngIdx.a_sub_b (q : AngIdx V) : q.a - q.b = q.1.2.1 := by
  obtain ⟨k, hk⟩ := q.2.2.1
  have := q.2.1
  unfold AngIdx.a AngIdx.b; omega

/-- The `ℓ`-th vector of the standard orthonormal basis of `R a b` (`0` if out of range). -/
def vecAt (a b ℓ : ℕ) : L2R μ :=
  if h : ℓ < Module.finrank ℝ (Rpc μ a b) then
    ((stdOrthonormalBasis ℝ (Rpc μ a b)) ⟨ℓ, h⟩ : L2R μ)
  else 0

lemma vecAt_mem (a b ℓ : ℕ) : vecAt μ a b ℓ ∈ Rpc μ a b := by
  unfold vecAt
  split_ifs
  · exact Submodule.coe_mem _
  · exact (Rpc μ a b).zero_mem

lemma inner_vecAt {a b ℓ ℓ' : ℕ} (h : ℓ < Module.finrank ℝ (Rpc μ a b))
    (h' : ℓ' < Module.finrank ℝ (Rpc μ a b)) :
    inner ℝ (vecAt μ a b ℓ) (vecAt μ a b ℓ') = if ℓ = ℓ' then 1 else 0 := by
  simp only [vecAt, h, h', ↓reduceDIte]
  rw [← Submodule.coe_inner, orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ (Rpc μ a b)).orthonormal]
  simp [Fin.ext_iff]

/-- The angular vectors. -/
def angVec (q : AngIdx V) : L2R μ := vecAt μ q.a q.b q.1.2.2

lemma lt_finrank (q : AngIdx V) [Nontrivial V] : q.1.2.2 < Module.finrank ℝ (Rpc μ q.a q.b) := by
  rw [finrank_Rpc_eq_mult μ q.b_le, q.a_add_b, q.a_sub_b]
  exact q.2.2.2

lemma angVec_mem (q : AngIdx V) : angVec μ q ∈ Rpc μ q.a q.b := vecAt_mem μ _ _ _

theorem orthonormal_angVec [Nontrivial V] : Orthonormal ℝ (angVec (V := V) μ) := by
  classical
  rw [orthonormal_iff_ite]
  intro q q'
  by_cases hdm : (q.a, q.b) = (q'.a, q'.b)
  · simp only [Prod.mk.injEq] at hdm
    have hl' := lt_finrank μ q'
    rw [← hdm.1, ← hdm.2] at hl'
    have e : angVec μ q' = vecAt μ q.a q.b q'.1.2.2 := by rw [angVec, hdm.1, hdm.2]
    rw [angVec, e, inner_vecAt μ (lt_finrank μ q) hl']
    have hd : q.1.1 = q'.1.1 := by rw [← q.a_add_b, ← q'.a_add_b, hdm.1, hdm.2]
    have hm : q.1.2.1 = q'.1.2.1 := by rw [← q.a_sub_b, ← q'.a_sub_b, hdm.1, hdm.2]
    congr 1
    apply propext
    constructor
    · intro h; exact Subtype.ext (Prod.ext hd (Prod.ext hm h))
    · intro h; rw [h]
  · have hqq : ¬q = q' := fun h => hdm (by rw [h])
    simp only [hqq, ↓reduceIte]
    exact inner_Rpc_Rpc μ q.b_le q'.b_le hdm (angVec_mem μ q) (angVec_mem μ q')

/-- The index of `vecAt a b ℓ`. -/
def mkIdx [Nontrivial V] {a b ℓ : ℕ} (hba : b ≤ a) (h : ℓ < Module.finrank ℝ (Rpc μ a b)) :
    AngIdx V :=
  ⟨(a + b, a - b, ℓ), show a - b ≤ a + b by omega, ⟨b, show a + b - (a - b) = b + b by omega⟩,
    show ℓ < _ by rw [← finrank_Rpc_eq_mult μ hba]; exact h⟩

lemma angVec_mkIdx [Nontrivial V] {a b ℓ : ℕ} (hba : b ≤ a)
    (h : ℓ < Module.finrank ℝ (Rpc μ a b)) : angVec μ (mkIdx μ hba h) = vecAt μ a b ℓ := by
  have ha : (mkIdx μ hba h).a = a := by simp only [AngIdx.a, mkIdx]; omega
  have hb : (mkIdx μ hba h).b = b := by simp only [AngIdx.b, mkIdx]; omega
  rw [angVec, ha, hb]
  rfl

theorem Rpc_le_span [Nontrivial V] {a b : ℕ} (hba : b ≤ a) :
    Rpc μ a b ≤ Submodule.span ℝ (Set.range (angVec (V := V) μ)) := by
  intro u hu
  have e := (stdOrthonormalBasis ℝ (Rpc μ a b)).sum_repr ⟨u, hu⟩
  have e' : u = ∑ i, (stdOrthonormalBasis ℝ (Rpc μ a b)).repr ⟨u, hu⟩ i •
      ((stdOrthonormalBasis ℝ (Rpc μ a b) i : Rpc μ a b) : L2R μ) := by
    have := congrArg Subtype.val e
    rw [Submodule.coe_sum] at this
    simpa using this.symm
  rw [e']
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨mkIdx μ hba i.2, ?_⟩
  rw [angVec_mkIdx]
  simp only [vecAt, i.2, ↓reduceDIte]

theorem angVec_dense [Nontrivial V] :
    ⊤ ≤ (Submodule.span ℝ (Set.range (angVec (V := V) μ))).topologicalClosure := by
  rw [← Rtot_dense μ]
  refine Submodule.topologicalClosure_mono (iSup_le fun ab => ?_)
  exact Rpc_le_span μ ab.2

/-! ### Polynomial representatives and the eigenvalue -/

lemma exists_angPoly (q : AngIdx V) :
    ∃ F ∈ Hs V q.a q.b, ofReL μ (angVec μ q) = sres μ (ev F) :=
  mem_Gsp μ (ofReL_mem_of_mem_Rpc μ (angVec_mem μ q)).1

/-- A polynomial in `(z, z̄)` representing `angVec q` (as its real part). -/
def angPoly (q : AngIdx V) : MvPolynomial (Var V) ℂ := Classical.choose (exists_angPoly μ q)

lemma angPoly_mem (q : AngIdx V) : angPoly μ q ∈ Hs V q.a q.b :=
  (Classical.choose_spec (exists_angPoly μ q)).1

lemma angPoly_spec (q : AngIdx V) : ofReL μ (angVec μ q) = sres μ (ev (angPoly μ q)) :=
  (Classical.choose_spec (exists_angPoly μ q)).2

/-- The real polynomial `Y_q = Re (ev (angPoly q))`. -/
def angYV (q : AngIdx V) (x : V) : ℝ := (ev (angPoly μ q) x).re

theorem contDiff_angYV (q : AngIdx V) : ContDiff ℝ ∞ (angYV μ q) :=
  Complex.reCLM.contDiff.comp (contDiff_ev _)

theorem angVec_ae (q : AngIdx V) :
    angVec μ q =ᵐ[μ.toSphere] (angYV μ q ∘ Subtype.val) := by
  have hc := (contDiff_ev (angPoly μ q)).continuous
  rw [← reL_ofReL μ (angVec μ q)]
  have h2 := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := μ.toSphere) (𝕜 := ℂ)
    ⟨fun x : sphere (0 : V) 1 => ev (angPoly μ q) x, hc.comp continuous_subtype_val⟩
  rw [← sres_of_continuous μ hc, ← angPoly_spec] at h2
  filter_upwards [coeFn_reL μ (ofReL μ (angVec μ q)), h2] with ζ e1 e2
  rw [e1, e2]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem lam_eq_bigΛ {a b : ℕ} (hba : b ≤ a) :
    lam V a b = JacobiSpectrum.bigΛ (Module.finrank ℂ V) (a + b) (a - b) := by
  rw [lam_eq, JacobiSpectrum.bigΛ]
  push_cast [Nat.cast_sub hba]
  ring

/-- **The eigen-relation** `−Δ_b Y_q = Λ_{d,m} Y_q` on the unit sphere. -/
theorem Aop_angYV [Nontrivial V] (q : AngIdx V) {ζ : V} (hζ : ‖ζ‖ = 1) :
    Aop (fun x => (angYV μ q x : ℂ)) ζ =
      (JacobiSpectrum.bigΛ (Module.finrank ℂ V) q.1.1 q.1.2.1 : ℂ) * angYV μ q ζ := by
  set F := angPoly μ q
  have hF := angPoly_mem μ q
  have hw : sres μ (ev F) ∈ Cpc μ q.a q.b := by
    rw [← angPoly_spec]; exact ofReL_mem_of_mem_Rpc μ (angVec_mem μ q)
  have hc := (contDiff_ev F).continuous
  have hw' : sres μ (ev (starSwap F)) ∈ Cpc μ q.a q.b := by
    have e : ev (starSwap F) = fun x => conj (ev F x) := funext (ev_starSwap F)
    rw [e, ← conjL_sres μ hc]
    exact conjL_mem_Cpc μ hw
  have h1 := Aop_eq_of_mem_Cpc μ q.b_le hF hw hζ
  have h2 := Aop_eq_of_mem_Cpc μ q.b_le (starSwap_mem_Hs hF) hw' hζ
  have e : (fun x => (angYV μ q x : ℂ)) = fun x => (2⁻¹ : ℂ) * (ev F x + ev (starSwap F) x) := by
    funext x
    rw [angYV, ev_starSwap, Complex.re_eq_add_conj]
    ring
  rw [e, Aop_const_mul _ (((contDiff_ev F).add (contDiff_ev (starSwap F))).of_le (by simp)),
    show (fun y => ev F y + ev (starSwap F) y) = fun y => ev F y + ev (starSwap F) y from rfl,
    Aop_add ((contDiff_ev F).of_le (by simp)) ((contDiff_ev (starSwap F)).of_le (by simp)),
    h1, h2, ← q.a_add_b, ← q.a_sub_b, ← lam_eq_bigΛ q.b_le, angYV, ev_starSwap,
    Complex.re_eq_add_conj]
  ring

end PansuC2.Spectrum

/-! ### The angular basis of `L²(S^{2n−1})`, `V = ℂⁿ`

Stated without the local instance `InnerProductSpace.complexToReal`, so that `volume` and the
sphere measure are those of `JacobiSpectrum.sphereMeasure`. -/

namespace PansuC2.Spectrum

open PansuC2.CR

/-- The index set `ι = {(d, m, ℓ) : m ≤ d, d − m even, ℓ < M_{d,m}}`. -/
def AngIndex (n : ℕ) : Type :=
  {q : ℕ × ℕ × ℕ // q.2.1 ≤ q.1 ∧ Even (q.1 - q.2.1) ∧ q.2.2 < JacobiSpectrum.mult n q.1 q.2.1}

/-- `AngIdx (V n) ≃ AngIndex n` (`dim_ℂ V n = n`). -/
def angIdxEquiv (n : ℕ) : AngIdx (JacobiSpectrum.V n) ≃ AngIndex n :=
  Equiv.subtypeEquivRight fun q => by
    rw [show Module.finrank ℂ (JacobiSpectrum.V n) = n from finrank_euclideanSpace_fin]

lemma nontrivial_V {n : ℕ} (hn : 1 ≤ n) : Nontrivial (JacobiSpectrum.V n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

/-- **The real angular Hilbert basis** of `L²(S^{2n−1}, dω; ℝ)` (`n ≥ 1`), indexed by
`(d, m, ℓ)`, `m ≤ d`, `d − m` even, `ℓ < M_{d,m}`. -/
def angBasis {n : ℕ} (hn : 1 ≤ n) :
    HilbertBasis (AngIndex n) ℝ (Lp ℝ 2 (JacobiSpectrum.sphereMeasure n)) :=
  have := nontrivial_V hn
  HilbertBasis.mk (v := fun q => angVec (volume : Measure (JacobiSpectrum.V n))
      ((angIdxEquiv n).symm q))
    ((orthonormal_angVec (volume : Measure (JacobiSpectrum.V n))).comp _
      (angIdxEquiv n).symm.injective)
    (by
      have h := (angIdxEquiv n).symm.surjective.range_comp
        (angVec (volume : Measure (JacobiSpectrum.V n)))
      rw [show (angVec (volume : Measure (JacobiSpectrum.V n)) ∘ (angIdxEquiv n).symm) =
        fun q => angVec (volume : Measure (JacobiSpectrum.V n)) ((angIdxEquiv n).symm q)
        from rfl] at h
      calc ⊤ ≤ _ := angVec_dense (volume : Measure (JacobiSpectrum.V n))
        _ = _ := by rw [← h]; rfl)

/-- The real polynomial function `Y_q` on `ℂⁿ` representing `angBasis q`: the real part of a
polynomial in `(z, z̄)` of bidegrees `((d+m)/2, (d−m)/2)` and `((d−m)/2, (d+m)/2)`. -/
def angY {n : ℕ} (q : AngIndex n) : JacobiSpectrum.V n → ℝ :=
  angYV (volume : Measure (JacobiSpectrum.V n)) ((angIdxEquiv n).symm q)

theorem angY_eq {n : ℕ} (q : AngIndex n) :
    ∃ F : MvPolynomial (Var (JacobiSpectrum.V n)) ℂ,
      F ∈ Hs (JacobiSpectrum.V n) ((angIdxEquiv n).symm q).a ((angIdxEquiv n).symm q).b ∧
      angY q = fun x => (ev F x).re :=
  ⟨angPoly _ _, angPoly_mem _ _, rfl⟩

lemma angIdxEquiv_symm_val {n : ℕ} (q : AngIndex n) : ((angIdxEquiv n).symm q).1 = q.1 := rfl

/-- `a = (d + m)/2`. -/
lemma angIdxEquiv_symm_a {n : ℕ} (q : AngIndex n) :
    ((angIdxEquiv n).symm q).a = (q.1.1 + q.1.2.1) / 2 := rfl

/-- `b = (d − m)/2`. -/
lemma angIdxEquiv_symm_b {n : ℕ} (q : AngIndex n) :
    ((angIdxEquiv n).symm q).b = (q.1.1 - q.1.2.1) / 2 := rfl

theorem contDiff_angY {n : ℕ} (q : AngIndex n) : ContDiff ℝ ∞ (angY q) :=
  contDiff_angYV _ _

theorem angBasis_ae {n : ℕ} (hn : 1 ≤ n) (q : AngIndex n) :
    angBasis hn q =ᵐ[JacobiSpectrum.sphereMeasure n] (angY q ∘ Subtype.val) := by
  have e : (angBasis hn q : Lp ℝ 2 (JacobiSpectrum.sphereMeasure n)) =
      angVec (volume : Measure (JacobiSpectrum.V n)) ((angIdxEquiv n).symm q) := by
    unfold angBasis
    exact congrFun (HilbertBasis.coe_mk _ _) q
  rw [e]
  exact angVec_ae _ _

theorem Aop_angY {n : ℕ} (hn : 1 ≤ n) (q : AngIndex n) :
    ∀ ζ : JacobiSpectrum.V n, ‖ζ‖ = 1 →
      Aop (fun x => (angY q x : ℂ)) ζ = (JacobiSpectrum.bigΛ n q.1.1 q.1.2.1 : ℂ) * angY q ζ := by
  intro ζ hζ
  have := nontrivial_V hn
  have h := Aop_angYV (volume : Measure (JacobiSpectrum.V n)) ((angIdxEquiv n).symm q) hζ
  have hfin : Module.finrank ℂ (JacobiSpectrum.V n) = n := finrank_euclideanSpace_fin
  rw [angY, h, angIdxEquiv_symm_val, hfin]

/-! ### Sanity checks -/

/-- The constants: `(d, m, ℓ) = (0, 0, 0)` is an index (`M_{0,0} = 1`), with `Λ_{0,0} = 0`. -/
example (n : ℕ) : ∃ q : AngIndex n, q.1 = (0, 0, 0) ∧ JacobiSpectrum.bigΛ n 0 0 = 0 :=
  ⟨⟨(0, 0, 0), le_refl 0, ⟨0, rfl⟩, by simp [JacobiSpectrum.mult]⟩, rfl, by
    simp [JacobiSpectrum.bigΛ]⟩

/-- The first level: the linear functions, `M_{1,1} = 2n` (`= dim_ℝ ℂⁿ`), `Λ_{1,1} = 2n − 2`
(the sharp CR Poincaré constant). -/
example (n : ℕ) : JacobiSpectrum.mult n 1 1 = 2 * n ∧
    JacobiSpectrum.bigΛ n 1 1 = 2 * n - 2 := by
  constructor
  · simp [JacobiSpectrum.mult]
  · simp [JacobiSpectrum.bigΛ]; ring

/-! ### Sanity checks -/

/-- The constants: `(d, m, ℓ) = (0, 0, 0)` is an index (`M_{0,0} = 1`), with `Λ_{0,0} = 0`. -/
example (n : ℕ) : ∃ q : AngIndex n, q.1 = (0, 0, 0) ∧ JacobiSpectrum.bigΛ n 0 0 = 0 :=
  ⟨⟨(0, 0, 0), le_refl 0, ⟨0, rfl⟩, by simp [JacobiSpectrum.mult]⟩, rfl, by
    simp [JacobiSpectrum.bigΛ]⟩

/-- The first level: the linear functions, `M_{1,1} = 2n` (`= dim_ℝ ℂⁿ`), `Λ_{1,1} = 2n − 2`
(the CR Poincaré constant). -/
example (n : ℕ) : JacobiSpectrum.mult n 1 1 = 2 * n ∧
    JacobiSpectrum.bigΛ n 1 1 = 2 * n - 2 := by
  constructor
  · simp [JacobiSpectrum.mult]
  · simp [JacobiSpectrum.bigΛ]; ring

end PansuC2.Spectrum
