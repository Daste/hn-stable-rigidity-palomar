/-
**CKL-RIG Lemma 3.4**, the extension step: "Extend `X_F` to a `C¹` field near `Σ` (a field in the sense of
the stability setting)".

The unit normal `N` is `C¹` along the charts. Near a chart point `φ(y₀)` the map
`Φ(y, r) = φ(y) + r n₀` (`n₀` transversal to `range Dφ_{y₀}`) is a `C¹` local diffeomorphism
(inverse function theorem), and `N ∘ φ ∘ pr₁ ∘ Φ⁻¹` is a `C¹` ambient function equal to `N` on `S`
near `φ(y₀)` ("constant along the lines `r ↦ φ(y) + r n₀`", the source's "constantly along normal
lines" with a transversal direction instead of the normal). A smooth partition of unity on a
neighbourhood of the compact `S` glues these into a `C¹` ambient `N̄` with `N̄ = N` on `S`, and
`X(p) = XFExt(p, N̄(p))` is a `C¹` field with `X = X_F` on `S` (`contDiff_XFExt`).
-/
module

public import PansuC2.EnergyIntegrable
public import PansuC2.FluxIdentity
public import PansuC2.RigidityStable
public import PansuC2.StationaryH0

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

variable {S : Set (V × ℝ)}

/-- Local `C¹` extension of a function which is `C¹` along a chart. -/
lemma exists_local_extension (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (ch : C2Chart E S) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V × ℝ → F}
    (hg : ContDiffOn ℝ 1 (g ∘ ch.φ) ch.U) {y₀ : E} (hy₀ : y₀ ∈ ch.U) :
    ∃ O : Set (V × ℝ), IsOpen O ∧ ch.φ y₀ ∈ O ∧ ∃ gl : V × ℝ → F, ContDiffOn ℝ 1 gl O ∧
      ∀ p ∈ O, p ∈ S → gl p = g p := by
  obtain ⟨e, n0, he⟩ := exists_transversal_equiv hE ch hy₀
  set Φ : E × ℝ → V × ℝ := fun q => ch.φ q.1 + q.2 • n0
  have hφ : ContDiffAt ℝ 2 ch.φ y₀ := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy₀)
  have hΦc : ContDiffAt ℝ 1 Φ (y₀, 0) :=
    ((hφ.of_le (by norm_num)).comp (y₀, 0) contDiffAt_fst).add
      (contDiffAt_snd.smul contDiffAt_const)
  have hΦd : HasFDerivAt Φ (e : (E × ℝ) →L[ℝ] V × ℝ) (y₀, 0) := by
    have h1 := ((hφ.differentiableAt (by norm_num)).hasFDerivAt.comp (y₀, (0 : ℝ))
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (y₀, (0 : ℝ))))).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (y₀, (0 : ℝ)))).smul_const n0)
    have he' : (e : (E × ℝ) →L[ℝ] V × ℝ) = (fderiv ℝ ch.φ y₀).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight n0 := by
      refine ContinuousLinearMap.ext fun q => ?_
      simp [he]
    rw [he']
    exact h1
  set L := hΦc.localInverse hΦd one_ne_zero
  have hLΦ : L (Φ (y₀, 0)) = (y₀, 0) := hΦc.localInverse_apply_image hΦd one_ne_zero
  have hΦ0 : Φ (y₀, 0) = ch.φ y₀ := by simp [Φ]
  have hLc : ContDiffAt ℝ 1 L (ch.φ y₀) := by
    have := hΦc.to_localInverse hΦd one_ne_zero
    rwa [hΦ0] at this
  -- the local extension
  set gl : V × ℝ → F := fun p => g (ch.φ (L p).1)
  have hev1 : ∀ᶠ p in 𝓝 (ch.φ y₀), ContDiffAt ℝ 1 L p := hLc.eventually (by simp)
  have hev2 : ∀ᶠ p in 𝓝 (ch.φ y₀), (L p).1 ∈ ch.U := by
    have hcont : ContinuousAt (fun p => (L p).1) (ch.φ y₀) := hLc.continuousAt.fst
    have : (L (ch.φ y₀)).1 = y₀ := by rw [← hΦ0, hLΦ]
    exact hcont.preimage_mem_nhds (by rw [this]; exact ch.isOpen.mem_nhds hy₀)
  have hev : ∀ᶠ p in 𝓝 (ch.φ y₀), ContDiffAt ℝ 1 gl p := by
    filter_upwards [hev1, hev2] with p hp1 hp2
    have hgφ : ContDiffAt ℝ 1 (g ∘ ch.φ) (L p).1 := hg.contDiffAt (ch.isOpen.mem_nhds hp2)
    exact ContDiffAt.comp (g := g ∘ ch.φ) (f := fun p => (L p).1) p hgφ hp1.fst
  -- agreement on `S`
  have hW : ∀ᶠ y in 𝓝 y₀, L (Φ (y, 0)) = (y, 0) := by
    have h1 := (hΦc.hasStrictFDerivAt' hΦd one_ne_zero).eventually_left_inverse
    have hct : Tendsto (fun y : E => (y, (0 : ℝ))) (𝓝 y₀) (𝓝 (y₀, 0)) :=
      continuousAt_id.prodMk continuousAt_const
    exact hct.eventually h1
  obtain ⟨W, hWn, hWL⟩ := hW.exists_mem
  have hS : ch.φ '' (W ∩ ch.U) ∈ 𝓝[S] (ch.φ y₀) :=
    ch.nhds_image y₀ hy₀ _ (Filter.inter_mem hWn (ch.isOpen.mem_nhds hy₀))
  obtain ⟨O2, hO2o, hO2m, hO2S⟩ := mem_nhdsWithin.mp hS
  obtain ⟨O1, hO1s, hO1o, hO1m⟩ := mem_nhds_iff.mp hev
  refine ⟨O1 ∩ O2, hO1o.inter hO2o, ⟨hO1m, hO2m⟩, gl, fun p hp =>
    (show ContDiffAt ℝ 1 gl p from hO1s hp.1).contDiffWithinAt, fun p hp hpS => ?_⟩
  obtain ⟨y, ⟨hyW, -⟩, rfl⟩ := hO2S ⟨hp.2, hpS⟩
  have : L (ch.φ y) = (y, 0) := by
    have := hWL y hyW
    simpa [Φ] using this
  simp [gl, this]

/-- A function on `S` which is `C¹` along the charts of an atlas of the compact `S` has a `C¹`
ambient extension. -/
theorem exists_contDiff_extension (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hS : IsCompact S) {ι : Type*} (c : ι → C2Chart E S)
    (hcov : ∀ p ∈ S, ∃ i, p ∈ (c i).φ '' (c i).U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V × ℝ → F}
    (hg : ∀ i, ContDiffOn ℝ 1 (g ∘ (c i).φ) (c i).U) :
    ∃ gb : V × ℝ → F, ContDiff ℝ 1 gb ∧ ∀ p ∈ S, gb p = g p := by
  classical
  have hloc : ∀ p : S, ∃ O : Set (V × ℝ), IsOpen O ∧ (p : V × ℝ) ∈ O ∧
      ∃ gl : V × ℝ → F, ContDiffOn ℝ 1 gl O ∧ ∀ q ∈ O, q ∈ S → gl q = g q := by
    intro p
    obtain ⟨i, y, hy, hyp⟩ := hcov p p.2
    rw [← hyp]
    exact exists_local_extension hE (c i) (hg i) hy
  choose O hOo hOm gl hgl hglS using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V × ℝ) hS.isClosed O hOo
    fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hOm _⟩
  refine ⟨fun q => ∑ᶠ j, ρ j q • gl j q, ?_, fun q hq => ?_⟩
  · have := hρ.contMDiff_finsum_smul (n := 1) hOo fun j =>
      (contMDiffOn_iff_contDiffOn (𝕜 := ℝ)).mpr (hgl j)
    exact contMDiff_iff_contDiff.mp this
  · have h1 : ∀ j, ρ j q • gl j q = ρ j q • g q := by
      intro j
      by_cases h : ρ j q = 0
      · simp [h]
      · rw [hglS j q (hρ j (subset_tsupport _ h)) hq]
    simp only [h1]
    rw [← finsum_smul, ρ.sum_eq_one hq, one_smul]

/-- **CKL-RIG Lemma 3.4, extension**: on a compact atlas hypersurface with `C¹` unit normal, the test
field `X_F(p) = Dil_{𝒞(p)}(p) = XFExt(p, N(p))` is the restriction to `S` of a `C¹` ambient field. -/
theorem exists_XF_extension (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hS : IsCompact S) {ι : Type*} (c : ι → C2Chart E S)
    (hcov : ∀ p ∈ S, ∃ i, p ∈ (c i).φ '' (c i).U) {N : V × ℝ → V × ℝ}
    (hN : IsUnitNormal S c N) :
    ∃ X : V × ℝ → V × ℝ, ContDiff ℝ 1 X ∧ ∀ p ∈ S, X p = XFExt p (N p) := by
  obtain ⟨Nb, hNb, hNbS⟩ := exists_contDiff_extension hE hS c hcov hN.contDiff
  refine ⟨fun p => XFExt p (Nb p), contDiff_XFExt.comp (contDiff_id.prodMk hNb), fun p hp => ?_⟩
  simp only [hNbS p hp]

lemma HPerimeterData.exists_chart {ι : Type*} {c : ι → C2Chart E S} (σ : HPerimeterData S c)
    {p : V × ℝ} (hp : p ∈ S) : ∃ i, p ∈ (c i).φ '' (c i).U := by
  obtain ⟨i, hi, hχ⟩ := σ.exists_pos hp
  exact ⟨i, σ.support i hi p hp hχ.ne'⟩

variable [MeasurableSpace E] [BorelSpace E] {ι : Type*}

/-- **CKL-RIG Theorem 1.1**: as `C2_rigidity_of_VPStable_XF`, with the existence of the
`C¹` extension of `X_F` (CKL-RIG Lemma 3.4), CKL-RIG Proposition 4.4 (`flux_identity`) and all finiteness
inputs (`integrable_one`, `integrable_F`, `integrable_beta`, `integrable_energy`, `integrable_Eu`)
proved. Remaining inputs: CKL-RIG Proposition 4.6, stated for every `C¹` field restricting to `X_F` on `S`
(as in the source, `Hess(X_F, X_F) = ∫ F·LF` for any such field), and CKL-RIG Theorem 4.1 Step 2. -/
theorem C2_rigidity_of_VPStable_B (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S) (c : ι → C2Chart E S)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq hE)) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq hE)) N id)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)))
    (IFLF : ℝ)
    (hess_XF : ∀ XF : c1Fields V, (∀ p ∈ S, XF.1 p = XFExt p (N p)) →
      σ.hessF (σ.cbasis (finrank_E_eq hE)) N (2 * (Module.finrank ℂ V : ℝ)) XF.1 XF.1 = IFLF)
    (step2 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)) →
      IFLF = -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N) :
    ∃ a : Heis V, S = modelSet a ∧ ∀ p ∈ S, IsOutwardNormalAt a p (N p) := by
  have hV : 0 < Module.finrank ℂ V := by omega
  have h := finrank_E_eq hE
  obtain ⟨X, hX, hXS⟩ := exists_XF_extension hE hS c (fun p hp => σ.exists_chart hp) hN
  exact C2_rigidity_of_VPStable_XF hn hE hS c hN σ hst h0 hH0 ⟨X, hX⟩ hXS IFLF
    (hess_XF ⟨X, hX⟩ hXS) step2 (σ.flux_identity hV h hN) (σ.integrable_one hV h hN)
    (σ.integrable_F hV h hN) (σ.integrable_beta hV h hN) (σ.integrable_energy hV h hN)
    (σ.integrable_Eu hV h hN)

end PansuC2
