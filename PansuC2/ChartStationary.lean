/-
CKL-RIG Lemma 3.1 and CKL-RIG Proposition 3.2 for the chart functionals , with the concrete forms
`δP₀ = deltaP`, `δV = deltaV`, `Hess_h = hessF` of `ChartForms.lean`.

* `VPStationary`: the first condition of `VPStable` (volume-preserving stationarity, for the families
  `δ_{λ(s)}∘(Id + sU)`, `U` smooth with compact support and `δV[U] = 0`).
* `vpStationary_iff`: stationary ⇔ `δP₀[W] = h δV[W]` for every `C¹` field `W`, `h` of CKL-RIG Lemma 3.1
  (`hStat`); `mult_eq_hStat`: no other multiplier is possible.
* `vpStable_iff`: stable ⇔ stationary and `Hess_h(W,W) ≥ 0` for every `C¹` field with `δV[W] = 0`
  (CKL-RIG Lemma 3.1, second part; the extension to `C¹` fields by `C¹` approximation and the bound of
  the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)).
* `hessF_DilC_eq`: CKL-RIG Proposition 3.2, `Hess_h(Dil,W) = −h δV[W]` for every `C¹` field `W`.
* `stabData`, `vpStable_iff_Q_nonneg`: CKL-RIG Proposition 3.2; `isPreconnected_of_vpStable`: CKL-RIG Proposition 3.2.
-/
module

public import PansuC2.ChartLocality

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### `C¹` sizes of combinations -/

omit [FiniteDimensional ℂ V] in
lemma jetNorm_add_le {X Y : V × ℝ → V × ℝ} {p : V × ℝ} (hX : DifferentiableAt ℝ X p)
    (hY : DifferentiableAt ℝ Y p) : jetNorm (X + Y) p ≤ jetNorm X p + jetNorm Y p := by
  unfold jetNorm
  rw [fderiv_add hX hY, Pi.add_apply]
  linarith [norm_add_le (X p) (Y p), norm_add_le (fderiv ℝ X p) (fderiv ℝ Y p)]

omit [FiniteDimensional ℂ V] in
lemma jetNorm_smul_le {X : V × ℝ → V × ℝ} {p : V × ℝ} (hX : DifferentiableAt ℝ X p) (k : ℝ) :
    jetNorm (k • X) p ≤ |k| * jetNorm X p := by
  unfold jetNorm
  rw [fderiv_const_smul hX k, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  have := ContinuousLinearMap.opNorm_smul_le k (fderiv ℝ X p)
  rw [Real.norm_eq_abs] at this
  linarith

omit [FiniteDimensional ℂ V] in
lemma jetNorm_neg {X : V × ℝ → V × ℝ} {p : V × ℝ} : jetNorm (-X) p = jetNorm X p := by
  unfold jetNorm
  rw [fderiv_neg, Pi.neg_apply, norm_neg, ContinuousLinearMap.opNorm_neg]

/-- If `|x| ≤ K ε` for every `ε ∈ (0, 1]`, then `x = 0`. -/
lemma eq_zero_of_abs_le_mul {x K : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → |x| ≤ K * ε) : x = 0 := by
  by_contra hx
  have hx' : 0 < |x| := abs_pos.mpr hx
  have hK : 0 < K := by
    have := h 1 one_pos le_rfl
    nlinarith
  set ε := min 1 (|x| / (2 * K))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have h1 := h ε hε (min_le_left _ _)
  have h2 : K * ε ≤ |x| / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (|x| / (2 * K))) hK.le
    calc K * ε ≤ K * (|x| / (2 * K)) := this
      _ = |x| / 2 := by field_simp
  linarith

/-- If `−K ε ≤ x` for every `ε ∈ (0, 1]`, then `0 ≤ x`. -/
lemma nonneg_of_forall_ge {x K : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → -(K * ε) ≤ x) : 0 ≤ x := by
  by_contra hx
  push Not at hx
  have hK : 0 < K := by
    have := h 1 one_pos le_rfl
    nlinarith
  set ε := min 1 (-x / (2 * K))
  have hε : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have h1 := h ε hε (min_le_left _ _)
  have h2 : K * ε ≤ -x / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (-x / (2 * K))) hK.le
    calc K * ε ≤ K * (-x / (2 * K)) := this
      _ = -x / 2 := by field_simp
  linarith

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c)
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) (N : V × ℝ → V × ℝ)

/-- The multiplier of CKL-RIG Lemma 3.1, `h = (2n+1)P₀(Σ)/((2n+2)|Ω|)`, with `P₀(Σ) = P_c(Id)`,
`|Ω| = V_c(Id)`. -/
def hStat : ℝ := ((𝔪 : ℝ) + 1) * σ.Pc b id / (((𝔪 : ℝ) + 2) * σ.Vc b N id)

/-- **Volume-preserving stationarity** (definition before CKL-RIG Lemma 3.1), for the families of
`VPStable`: `d/ds|₀ P_c(δ_{λ(s)}∘(Id + sU)) = 0` for every smooth compactly supported `U` with
`δV[U] = 0`. It is the first half of `VPStable`. -/
def VPStationary : Prop :=
  ∀ U : V × ℝ → V × ℝ, ContDiff ℝ ∞ U → HasCompactSupport U → σ.deltaV b N U = 0 →
    deriv (fun s => σ.Pc b (σ.vpFamily b N U s)) 0 = 0

variable {σ b N}

lemma VPStable.vpStationary (h : σ.VPStable b N) : σ.VPStationary b N :=
  fun U hU hc hδ => (h U hU hc hδ).1

/-- A smooth compactly supported field equal to `Dil` near `S` ("cut-off of `Dil` near `Σ`"). -/
lemma exists_DilC_cutoff (hS : IsCompact S) :
    ∃ D : V × ℝ → V × ℝ, ContDiff ℝ ∞ D ∧ HasCompactSupport D ∧ ∀ p ∈ S, D =ᶠ[𝓝 p] DilC := by
  obtain ⟨ψ, hψ, hψc, hψ1⟩ := exists_cutoff hS
  refine ⟨fun p => ψ p • DilC p, hψ.smul contDiff_DilC, hψc.smul_right, fun p hp => ?_⟩
  filter_upwards [hψ1 p hp] with q hq
  simp [hq]

/-- Along the volume-preserving family, `d/ds|₀ P_c(Ψ_s) = δP₀[U]` when `δV[U] = 0`. -/
lemma deriv_Pc_vpFamily_eq (hV : 0 < Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    (h0 : 0 < σ.Vc b N id) {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (hδ : σ.deltaV b N U = 0) :
    deriv (fun s => σ.Pc b (σ.vpFamily b N U s)) 0 = σ.deltaP b U := by
  rw [(σ.hasDerivAt_Pc_vpFamily hV b hN hU h0).deriv, hδ]
  simp

/-- CKL-RIG Lemma 3.1, proof, first step, for smooth compactly supported fields:
stationarity gives `δP₀[W] = h δV[W]` with `h` of CKL-RIG Lemma 3.1. -/
theorem VPStationary.deltaP_eq_smooth (hst : σ.VPStationary b N) (hV : 0 < Module.finrank ℂ V)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) (h0 : 0 < σ.Vc b N id) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) :
    σ.deltaP b W = σ.hStat b N * σ.deltaV b N W := by
  obtain ⟨D, hD, hDc, hDe⟩ := exists_DilC_cutoff hS
  have hD1 : ContDiff ℝ 1 D := hD.of_le (by simp)
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by simp)
  have hVD : σ.deltaV b N D = ((𝔪 : ℝ) + 2) * σ.Vc b N id := by
    rw [σ.deltaV_congr hDe, σ.deltaV_DilC b hN]
  have hPD : σ.deltaP b D = ((𝔪 : ℝ) + 1) * σ.Pc b id := by
    rw [σ.deltaP_congr hDe, σ.deltaP_DilC b hV hN]
  have hVD0 : 0 < σ.deltaV b N D := by rw [hVD]; positivity
  set lam := σ.deltaV b N W / σ.deltaV b N D
  set U := W + (-lam) • D
  have hDl : ContDiff ℝ ∞ ((-lam) • D) := hD.const_smul (-lam)
  have hU : ContDiff ℝ ∞ U := hW.add hDl
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by simp)
  have hUc : HasCompactSupport U := hWc.add (hDc.smul_left)
  have hD1' : ContDiff ℝ 1 ((-lam) • D) := hD1.const_smul (-lam)
  have hδU : σ.deltaV b N U = 0 := by
    rw [σ.deltaV_add hN hW1 hD1', σ.deltaV_smul hN hD1]
    simp only [lam]; field_simp; ring
  have hPU : σ.deltaP b U = 0 := by
    rw [← deriv_Pc_vpFamily_eq hV hN h0 hU1 hδU]; exact hst U hU hUc hδU
  rw [σ.deltaP_add hV hN hW1 hD1', σ.deltaP_smul hV hN hD1, hPD] at hPU
  rw [hStat]
  simp only [lam, hVD] at hPU
  have hV0 := h0.ne'
  field_simp at hPU ⊢
  linarith

/-- **CKL-RIG Lemma 3.1, first part, in form language** (`n ≥ 2`, `Σ` compact, `|Ω| = V_c(Id) > 0`):
`Σ` is volume-preserving stationary iff `δP₀[W] = h δV[W]` for every `C¹` field `W`, `h` of CKL-RIG Lemma 3.1
(CKL-RIG Lemma 3.1, second claim). The converse direction is the last sentence of the first paragraph of the
proof ("`δP₀[U] = h δV[U] = 0` along volume-preserving families"). -/
theorem vpStationary_iff (hn : 2 ≤ Module.finrank ℂ V) (hS : IsCompact S) (hN : IsUnitNormal S c N)
    (h0 : 0 < σ.Vc b N id) :
    σ.VPStationary b N ↔
      ∀ W : V × ℝ → V × ℝ, ContDiff ℝ 1 W → σ.deltaP b W = σ.hStat b N * σ.deltaV b N W := by
  have hV : 0 < Module.finrank ℂ V := by omega
  constructor
  · intro hst W hW
    obtain ⟨C, hC0, hC⟩ := σ.exists_forms_bound (b := b) (N := N) hn hN
    rw [← sub_eq_zero]
    refine eq_zero_of_abs_le_mul (K := C * (1 + |σ.hStat b N|)) fun ε hε _ => ?_
    obtain ⟨g, hg, hgc, hgε⟩ := exists_smooth_near hS hW hε
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    have hE1 : ContDiff ℝ 1 (g - W) := hg1.sub hW
    have hsplit : g = W + (g - W) := (add_sub_cancel W g).symm
    have hgP := hst.deltaP_eq_smooth hV hS hN h0 hg hgc
    rw [hsplit, σ.deltaP_add hV hN hW hE1, σ.deltaV_add hN hW hE1] at hgP
    obtain ⟨-, -, hP, hVb⟩ := hC (g - W) (g - W) hE1 hE1 ε ε hε.le hε.le hgε hgε
    have e : σ.deltaP b W - σ.hStat b N * σ.deltaV b N W =
        -σ.deltaP b (g - W) + σ.hStat b N * σ.deltaV b N (g - W) := by linarith
    rw [e]
    calc |-σ.deltaP b (g - W) + σ.hStat b N * σ.deltaV b N (g - W)|
        ≤ |σ.deltaP b (g - W)| + |σ.hStat b N| * |σ.deltaV b N (g - W)| := by
          rw [← abs_mul]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      _ ≤ C * ε + |σ.hStat b N| * (C * ε) := by gcongr
      _ = C * (1 + |σ.hStat b N|) * ε := by ring
  · intro h U hU hUc hδ
    have hU1 : ContDiff ℝ 1 U := hU.of_le (by simp)
    rw [deriv_Pc_vpFamily_eq hV hN h0 hU1 hδ, h U hU1, hδ, mul_zero]

/-- CKL-RIG Lemma 3.1: the multiplier is unique, `δP₀ = h δV` on `C¹` fields forces `h = (2n+1)P₀/((2n+2)|Ω|)`
(test with `Dil`, by homogeneity). -/
theorem mult_eq_hStat (hV : 0 < Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    (h0 : 0 < σ.Vc b N id) {h : ℝ}
    (hh : σ.deltaP b DilC = h * σ.deltaV b N DilC) : h = σ.hStat b N := by
  rw [σ.deltaP_DilC b hV hN, σ.deltaV_DilC b hN] at hh
  rw [hStat]
  have : (0 : ℝ) < ((𝔪 : ℝ) + 2) * σ.Vc b N id := by positivity
  field_simp
  linarith

/-- CKL-RIG Lemma 3.1: `h > 0` (when `P₀(Σ) > 0`). -/
lemma hStat_pos (hP : 0 < σ.Pc b id) (h0 : 0 < σ.Vc b N id) : 0 < σ.hStat b N := by
  unfold hStat; positivity

/-- At `δV[U] = 0`, the second derivative along the volume-preserving family is `Hess_h(U,U)`
(`U ∈ C²`, `n ≥ 2`; from `hasDerivAt_deriv_Pc_vpFamily_eq` and (V2) on the diagonal). -/
lemma deriv_deriv_Pc_vpFamily_eq (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    (h0 : 0 < σ.Vc b N id) {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 2 U) (hδ : σ.deltaV b N U = 0) :
    deriv (deriv fun s => σ.Pc b (σ.vpFamily b N U s)) 0 = σ.hessF b N (σ.hStat b N) U U := by
  rw [(σ.hasDerivAt_deriv_Pc_vpFamily_eq hn b hN hU h0 hδ).deriv, σ.hessF_self hn hN _ hU, hStat]

/-- **CKL-RIG Lemma 3.1, second part, extension to `C¹` fields**: if `Σ` is volume-preserving stable
(`VPStable`; `n ≥ 2`, `Σ` compact, `|Ω| > 0`), then `Hess_h(W,W) ≥ 0` for every `C¹` field `W` with
`δV[W] = 0`, `h` of CKL-RIG Lemma 3.1 ("approximation in `C¹`, followed by subtraction of
`δV/δV[Dil]·Dil` to restore `δV = 0`, together with the continuity in (V2)"). -/
theorem VPStable.hessF_nonneg (hst : σ.VPStable b N) (hn : 2 ≤ Module.finrank ℂ V)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) (h0 : 0 < σ.Vc b N id) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) (hδ : σ.deltaV b N W = 0) :
    0 ≤ σ.hessF b N (σ.hStat b N) W W := by
  have hV : 0 < Module.finrank ℂ V := by omega
  set h := σ.hStat b N
  obtain ⟨D, hD, hDc, hDe⟩ := exists_DilC_cutoff hS
  have hD1 : ContDiff ℝ 1 D := hD.of_le (by simp)
  have hVD : σ.deltaV b N D = ((𝔪 : ℝ) + 2) * σ.Vc b N id := by
    rw [σ.deltaV_congr hDe, σ.deltaV_DilC b hN]
  have hVD0 : 0 < σ.deltaV b N D := by rw [hVD]; positivity
  obtain ⟨C, hC0, hC⟩ := σ.exists_forms_bound (b := b) (N := N) hn hN
  obtain ⟨C', hC'0, hC'⟩ := σ.exists_hessF_bound (b := b) (N := N) hn hN h
  obtain ⟨aW, haW0, haW⟩ := exists_jetNorm_bound hS hW
  obtain ⟨aD, haD0, haD⟩ := exists_jetNorm_bound hS hD1
  set K1 := 1 + C * aD / σ.deltaV b N D
  have hK1 : 0 ≤ K1 := by positivity
  refine nonneg_of_forall_ge (K := 2 * C' * aW * K1 + C' * K1 ^ 2) fun ε hε hε1 => ?_
  obtain ⟨g, hg, hgc, hgε⟩ := exists_smooth_near hS hW hε
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hE1 : ContDiff ℝ 1 (g - W) := hg1.sub hW
  set lam := σ.deltaV b N g / σ.deltaV b N D
  have hDl : ContDiff ℝ ∞ ((-lam) • D) := hD.const_smul (-lam)
  have hDl1 : ContDiff ℝ 1 ((-lam) • D) := hD1.const_smul (-lam)
  set U := g + (-lam) • D
  have hU : ContDiff ℝ ∞ U := hg.add hDl
  have hUc : HasCompactSupport U := hgc.add hDc.smul_left
  have hδU : σ.deltaV b N U = 0 := by
    rw [σ.deltaV_add hN hg1 hDl1, σ.deltaV_smul hN hD1,
      show lam = σ.deltaV b N g / σ.deltaV b N D from rfl]
    field_simp; ring
  -- stability along the volume-preserving family of `U`
  have hQU : 0 ≤ σ.hessF b N h U U := by
    rw [← σ.deriv_deriv_Pc_vpFamily_eq hn hN h0 (hU.of_le (WithTop.coe_le_coe.mpr le_top)) hδU]
    exact (hst U hU hUc hδU).2
  -- `U = W + E`, `E` small in `C¹`
  set Ef := (g - W) + (-lam) • D
  have hEf1 : ContDiff ℝ 1 Ef := hE1.add hDl1
  have hUW : U = W + Ef := by
    simp only [U, Ef]; abel
  have hlam : |lam| ≤ C * ε / σ.deltaV b N D := by
    have hsplit : g = W + (g - W) := (add_sub_cancel W g).symm
    have hVg : σ.deltaV b N g = σ.deltaV b N (g - W) := by
      conv_lhs => rw [hsplit]
      rw [σ.deltaV_add hN hW hE1, hδ, zero_add]
    have := (hC (g - W) (g - W) hE1 hE1 ε ε hε.le hε.le hgε hgε).2.2.2
    simp only [lam, hVg, abs_div, abs_of_pos hVD0]
    exact div_le_div_of_nonneg_right this hVD0.le
  have hEε : ∀ p ∈ S, jetNorm Ef p ≤ K1 * ε := by
    intro p hp
    refine (jetNorm_add_le (hE1.differentiable one_ne_zero p) (hDl1.differentiable one_ne_zero p)).trans ?_
    have h2 := jetNorm_smul_le (hD1.differentiable one_ne_zero p) (-lam)
    rw [abs_neg] at h2
    have h3 : |lam| * jetNorm D p ≤ C * ε / σ.deltaV b N D * aD :=
      mul_le_mul hlam (haD p hp) (jetNorm_nonneg _ _) (by positivity)
    have h4 := hgε p hp
    have : K1 * ε = ε + C * ε / σ.deltaV b N D * aD := by simp only [K1]; field_simp
    linarith
  have hKε : 0 ≤ K1 * ε := by positivity
  have b1 := hC' W Ef hW hEf1 aW (K1 * ε) haW0 hKε haW hEε
  have b2 := hC' Ef Ef hEf1 hEf1 (K1 * ε) (K1 * ε) hKε hKε hEε hEε
  have hexp : σ.hessF b N h U U = σ.hessF b N h W W + 2 * σ.hessF b N h W Ef +
      σ.hessF b N h Ef Ef := by
    have hWE : ContDiff ℝ 1 (W + Ef) := hW.add hEf1
    rw [hUW, σ.hessF_add_left hn hN h hW hEf1 hWE, hessF_comm h W (W + Ef),
      hessF_comm h Ef (W + Ef), σ.hessF_add_left hn hN h hW hEf1 hW,
      σ.hessF_add_left hn hN h hW hEf1 hEf1, hessF_comm h Ef W]
    ring
  have hε2 : (K1 * ε) * (K1 * ε) ≤ K1 ^ 2 * ε := by
    have : ε * ε ≤ ε := by nlinarith
    calc (K1 * ε) * (K1 * ε) = K1 ^ 2 * (ε * ε) := by ring
      _ ≤ K1 ^ 2 * ε := mul_le_mul_of_nonneg_left this (by positivity)
  have c1 := (abs_le.mp b1).2
  have c2 := (abs_le.mp b2).2
  have c3 : C' * ((K1 * ε) * (K1 * ε)) ≤ C' * (K1 ^ 2 * ε) := mul_le_mul_of_nonneg_left hε2 hC'0
  have e : (2 * C' * aW * K1 + C' * K1 ^ 2) * ε = 2 * (C' * (aW * (K1 * ε))) + C' * (K1 ^ 2 * ε) := by
    ring
  rw [e]
  linarith

/-- **CKL-RIG Lemma 3.1, second part** (both directions; `n ≥ 2`, `Σ` compact, `|Ω| > 0`): `Σ` is
volume-preserving stable iff it is stationary and `Hess_h(W,W) ≥ 0` for every `C¹` field `W` with
`δV[W] = 0` (`h` of CKL-RIG Lemma 3.1). -/
theorem vpStable_iff (hn : 2 ≤ Module.finrank ℂ V) (hS : IsCompact S) (hN : IsUnitNormal S c N)
    (h0 : 0 < σ.Vc b N id) :
    σ.VPStable b N ↔ σ.VPStationary b N ∧ ∀ W : V × ℝ → V × ℝ, ContDiff ℝ 1 W →
      σ.deltaV b N W = 0 → 0 ≤ σ.hessF b N (σ.hStat b N) W W := by
  refine ⟨fun hst => ⟨hst.vpStationary, fun W hW hδ => hst.hessF_nonneg hn hS hN h0 hW hδ⟩,
    fun ⟨hstat, hH⟩ U hU hUc hδ => ⟨hstat U hU hUc hδ, ?_⟩⟩
  rw [σ.deriv_deriv_Pc_vpFamily_eq hn hN h0 (hU.of_le (WithTop.coe_le_coe.mpr le_top)) hδ]
  exact hH U (hU.of_le (by simp)) hδ

/-- **CKL-RIG Proposition 3.2** (concrete): at a volume-preserving stationary boundary,
`Hess_h(Dil, W) = −h δV[W]` for every `C¹` field `W` (`h` of CKL-RIG Lemma 3.1). -/
theorem VPStationary.hessF_DilC_eq (hst : σ.VPStationary b N) (hn : 2 ≤ Module.finrank ℂ V)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) (h0 : 0 < σ.Vc b N id) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) :
    σ.hessF b N (σ.hStat b N) DilC W = -(σ.hStat b N * σ.deltaV b N W) := by
  have hV : 0 < Module.finrank ℂ V := by omega
  have hP := (vpStationary_iff hn hS hN h0).mp hst
  rw [σ.hessF_DilC b hV hN _ hW, hP W hW, hP _ (contDiff_DilC_comp hW), hStat]
  have : (0 : ℝ) < ((𝔪 : ℝ) + 2) * σ.Vc b N id := by positivity
  field_simp
  ring

end HPerimeterData

/-! ### The space of `C¹` fields and the data of CKL-RIG Proposition 3.2 -/

variable (V) in
/-- The real vector space of `C¹` fields on `ℍⁿ` ("a field is a vector field of class `C¹`"). -/
def c1Fields : Submodule ℝ (V × ℝ → V × ℝ) where
  carrier := {W | ContDiff ℝ 1 W}
  add_mem' := fun {U W} hU hW => by
    simp only [Set.mem_ofPred_eq] at hU hW ⊢; exact hU.add hW
  zero_mem' := by simp only [Set.mem_ofPred_eq]; exact contDiff_const
  smul_mem' := fun k W hW => by
    simp only [Set.mem_ofPred_eq] at hW ⊢; exact hW.const_smul k

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c)
  {b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E} {N : V × ℝ → V × ℝ}

/-- `δV` as a linear functional on `C¹` fields. -/
def deltaVL (hN : IsUnitNormal S c N) : c1Fields V →ₗ[ℝ] ℝ where
  toFun W := σ.deltaV b N W.1
  map_add' U W := σ.deltaV_add hN U.2 W.2
  map_smul' k W := σ.deltaV_smul hN W.2 k

/-- `δP₀` as a linear functional on `C¹` fields (`n ≥ 1`). -/
def deltaPL (hV : 0 < Module.finrank ℂ V) (hN : IsUnitNormal S c N) : c1Fields V →ₗ[ℝ] ℝ where
  toFun W := σ.deltaP b W.1
  map_add' U W := σ.deltaP_add hV hN U.2 W.2
  map_smul' k W := σ.deltaP_smul hV hN W.2 k

/-- **(V2)**: `Hess_h` as a bilinear form on `C¹` fields (`n ≥ 2`). -/
def hessL (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) (h : ℝ) :
    LinearMap.BilinForm ℝ (c1Fields V) :=
  LinearMap.mk₂ ℝ (fun U W => σ.hessF b N h U.1 W.1)
    (fun U U' W => σ.hessF_add_left hn hN h U.2 U'.2 W.2)
    (fun k U W => σ.hessF_smul_left h U.2 k)
    (fun U W W' => by
      simp only [Submodule.coe_add]
      rw [hessF_comm, σ.hessF_add_left hn hN h W.2 W'.2 U.2, hessF_comm h W.1, hessF_comm h W'.1])
    (fun k U W => by
      simp only [Submodule.coe_smul, smul_eq_mul]
      rw [hessF_comm, σ.hessF_smul_left h W.2 k, hessF_comm h W.1])

/-- The dilation field as an element of `c1Fields`. -/
def DilF : c1Fields V := ⟨DilC, (contDiff_DilC : ContDiff ℝ 1 (DilC : V × ℝ → V × ℝ))⟩

/-- **The data of CKL-RIG Proposition 3.2**, concretely: `Hess = Hess_h` (the chart forms), `δV`, `Dil`, and
the multiplier `h` of CKL-RIG Lemma 3.1, at a volume-preserving stationary boundary (which gives
CKL-RIG Proposition 3.2, the field `hHD`). -/
def stabData (hn : 2 ≤ Module.finrank ℂ V) (hS : IsCompact S) (hN : IsUnitNormal S c N)
    (h0 : 0 < σ.Vc b N id) (hst : σ.VPStationary b N) : StabData (c1Fields V) where
  Hess := σ.hessL (b := b) hn hN (σ.hStat b N)
  hsymm U W := hessF_comm _ U.1 W.1
  δV := σ.deltaVL (b := b) hN
  D := DilF
  h := σ.hStat b N
  hD := by
    show 0 < σ.deltaV b N DilC
    rw [σ.deltaV_DilC b hN]; positivity
  hHD W := by
    show σ.hessF b N (σ.hStat b N) DilC W.1 = -σ.hStat b N * σ.deltaV b N W.1
    rw [hst.hessF_DilC_eq hn hS hN h0 W.2]; ring

/-- **CKL-RIG Proposition 3.2** (concrete): at a stationary boundary, `Σ` is volume-preserving stable iff
`𝒬(W,W) = Hess_h(W,W) + c_* δV[W]² ≥ 0` for every `C¹` field `W`. -/
theorem vpStable_iff_Q_nonneg (hn : 2 ≤ Module.finrank ℂ V) (hS : IsCompact S)
    (hN : IsUnitNormal S c N) (h0 : 0 < σ.Vc b N id) (hst : σ.VPStationary b N) :
    σ.VPStable b N ↔ ∀ W, 0 ≤ (σ.stabData hn hS hN h0 hst).Q W W := by
  rw [vpStable_iff hn hS hN h0, ← StabData.stable_iff]
  constructor
  · rintro ⟨-, h⟩ W hW
    exact h W.1 W.2 hW
  · intro h
    exact ⟨hst, fun W hW hδ => h ⟨W, hW⟩ hδ⟩

/-! ### CKL-RIG Proposition 3.2: stable boundaries are connected -/

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A smooth function equal to `1` near the compact set `A` and to `0` near the disjoint compact `B`. -/
lemma exists_smooth_sep {A B : Set (V × ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : Disjoint A B) : ∃ f : V × ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ p ∈ A, f =ᶠ[𝓝 p] 1) ∧
      ∀ p ∈ B, f =ᶠ[𝓝 p] 0 := by
  obtain ⟨δ, hδ, hdisj⟩ := hAB.exists_cthickenings hA hB.isClosed
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, V × ℝ) (n := ⊤)
    (Metric.isClosed_cthickening (δ := δ) (E := B)) (Metric.isClosed_cthickening (δ := δ) (E := A))
    hdisj.symm
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, fun p hp => ?_, fun p hp => ?_⟩
  · filter_upwards [Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ A hp)]
      with q hq
    exact hf1 (Metric.thickening_subset_cthickening δ A hq)
  · filter_upwards [Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ B hp)]
      with q hq
    exact hf0 (Metric.thickening_subset_cthickening δ B hq)

/-- `δP₀` of the localized dilation field `f·Dil` (`f = 1` near `A`, `f = 0` near `B`,
`Σ ⊆ A ∪ B`, `A ∩ Σ ≠ ∅`) is positive: it is `(2n+1)` times the horizontal perimeter of `A ∩ Σ`. -/
theorem deltaP_localDil_pos (hV : 0 < Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    {f : V × ℝ → ℝ} (hf : ContDiff ℝ 1 f) {A B : Set (V × ℝ)} (hSAB : S ⊆ A ∪ B)
    (hA1 : ∀ p ∈ A, f =ᶠ[𝓝 p] 1) (hB0 : ∀ p ∈ B, f =ᶠ[𝓝 p] 0) (hAne : (A ∩ S).Nonempty) :
    0 < σ.deltaP b (fun p => f p • DilC p) := by
  set Df : V × ℝ → V × ℝ := fun p => f p • DilC p
  have hDf : ContDiff ℝ 1 Df := hf.smul contDiff_DilC
  have hAe : ∀ p ∈ A, Df =ᶠ[𝓝 p] DilC := fun p hp => by
    filter_upwards [hA1 p hp] with q hq; simp [Df, hq]
  have hBe : ∀ p ∈ B, Df =ᶠ[𝓝 p] (0 : V × ℝ → V × ℝ) := fun p hp => by
    filter_upwards [hB0 p hp] with q hq; simp [Df, hq]
  -- the density: `(2n+1)|G|` over `A`, `0` over `B`
  have hdens : ∀ i, ∀ y ∈ (c i).U, (f =ᶠ[𝓝 ((c i).φ y)] 1) →
      pdot (c i) b Df y = ((𝔪 : ℝ) + 1) * ‖gdens0 (c i) b y‖ := by
    intro i y hy hf1
    have h1 : Df =ᶠ[𝓝 ((c i).φ y)] DilC := by
      filter_upwards [hf1] with q hq; simp [Df, hq]
    have h2 := eventuallyEq_comp_chart_at hy h1
    rw [← pdot_DilC b hy]
    simp only [pdot, gdot, gB_congr b h2]
  have hnn : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, 0 ≤ σ.χ i ((c i).φ y) * pdot (c i) b Df y := by
    intro i _ y hy
    rcases hSAB ((c i).mapsTo hy) with hA | hB
    · rw [hdens i y hy (hA1 _ hA)]
      exact mul_nonneg (σ.nonneg _ _) (by positivity)
    · rw [(densities_eq_zero_of_eventually b (eventuallyEq_comp_chart_at hy (hBe _ hB)) Df).2.2.1,
        mul_zero]
  obtain ⟨p, hpA, hpS⟩ := hAne
  obtain ⟨i, hi, hχ⟩ := σ.exists_pos hpS
  obtain ⟨y0, hy0, rfl⟩ := σ.support i hi _ hpS hχ.ne'
  have hU0 : (c i).U ∈ 𝓝 y0 := (c i).isOpen.mem_nhds hy0
  have hφc : ContinuousAt (c i).φ y0 := (c i).contDiff.continuousOn.continuousAt hU0
  -- near `y0`: in the chart, `χ > 0`, and `f = 1` near the image
  have hgood : ∀ᶠ y in 𝓝 y0, y ∈ (c i).U ∧ 0 < σ.χ i ((c i).φ y) ∧
      f =ᶠ[𝓝 ((c i).φ y)] 1 := by
    have h1 : ∀ᶠ y in 𝓝 y0, 0 < σ.χ i ((c i).φ y) :=
      ((σ.continuous i).continuousAt.comp hφc).eventually (lt_mem_nhds hχ)
    have h2 : ∀ᶠ y in 𝓝 y0, f =ᶠ[𝓝 ((c i).φ y)] 1 :=
      hφc.tendsto.eventually (hA1 _ hpA).eventually_nhds
    filter_upwards [hU0, h1, h2] with y a1 a2 a3 using ⟨a1, a2, a3⟩
  -- the characteristic set is null, so `G ≠ 0` somewhere in every neighbourhood
  have hfreq : ∃ᶠ y in 𝓝 y0, gdens0 (c i) b y ≠ 0 := by
    rw [Filter.frequently_iff]
    intro O hO
    by_contra hcon
    push Not at hcon
    have hsub : O ∩ (c i).U ⊆ {y | y ∈ (c i).U ∧ cofG b (c i).φ y = 0} := fun y hy =>
      ⟨hy.2, by rw [cofG_chart_eq b hy.2]; exact hcon y hy.1⟩
    have hpos : 0 < b.addHaar (O ∩ (c i).U) := Measure.measure_pos_of_mem_nhds _
      (Filter.inter_mem hO hU0)
    have hnull := addHaar_cofG_zero_eq_zero hV hE (hN.chart i) b b.addHaar
    exact absurd (measure_mono_null hsub hnull) hpos.ne'
  obtain ⟨y1, hy1G, hy1⟩ := (hfreq.and_eventually hgood.eventually_nhds).exists
  have hy1U := hy1.self_of_nhds.1
  have hGc : ContinuousAt (gdens0 (c i) b) y1 :=
    (continuousOn_gdens0 b).continuousAt ((c i).isOpen.mem_nhds hy1U)
  have hpos : ∀ᶠ y in 𝓝 y1, 0 < σ.χ i ((c i).φ y) * pdot (c i) b Df y := by
    filter_upwards [hy1, hGc.eventually (isOpen_ne.mem_nhds hy1G)] with y ⟨a1, a2, a3⟩ a4
    rw [hdens i y a1 a3]
    exact mul_pos a2 (mul_pos (by positivity) (norm_pos_iff.mpr a4))
  rw [σ.deltaP_eq' hV hN hDf]
  have hterm := setIntegral_pos_of_eventually (μ := b.addHaar) (c i).isOpen (hnn i hi)
    (σ.integrableOn_pdot hi hDf) hy1U hpos
  refine hterm.trans_le ?_
  exact Finset.single_le_sum (f := fun j => ∫ y in (c j).U, σ.χ j ((c j).φ y) * pdot (c j) b Df y
    ∂b.addHaar) (fun j hj => setIntegral_nonneg (c j).isOpen.measurableSet (hnn j hj)) hi

/-- `|Ω| = V_c(Id) > 0` forces `Σ ≠ ∅`. -/
lemma nonempty_of_Vc_pos (h0 : 0 < σ.Vc b N id) : S.Nonempty := by
  by_contra hS
  have : σ.Vc b N id = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hU : (c i).U = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]
      intro hy; exact hS ⟨_, (c i).mapsTo hy⟩
    rw [hU, Measure.restrict_empty, integral_zero_measure]
  linarith

/-- **CKL-RIG Proposition 3.2** (concrete): a volume-preserving stable boundary is connected
(`n ≥ 2`, `Σ` compact, `|Ω| = V_c(Id) > 0`). If `Σ = Σ_A ∪ Σ_B` with `Σ_A`, `Σ_B` disjoint, nonempty and
closed, the localized dilation fields `Dil_A = f·Dil`, `Dil_B = (1−f)·Dil` have `δV[Dil_A], δV[Dil_B] > 0`
(`h δV[Dil_A] = δP₀[Dil_A] = (2n+1) P₀(Σ_A)`), `Hess_h(Dil_A,Dil_A) = Hess_h(Dil,Dil_A)` by locality,
hence `𝒬(Dil_A,Dil_A) < 0` (`StabData.Q_component`), contradicting CKL-RIG Proposition 3.2. -/
theorem VPStable.isConnected (hst : σ.VPStable b N) (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S)
    (hN : IsUnitNormal S c N) (h0 : 0 < σ.Vc b N id) : IsConnected S := by
  have hV : 0 < Module.finrank ℂ V := by omega
  refine ⟨σ.nonempty_of_Vc_pos h0, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hS.isClosed]
  intro u v hu hv hSuv huv
  by_contra hcon
  push Not at hcon
  obtain ⟨hnu, hnv⟩ := hcon
  set A := S ∩ u
  set B := S ∩ v
  have hA : IsCompact A := hS.inter_right hu
  have hB : IsCompact B := hS.inter_right hv
  have hAB : Disjoint A B := huv.mono inter_subset_right inter_subset_right
  have hSAB : S ⊆ A ∪ B := fun p hp => (hSuv hp).elim (fun h => Or.inl ⟨hp, h⟩)
    (fun h => Or.inr ⟨hp, h⟩)
  have hAne : (A ∩ S).Nonempty := by
    obtain ⟨p, hpS, hpv⟩ := Set.not_subset.mp hnv
    exact ⟨p, ⟨hpS, (hSuv hpS).resolve_right hpv⟩, hpS⟩
  have hBne : (B ∩ S).Nonempty := by
    obtain ⟨p, hpS, hpu⟩ := Set.not_subset.mp hnu
    exact ⟨p, ⟨hpS, (hSuv hpS).resolve_left hpu⟩, hpS⟩
  obtain ⟨f, hf, hfA, hfB⟩ := exists_smooth_sep hA hB hAB
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hg1 : ContDiff ℝ 1 (fun p => 1 - f p) := contDiff_const.sub hf1
  set DA : V × ℝ → V × ℝ := fun p => f p • DilC p
  set DB : V × ℝ → V × ℝ := fun p => (1 - f p) • DilC p
  have hDA : ContDiff ℝ 1 DA := hf1.smul contDiff_DilC
  have hDB : ContDiff ℝ 1 DB := hg1.smul contDiff_DilC
  have hsumf : DA + DB = DilC := by
    funext p; simp only [DA, DB, Pi.add_apply, ← add_smul, add_sub_cancel, one_smul]
  have hstat := hst.vpStationary
  have hP := (vpStationary_iff hn hS hN h0).mp hstat
  have hPA := σ.deltaP_localDil_pos (b := b) hV hE hN hf1 hSAB hfA hfB hAne
  have hPB := σ.deltaP_localDil_pos (b := b) hV hE hN hg1 (A := B) (B := A)
    (fun p hp => (hSAB hp).symm)
    (fun p hp => by filter_upwards [hfB p hp] with q hq; simp [hq])
    (fun p hp => by filter_upwards [hfA p hp] with q hq; simp [hq]) hBne
  rw [hP _ hDA] at hPA
  rw [hP _ hDB] at hPB
  have hVsum : σ.deltaV b N DA + σ.deltaV b N DB = σ.deltaV b N DilC := by
    rw [← σ.deltaV_add hN hDA hDB, hsumf]
  have hVD : 0 < σ.deltaV b N DilC := by rw [σ.deltaV_DilC b hN]; positivity
  have hh : 0 < σ.hStat b N := by
    by_contra hh
    push Not at hh
    have := mul_le_mul_of_nonpos_left hVD.le hh
    rw [mul_zero, ← hVsum, mul_add] at this
    linarith
  have hvA : 0 < σ.deltaV b N DA := pos_of_mul_pos_right hPA hh.le
  have hvB : 0 < σ.deltaV b N DB := pos_of_mul_pos_right hPB hh.le
  -- the data of CKL-RIG Proposition 3.2 and the two localized dilations
  set SD := σ.stabData hn hS hN h0 hstat
  set Di : Fin 2 → c1Fields V := ![⟨DA, hDA⟩, ⟨DB, hDB⟩]
  have hsum : ∑ i, Di i = SD.D := by
    apply Subtype.ext
    simp only [Fin.sum_univ_two, Submodule.coe_add, Di, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hsumf
  have hdisj : ∀ p ∈ S, DA =ᶠ[𝓝 p] 0 ∨ DB =ᶠ[𝓝 p] 0 := by
    intro p hp
    rcases hSAB hp with hpA | hpB
    · right; filter_upwards [hfA p hpA] with q hq; simp [DB, hq]
    · left; filter_upwards [hfB p hpB] with q hq; simp [DA, hq]
  have hloc : ∀ i, SD.Hess (Di i) (Di i) = SD.Hess SD.D (Di i) := by
    intro i
    rw [← hsum, Fin.sum_univ_two, map_add, LinearMap.add_apply]
    have h01 : SD.Hess (Di 0) (Di 1) = 0 :=
      σ.hessF_eq_zero_of_disjoint _ hdisj
    have h10 : SD.Hess (Di 1) (Di 0) = 0 := by
      rw [SD.hsymm]; exact h01
    fin_cases i
    · simp [h10]
    · simp [h01]
  have hpos : ∀ i, 0 < SD.δV (Di i) := by
    intro i; fin_cases i
    · exact hvA
    · exact hvB
  have hneg := SD.Q_component Di hsum hloc hpos hh 0 1 (by decide)
  have hnn := (σ.vpStable_iff_Q_nonneg hn hS hN h0 hstat).mp hst (Di 0)
  exact absurd hnn (not_le.mpr hneg)

end HPerimeterData

end PansuC2
