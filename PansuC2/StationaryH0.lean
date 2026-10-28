/-
**CKL-RIG Lemma 3.1, first part, in its `H₀` form, both directions**: a volume-preserving stationary
boundary has `H₀ ≡ h` on `Σ_reg`, `h` the constant of CKL-RIG Lemma 3.1; conversely `H₀ ≡ h` implies
stationarity.

"Only if": by CKL-JS Proposition 2.7 (`HPerimeterData.firstVariation`), stationarity gives
`∫_Σ (H₀ − h) φ_W dσ_H = 0` for every `C¹` field `W`. If `H₀(p₀) ≠ h` at a noncharacteristic point,
`H₀` is continuous on `Σ_reg` (`continuousOn_H0C`) and chart independent (`H0C_trans`), so
`±(H₀ − h) > 0` near `p₀`; the field `W = ψ n₀` (`ψ` a bump at `p₀`, `n₀ = N(p₀)` in coordinates) has
`φ_W ≥ 0`, `> 0` at `p₀`, and gives a nonzero integral.
-/
module

public import PansuC2.FirstVariation

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : Set (V × ℝ)}

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

namespace HPerimeterData

variable {c : ι → C2Chart E S} {σ : HPerimeterData S c} {N : V × ℝ → V × ℝ}

/-- **CKL-RIG Lemma 3.1, "only if", last step**: at a volume-preserving stationary boundary, `H₀ ≡ h` on
`Σ_reg` with `h` the constant of CKL-RIG Lemma 3.1 (in every chart of the atlas). -/
theorem VPStationary.hZeroEq (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) (h0 : 0 < σ.Vc (σ.cbasis h) N id)
    (hst : σ.VPStationary (σ.cbasis h) N) : HZeroEq c N (σ.hStat (σ.cbasis h) N) := by
  classical
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  set hh := σ.hStat b N
  have hFV := σ.firstVariation hn h hN
  intro i0 y0 hy0 hreg0
  by_contra hne
  -- a chart of the partition through `p₀`
  set p0 := (c i0).φ y0
  have hp0 : p0 ∈ S := (c i0).mapsTo hy0
  obtain ⟨k, hk, hχk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [σ.sum_eq_one p0 hp0]; exact one_ne_zero)
  obtain ⟨x0, hx0, hx0p⟩ := σ.support k hk p0 hp0 hχk
  have hy0o : y0 ∈ overlap (c i0) (c k) := ⟨hy0, x0, hx0, hx0p⟩
  have htr0 : trans (c i0) (c k) y0 = x0 := trans_eq (σ.injOn k hk) hy0o hx0 hx0p
  have hreg : (N ((c k).φ x0)).1 ≠ 0 := by rw [hx0p]; exact hreg0
  have hHk : H0C (c k) N x0 = H0C (c i0) N y0 := by
    rw [H0C_trans hE (hN.chart i0) (hN.chart k) (σ.injOn k hk) hy0o hreg0, htr0]
  set s : ℝ := if 0 < H0C (c k) N x0 - hh then 1 else -1
  have hs : 0 < s * (H0C (c k) N x0 - hh) := by
    have : H0C (c k) N x0 - hh ≠ 0 := by rw [hHk]; exact sub_ne_zero.mpr hne
    simp only [s]
    split_ifs with h1
    · linarith
    · have : H0C (c k) N x0 - hh < 0 := lt_of_le_of_ne (not_lt.mp h1) this
      linarith
  set n0 := ofFrameC p0 (N p0)
  have hn0 : g1pair (ofProd p0) (N p0) n0 = 1 := by
    have := g1Lin_ofFrameC (p := p0) (hN.unit p0 hp0); rwa [g1Lin_apply] at this
  -- a neighbourhood of `x₀` where the sign and the transversality persist
  have hφk : ContinuousAt (c k).φ x0 := (c k).continuousAt hx0
  have hNk : ContinuousAt (fun x => N ((c k).φ x)) x0 :=
    (hN.chart k).contDiff.continuousOn.continuousAt ((c k).isOpen.mem_nhds hx0)
  have e1 := eventually_reg (hN.chart k) hx0 hreg
  have e2 : ∀ᶠ x in 𝓝 x0, 0 < s * (H0C (c k) N x - hh) := by
    have hc := (continuousOn_H0C hE (hN.chart k)).continuousAt
      ((isOpen_reg (hN.chart k)).mem_nhds ⟨hx0, hreg⟩)
    exact Filter.Tendsto.eventually_const_lt hs
      (continuousAt_const.mul (hc.sub continuousAt_const))
  have e3 : ∀ᶠ x in 𝓝 x0, 0 < g1pair (ofProd ((c k).φ x)) (N ((c k).φ x)) n0 := by
    have hc := continuousAt_g1pair_comp hφk hNk (fun _ => n0) continuousAt_const
    have : 0 < g1pair (ofProd ((c k).φ x0)) (N ((c k).φ x0)) n0 := by rw [hx0p, hn0]; exact one_pos
    exact Filter.Tendsto.eventually_const_lt this hc
  obtain ⟨O, hO, hOo, hx0O⟩ := eventually_nhds_iff.mp (e1.and (e2.and e3))
  -- an ambient neighbourhood `B` of `p₀` with `B ∩ S ⊆ φ_k(O)`
  have hOS : (c k).φ '' O ∈ 𝓝[S] p0 := by
    rw [← hx0p]; exact (c k).nhds_image x0 hx0 O (hOo.mem_nhds hx0O)
  obtain ⟨B, hBo, hp0B, hBS⟩ := mem_nhdsWithin.mp hOS
  obtain ⟨ψ, hψs, -, hψc, hψr, hψ1⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hBo.mem_nhds hp0B)
  have hψ0 : ∀ p, 0 ≤ ψ p := fun p => (hψr ⟨p, rfl⟩).1
  set W : V × ℝ → V × ℝ := fun p => ψ p • n0
  have hW : ContDiff ℝ 1 W := (hψc.of_le (by exact_mod_cast le_top)).smul contDiff_const
  -- the points of `S` where `W ≠ 0` lie in `φ_k(O)`
  have hpt : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 →
      0 ≤ s * ((H0C (c i) N y - hh) * speedC (c i) N W y) := by
    intro i hi y hy hregy
    have hsp : speedC (c i) N W y = ψ ((c i).φ y) *
        (g1pair (ofProd ((c i).φ y)) (N ((c i).φ y)) n0 / ‖(N ((c i).φ y)).1‖) := by
      simp only [speedC, W]
      rw [← g1Lin_apply, map_smul, g1Lin_apply, smul_eq_mul]; ring
    by_cases hψy : ψ ((c i).φ y) = 0
    · rw [hsp, hψy]; simp
    · have hmem : (c i).φ y ∈ B ∩ S := ⟨hψs (subset_tsupport _ hψy), (c i).mapsTo hy⟩
      obtain ⟨x, hxO, hxy⟩ := hBS hmem
      have hxU := (hO x hxO).1.1
      have hyo : y ∈ overlap (c i) (c k) := ⟨hy, x, hxU, hxy⟩
      have htr : trans (c i) (c k) y = x := trans_eq (σ.injOn k hk) hyo hxU hxy
      have hH : H0C (c i) N y = H0C (c k) N x := by
        rw [H0C_trans hE (hN.chart i) (hN.chart k) (σ.injOn k hk) hyo hregy, htr]
      have hg : 0 < g1pair (ofProd ((c i).φ y)) (N ((c i).φ y)) n0 := by
        rw [← hxy]; exact (hO x hxO).2.2
      have hpos : 0 ≤ speedC (c i) N W y := by
        rw [hsp]
        exact mul_nonneg (hψ0 _) (div_nonneg hg.le (norm_nonneg _))
      have := (hO x hxO).2.1
      rw [hH]
      nlinarith
  -- integrability and the contradiction
  have hint : σ.Integrable N fun i y => s * ((H0C (c i) N y - hh) * speedC (c i) N W y) := by
    intro i hi
    have h1 : IntegrableOn (fun x => s * (σ.weight N i x * ((H0C (c i) N x - hh) *
        speedC (c i) N W x))) (c i).U σ.basis.addHaar := ((hFV W hW hh).1 i hi).const_mul s
    exact h1.congr_fun (fun y _ => by ring) (c i).isOpen.measurableSet
  have hzero : σ.integral N (fun i y => s * ((H0C (c i) N y - hh) * speedC (c i) N W y)) = 0 := by
    have h1 := hst.integral_H0_speed_eq_zero hn hS hN h0 hFV hW
    have : σ.integral N (fun i y => s * ((H0C (c i) N y - hh) * speedC (c i) N W y)) =
        s * σ.integral N (fun i y => (H0C (c i) N y - hh) * speedC (c i) N W y) := by
      simp only [HPerimeterData.integral, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      congr 1; funext y; ring
    rw [this, h1, mul_zero]
  have hpos : ∀ᶠ x in 𝓝 x0, 0 < σ.weight N k x *
      (s * ((H0C (c k) N x - hh) * speedC (c k) N W x)) := by
    have hw0 : 0 < σ.weight N k x0 := by
      refine mul_pos (lt_of_le_of_ne (σ.nonneg k _) (by rw [hx0p]; exact hχk.symm)) ?_
      rw [← sigmaHDensity_reindex (c k) N σ.basis (finCongr h), ← norm_cofG_chart (hN.chart k) _ hx0]
      refine norm_pos_iff.mpr ?_
      rw [← gdens0_eq_cofG _ hx0]
      exact fun h' => hreg ((gdens0_eq_zero_iff _ (hN.chart k) hx0).mp h')
    have ew := Filter.Tendsto.eventually_const_lt hw0
      ((σ.continuousOn_weight hN k).continuousAt ((c k).isOpen.mem_nhds hx0))
    have eψ : ∀ᶠ x in 𝓝 x0, 0 < ψ ((c k).φ x) := by
      have : 0 < ψ ((c k).φ x0) := by rw [hx0p, hψ1]; exact one_pos
      exact Filter.Tendsto.eventually_const_lt this ((hψc.continuous.continuousAt).comp hφk)
    filter_upwards [ew, eψ, hOo.mem_nhds hx0O] with x hwx hψx hxO
    obtain ⟨⟨hxU, hrx⟩, hsx, hgx⟩ := hO x hxO
    have hsp : speedC (c k) N W x = ψ ((c k).φ x) *
        (g1pair (ofProd ((c k).φ x)) (N ((c k).φ x)) n0 / ‖(N ((c k).φ x)).1‖) := by
      simp only [speedC, W]
      rw [← g1Lin_apply, map_smul, g1Lin_apply, smul_eq_mul]; ring
    have hspp : 0 < speedC (c k) N W x := by
      rw [hsp]; exact mul_pos hψx (div_pos hgx (norm_pos_iff.mpr hrx))
    have : 0 < s * ((H0C (c k) N x - hh) * speedC (c k) N W x) := by
      rw [← mul_assoc]; exact mul_pos hsx hspp
    exact mul_pos hwx this
  have := σ.integral_pos_of_chart hint hpt hk hx0 hpos
  linarith

/-- **CKL-RIG Lemma 3.1, first part, `H₀` form, both directions** (`n ≥ 2`, `Σ` compact, `|Ω| > 0`):
`Σ` is volume-preserving stationary iff `H₀ ≡ h` on `Σ_reg` for some constant `h`; then `h` is the
constant of CKL-RIG Lemma 3.1. -/
theorem vpStationary_iff_HZeroEq (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) (h0 : 0 < σ.Vc (σ.cbasis h) N id) :
    σ.VPStationary (σ.cbasis h) N ↔ ∃ hh : ℝ, HZeroEq c N hh := by
  constructor
  · intro hst
    exact ⟨_, hst.hZeroEq hn h hS hN h0⟩
  · rintro ⟨hh, hH⟩
    exact (vpStationary_of_HZeroEq hn hS hN h0 (σ.firstVariation hn h hN) hH).1

/-- **`δV[X_F] = I_F`** (the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality) + CKL-RIG Lemma 3.4): for any `C¹` field `X` that agrees on `Σ`
with the test field `X_F(p) = Dil_{𝒞(p)}(p)` (`XFExt`), `δV[X] = ∫_Σ F dσ_H`. This reduces the input
`dV_XF` of the rigidity theorem to the existence of a `C¹` extension of `X_F` off `Σ` (CKL-RIG Lemma 3.4). -/
theorem deltaV_eq_IF (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {X : V × ℝ → V × ℝ} (hX : ContDiff ℝ 1 X)
    (hXS : ∀ p ∈ S, X p = XFExt p (N p)) : σ.deltaV (σ.cbasis h) N X = σ.IF N := by
  rw [σ.deltaV_eq_integral_speed hV h hN hX, IF]
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  by_cases h0 : (N ((c i).φ y)).1 = 0
  · simp [weight_eq_zero h0]
  · show σ.weight N i y * speedC (c i) N X y = σ.weight N i y * FC (c i) N y
    congr 1
    have hu := hN.unit _ ((c i).mapsTo hy)
    have hspeed := test_field_speed (Heis.ofProd ((c i).φ y)) hu h0
    rw [XF_eq_XFExt _ hu, Heis.toProd_ofProd, ← hXS _ ((c i).mapsTo hy)] at hspeed
    rw [speedC, hspeed, FC, tiltC]
    have htan : (N ((c i).φ y)).2 / ‖(N ((c i).φ y)).1‖ = Real.tan (tiltOf (N ((c i).φ y))) := by
      rw [Real.tan_eq_sin_div_cos, sin_tiltOf hu, cos_tiltOf hu]
    rw [htan, Fp_tan (abs_tiltOf hu h0)]

end HPerimeterData

end PansuC2

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : Set (V × ℝ)}

attribute [local instance] InnerProductSpace.complexToReal

/-- **CKL-RIG Theorem 1.1 with genuine stability, with `δV[X_F] = I_F` derived**: as
`C2_rigidity_of_VPStable'`, with the input `dV_XF` replaced by the condition that the `C¹` field `XF`
restricts on `Σ` to the test field `X_F(p) = Dil_{𝒞(p)}(p)` (CKL-RIG Lemma 3.4: only the existence of a
`C¹` extension of `X_F` off `Σ` remains assumed). -/
theorem C2_rigidity_of_VPStable_XF (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hS : IsCompact S) (c : ι → C2Chart E S)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (σ : HPerimeterData S c)
    (hst : σ.VPStable (σ.cbasis (finrank_E_eq hE)) N)
    (h0 : 0 < σ.Vc (σ.cbasis (finrank_E_eq hE)) N id)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)))
    (XF : c1Fields V) (hXF : ∀ p ∈ S, XF.1 p = XFExt p (N p))
    (IFLF : ℝ)
    (hess_XF : σ.hessF (σ.cbasis (finrank_E_eq hE)) N (2 * (Module.finrank ℂ V : ℝ)) XF.1 XF.1 = IFLF)
    (step2 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)) →
      IFLF = -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N)
    (flux : 2 * (Module.finrank ℂ V : ℝ) * σ.IF N =
      (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N - σ.beta N)
    (int_one : σ.Integrable N fun _ _ => 1)
    (int_F : σ.Integrable N fun i y => FC (c i) N y)
    (int_beta : σ.Integrable N fun i y => ZuC (c i) N y + 1)
    (int_energy : σ.Integrable N fun i y => centreEnergyC (c i) N y)
    (int_Eu : σ.Integrable N fun i y => EuSqC (c i) N y) :
    ∃ a : Heis V, S = modelSet a ∧ ∀ p ∈ S, IsOutwardNormalAt a p (N p) :=
  C2_rigidity_of_VPStable' hn hE hS c hN σ hst h0 hH0 XF
    (σ.deltaV_eq_IF (by omega) (finrank_E_eq hE) hN XF.2 hXF) IFLF hess_XF step2 flux int_one int_F
    int_beta int_energy int_Eu

end PansuC2
