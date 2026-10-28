/-
Basic conventions for `ℍⁿ = ℂⁿ × ℝ`.

`ℂⁿ` is replaced by an arbitrary complex inner product space `V`. The real inner product
`⟨a,b⟩ = Re Σ_j a_j \bar b_j` is `rip a b := re ⟪a,b⟫_ℂ` (Mathlib's complex inner
product is conjugate-linear in the first slot; its real part is symmetric, so the two agree).
The complex structure `J` on the horizontal bundle is multiplication by `I` (the conventions for ℍⁿ).
`eJ θ = cos θ + i sin θ` is `e^{θJ}` (the inverse Gauss map of the Pansu sphere).
-/
module

public import Mathlib

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The real inner product `⟨a,b⟩ = Re Σ a_j \bar b_j` on the horizontal space. -/
def rip (a b : V) : ℝ := (inner ℂ a b).re

/-- `e^{θJ} = cos θ + sin θ J`, as a unit complex number. -/
def eJ (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

@[simp] lemma eJ_re (θ : ℝ) : (eJ θ).re = Real.cos θ := rfl
@[simp] lemma eJ_im (θ : ℝ) : (eJ θ).im = Real.sin θ := rfl

lemma eJ_eq_exp (θ : ℝ) : eJ θ = Complex.exp (θ * I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma eJ_add (a b : ℝ) : eJ (a + b) = eJ a * eJ b := by
  apply Complex.ext <;> simp [Real.cos_add, Real.sin_add] <;> ring

lemma eJ_zero : eJ 0 = 1 := by apply Complex.ext <;> simp

lemma eJ_neg (a : ℝ) : eJ (-a) = (starRingEnd ℂ) (eJ a) := by
  apply Complex.ext <;> simp

lemma eJ_mul_conj (a : ℝ) : eJ a * (starRingEnd ℂ) (eJ a) = 1 := by
  apply Complex.ext <;> simp [Real.cos_sq_add_sin_sq] <;> nlinarith [Real.cos_sq_add_sin_sq a]

lemma conj_eJ_mul (a : ℝ) : (starRingEnd ℂ) (eJ a) * eJ a = 1 := by
  rw [mul_comm]; exact eJ_mul_conj a

lemma norm_eJ (a : ℝ) : ‖eJ a‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [← sq, Real.cos_sq_add_sin_sq]

/-- closes a real polynomial identity in `cos u, sin u` modulo `sin² u = 1 − cos² u`. -/
macro "trig_close" : tactic => `(tactic| first
  | ring1
  | (simp only [Real.sin_sq]; ring1)
  | (ring_nf; simp only [Real.sin_sq]; ring1))

/-! ### The real inner product -/

lemma re_inner_comm (a b : V) : (inner ℂ a b).re = (inner ℂ b a).re := by
  rw [← inner_conj_symm a b, Complex.conj_re]

lemma im_inner_comm (a b : V) : (inner ℂ a b).im = -(inner ℂ b a).im := by
  rw [← inner_conj_symm a b, Complex.conj_im]

lemma rip_comm (a b : V) : rip a b = rip b a := re_inner_comm a b

lemma rip_self (a : V) : rip a a = ‖a‖ ^ 2 := by
  unfold rip
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

lemma rip_smul_left (c : ℂ) (a b : V) : rip (c • a) b = ((starRingEnd ℂ) c * inner ℂ a b).re := by
  simp only [rip, inner_smul_left]

lemma rip_smul_right (c : ℂ) (a b : V) : rip a (c • b) = (c * inner ℂ a b).re := by
  simp only [rip, inner_smul_right]

lemma rip_add_left (a b c : V) : rip (a + b) c = rip a c + rip b c := by
  simp [rip, inner_add_left]

lemma rip_add_right (a b c : V) : rip a (b + c) = rip a b + rip a c := by
  simp [rip, inner_add_right]

lemma rip_sub_left (a b c : V) : rip (a - b) c = rip a c - rip b c := by
  simp [rip, inner_sub_left]

lemma rip_sub_right (a b c : V) : rip a (b - c) = rip a b - rip a c := by
  simp [rip, inner_sub_right]

lemma rip_neg_left (a b : V) : rip (-a) b = - rip a b := by
  simp [rip, inner_neg_left]

lemma rip_neg_right (a b : V) : rip a (-b) = - rip a b := by
  simp [rip, inner_neg_right]

@[simp] lemma rip_zero_left (b : V) : rip (0 : V) b = 0 := by simp [rip]
@[simp] lemma rip_zero_right (a : V) : rip a (0 : V) = 0 := by simp [rip]

lemma rip_real_smul_left (r : ℝ) (a b : V) : rip ((r : ℂ) • a) b = r * rip a b := by
  simp [rip_smul_left, rip]

lemma rip_real_smul_right (r : ℝ) (a b : V) : rip a ((r : ℂ) • b) = r * rip a b := by
  simp [rip_smul_right, rip]

lemma rip_rsmul_left (r : ℝ) (a b : V) : rip (r • a) b = r * rip a b := by
  rw [← rip_real_smul_left]; congr 1

lemma rip_rsmul_right (r : ℝ) (a b : V) : rip a (r • b) = r * rip a b := by
  rw [← rip_real_smul_right]; congr 1

/-- `J` is antisymmetric: `⟨Ja,b⟩ = -⟨a,Jb⟩`. -/
lemma rip_I_left (a b : V) : rip (I • a) b = - rip a (I • b) := by
  simp [rip_smul_left, rip_smul_right]

/-- `⟨Ja,a⟩ = 0`. -/
lemma rip_I_self (a : V) : rip (I • a) a = 0 := by
  have h := rip_I_left a a
  rw [rip_comm a] at h
  linarith

/-- `J` is an isometry for `⟨·,·⟩`. -/
lemma rip_I_I (a b : V) : rip (I • a) (I • b) = rip a b := by
  simp only [rip, inner_smul_left, inner_smul_right, ← mul_assoc]
  simp

/-- multiplication by a unit complex number `e^{θJ}` is orthogonal. -/
lemma rip_eJ_eJ (θ : ℝ) (a b : V) : rip (eJ θ • a) (eJ θ • b) = rip a b := by
  simp only [rip, inner_smul_left, inner_smul_right, ← mul_assoc, eJ_mul_conj, one_mul]

lemma norm_eJ_smul (θ : ℝ) (a : V) : ‖eJ θ • a‖ = ‖a‖ := by
  rw [norm_smul, norm_eJ, one_mul]

lemma norm_sq_add (a b : V) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * rip a b + ‖b‖ ^ 2 := by
  rw [← rip_self, ← rip_self, ← rip_self, rip_add_left, rip_add_right, rip_add_right,
    rip_comm b a]; ring

lemma abs_rip_le (a b : V) : |rip a b| ≤ ‖a‖ * ‖b‖ := by
  unfold rip
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm a b)

/-- the `ω`-term of the group law: `ω(z,w) = Im Σ_j z_j \bar w_j`. -/
def ω (z w : V) : ℝ := (inner ℂ w z).im

lemma ω_add_left (a b c : V) : ω (a + b) c = ω a c + ω b c := by simp [ω, inner_add_right]
lemma ω_add_right (a b c : V) : ω a (b + c) = ω a b + ω a c := by simp [ω, inner_add_left]
lemma ω_neg_left (a b : V) : ω (-a) b = - ω a b := by simp [ω, inner_neg_right]
lemma ω_neg_right (a b : V) : ω a (-b) = - ω a b := by simp [ω, inner_neg_left]
@[simp] lemma ω_zero_left (b : V) : ω (0 : V) b = 0 := by simp [ω]
@[simp] lemma ω_zero_right (a : V) : ω a (0 : V) = 0 := by simp [ω]
lemma ω_real_smul_left (r : ℝ) (a b : V) : ω ((r : ℂ) • a) b = r * ω a b := by
  simp [ω, inner_smul_right]
lemma ω_real_smul_right (r : ℝ) (a b : V) : ω a ((r : ℂ) • b) = r * ω a b := by
  simp [ω, inner_smul_left]
lemma ω_rsmul_left (r : ℝ) (a b : V) : ω (r • a) b = r * ω a b := by
  rw [← ω_real_smul_left]; congr 1
lemma ω_rsmul_right (r : ℝ) (a b : V) : ω a (r • b) = r * ω a b := by
  rw [← ω_real_smul_right]; congr 1
lemma ω_antisymm (a b : V) : ω a b = - ω b a := im_inner_comm b a
lemma ω_self (a : V) : ω a a = 0 := by
  have := ω_antisymm a a; linarith

/-- `ω(z,w) = -⟨Jz,w⟩` (used in the proof of the properties of the reconstructed centre). -/
lemma ω_eq_neg_rip_I (z w : V) : ω z w = - rip (I • z) w := by
  simp only [ω, rip, inner_smul_left]
  rw [im_inner_comm]
  simp

/-- For `V = ℂⁿ` (`EuclideanSpace ℂ (Fin n)`), `ω z w = Im Σ_j z_j \bar{w_j}`, the term of the
group law of `ℍⁿ`. -/
lemma ω_euclidean {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    ω z w = (∑ j, z j * (starRingEnd ℂ) (w j)).im := by
  simp [ω, PiLp.inner_apply, mul_comm]

lemma ω_euclidean_single {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) (c : ℂ) :
    ω z (EuclideanSpace.single j c) = (z j * (starRingEnd ℂ) c).im := by
  simp [ω, EuclideanSpace.inner_single_left, mul_comm]

lemma rip_euclidean_single {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) (c : ℂ) :
    rip z (EuclideanSpace.single j c) = (z j * (starRingEnd ℂ) c).re := by
  simp [rip, EuclideanSpace.inner_single_right, mul_comm]

lemma rip_euclidean {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    rip z w = (∑ j, z j * (starRingEnd ℂ) (w j)).re := by
  simp only [rip, PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

end PansuC2

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `J'` (the normal data (tilt, horizontal normal), before the horizontal shape operator of a level set): the compression of `J` to `𝒟 ∩ TΣ = ν_H^⊥`,
`J'X = JX − ⟨JX,ν_H⟩ ν_H`. It is `J` on `𝒟^ℂ_Σ` and `0` on `Z = Jν_H`. -/
def Jp (ν X : V) : V := I • X - ((rip (I • X) ν : ℝ) : ℂ) • ν

lemma Jp_Z {ν : V} (hν : ‖ν‖ = 1) : Jp ν (I • ν) = 0 := by
  have h1 : I • I • ν = -ν := by rw [smul_smul, I_mul_I, neg_one_smul]
  have h2 : rip (-ν) ν = -1 := by rw [rip_neg_left, rip_self, hν]; norm_num
  simp only [Jp, h1, h2]; simp

/-- `J'` is the compression of `J`: `⟨J'X,Y⟩ = ⟨JX,Y⟩` for `Y ⊥ ν_H`. -/
lemma rip_Jp {ν X Y : V} (hY : rip Y ν = 0) : rip (Jp ν X) Y = rip (I • X) Y := by
  rw [Jp, rip_sub_left, rip_real_smul_left, rip_comm ν, hY, mul_zero, sub_zero]

/-- `⟨JX, ν_H⟩ = −⟨X, Z⟩` (the normal data (tilt, horizontal normal), after Z = Jν_H, α = tan u). -/
lemma rip_I_nu (X ν : V) : rip (I • X) ν = - rip X (I • ν) := rip_I_left X ν

end PansuC2
