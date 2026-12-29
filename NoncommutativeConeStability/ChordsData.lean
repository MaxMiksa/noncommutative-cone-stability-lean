import NoncommutativeConeStability.Chart

noncomputable section
namespace ConeStability.FiveRays.Bloch.Chords
set_option maxHeartbeats 1200000

def q : ℝ := (Real.sqrt 15 - 1)/4
def s : ℝ := Real.sqrt (1-q^2)
def c : ℝ := (5+Real.sqrt 15)/8
def A : ℝ := 2*s/(q+1/2)
def b : ℝ := q/(q+1/2)

theorem qb : 0.7182 < q ∧ q < 0.7183 := by
  unfold q
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num), Real.sqrt_nonneg 15]

theorem circle : s^2 + q^2 = 1 := by
  unfold s
  rw [Real.sq_sqrt (by nlinarith [qb.1,qb.2])]
  ring

theorem sb : 0.6957 < s ∧ s < 0.6959 := by
  have hn : 0 ≤ s := Real.sqrt_nonneg _
  constructor <;> nlinarith [circle,qb.1,qb.2]

theorem ce : 2*c = 1.5 + q := by unfold c q; ring
theorem cb : 1 < c ∧ c < 1.11 := by constructor <;> linarith [ce,qb.1,qb.2]

theorem ae : A*(q+1/2) = 2*s :=
  div_mul_cancel₀ _ (by linarith [qb.1] : q+(1:ℝ)/2 ≠ 0)
theorem be : b*(q+1/2) = q :=
  div_mul_cancel₀ _ (by linarith [qb.1] : q+(1:ℝ)/2 ≠ 0)
theorem ab : 1.142 < A ∧ A < 1.143 := by
  unfold A
  have h : 0 < q+1/2 := by linarith [qb.1]
  exact ⟨(lt_div_iff₀ h).mpr (by linarith [sb.1,qb.2]),
    (div_lt_iff₀ h).mpr (by linarith [sb.2,qb.1])⟩
theorem bb : 0.589 < b ∧ b < 0.590 := by
  unfold b
  have h : 0 < q+1/2 := by linarith [qb.1]
  exact ⟨(lt_div_iff₀ h).mpr (by linarith [qb.1]),
    (div_lt_iff₀ h).mpr (by linarith [qb.2])⟩
theorem de : (q+1/2)^2 = 2-q^2 := by
  unfold q
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)]
theorem unit : A^2/2+b^2 = 1 := by
  apply mul_right_cancel₀ (show (q+1/2)^2 ≠ 0 by
    exact pow_ne_zero _ (by linarith [qb.1]))
  linarith only [congrArg (fun t : ℝ => t^2) ae,congrArg (fun t : ℝ => t^2) be,de,circle]
theorem contact : 1+A*s+b*q = 2*c := by
  rw [ce]
  apply mul_right_cancel₀ (show q+(1:ℝ)/2 ≠ 0 by linarith [qb.1])
  linarith only [congrArg (fun t => t*s) ae,congrArg (fun t => t*q) be,de,circle]

abbrev H := Hermitian
abbrev T := trace
def X (i : Bool) : H →ₗ[ℝ] ℝ := (2:ℝ) • (if i then u else v)
def Z : H →ₗ[ℝ] ℝ := (2:ℝ) • z
def R (x : H) := 2*‖x‖-T x
theorem tn {x} (hx : cone x) : 0 ≤ T x := (norm_nonneg _).trans (range hx).1
theorem tp {x} (hx : cone x) (h : x ≠ 0) : 0 < T x :=
  (norm_pos_iff.mpr h).trans_le (range hx).1
theorem rn {x} (hx : cone x) : 0 ≤ R x := sub_nonneg.mpr (range hx).2
theorem rt {x} (hx : cone x) : R x ≤ T x := by unfold R T; linarith [(range hx).1]
theorem rs {x} (hx : cone x) (i : Bool) :
    R x ^ 2 = |X i x|^2 + |X (!i) x|^2 + (Z x)^2 := by
  rw [sq_abs,sq_abs]
  unfold R T
  rw [← radius hx,diagonal,space_sq]
  cases i <;> simp [X,Z] <;> ring

theorem coord {x} (hx : cone x) (i : Bool) : |X i x| ≤ R x := by
  nlinarith [rs hx i,rn hx,sq_nonneg |X (!i) x|,sq_nonneg (Z x)]
theorem height {x} (hx : cone x) : |Z x| ≤ R x := by
  nlinarith [rs hx true,rn hx,sq_abs (Z x),sq_nonneg |X true x|,sq_nonneg |X false x|]

theorem support {x} (hx : cone x) (i : Bool) (a d e : ℝ)
    (h : a^2+d^2+e^2 ≤ 1) : a*|X i x|+d*|X (!i) x|+e*Z x ≤ R x := by
  have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg (R x))
  rw [rs hx i] at h1
  nlinarith only [h1,rs hx i,rn hx,sq_nonneg (a*|X (!i) x|-d*|X i x|),
    sq_nonneg (a*Z x-e*|X i x|),sq_nonneg (d*Z x-e*|X (!i) x|),
    sq_nonneg (a*|X i x|+d*|X (!i) x|+e*Z x-R x),
    mul_nonneg (rn hx) (show 0 ≤ R x by exact rn hx)]
