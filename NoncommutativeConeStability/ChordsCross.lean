import NoncommutativeConeStability.ChordsData

noncomputable section
namespace ConeStability.FiveRays.Bloch.Chords
set_option maxHeartbeats 1000000

theorem extraction {a d e r x z : ℝ} (_ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (xl : s*a-e ≤ x) (xu : x ≤ s*a+e) (zl : q*d-2*e ≤ z)
    (supporting : s*x+q*z ≤ r) (cap : r ≤ d) :
    a-d ≤ 7*e ∧ a-10*e ≤ r ∧ A*x+b*z-r ≤ 2*(c-1)*a+2*e ∧
    A*d-d-b*z ≤ 2*e := by
  have k : s^2*a+q^2*d-3*e ≤ r := by
    linarith only [supporting,
      mul_le_mul_of_nonneg_left xl (show 0 ≤ s by linarith [sb.1]),
      mul_le_mul_of_nonneg_left zl (show 0 ≤ q by linarith [qb.1]),
      mul_le_mul_of_nonneg_right (show s+2*q ≤ 3 by linarith [sb.2,qb.2]) he]
  have k1 : s^2*(a-d) ≤ 3*e := by
    linarith only [k,cap,congrArg (fun t => t*d) circle]
  have k2 : a-d ≤ 7*e := by
    by_contra! h
    linarith only [k1,mul_lt_mul_of_pos_left h (show 0 < s^2 by nlinarith [sb.1]),
      mul_le_mul_of_nonneg_right (show 3 ≤ 7*s^2 by nlinarith [sb.1]) he]
  refine ⟨k2,?_,?_,?_⟩
  · linarith only [k,congrArg (fun t => t*a) circle,mul_le_mul_of_nonneg_left k2 (sq_nonneg q),
      mul_le_mul_of_nonneg_right (show q^2 ≤ 1 by nlinarith [qb.1,qb.2]) he]
  · have zh : q*a-8*e ≤ z := by
      linarith only [zl,mul_le_mul_of_nonneg_left k2 (show 0 ≤ q by linarith [qb.1]),
        mul_le_mul_of_nonneg_right (show 7*q ≤ 6 by linarith [qb.2]) he]
    linarith only [supporting,
      mul_le_mul_of_nonneg_left xu (show 0 ≤ A-s by linarith [ab.1,sb.2]),
      mul_le_mul_of_nonneg_left zh (show 0 ≤ q-b by linarith [qb.1,bb.2]),
      mul_le_mul_of_nonneg_right
        (show A-s+8*(q-b) ≤ 2 by linarith [ab.2,sb.1,qb.2,bb.1]) he,
      congrArg (fun t => t*a) circle,congrArg (fun t => t*a) contact]
  · have m : A-1 ≤ b*q := by
      nlinarith only [ab.2,mul_le_mul bb.1.le qb.1.le (by norm_num) (by linarith [bb.1])]
    linarith only [mul_le_mul_of_nonneg_right m hd,
      mul_le_mul_of_nonneg_left zl (show 0 ≤ b by linarith [bb.1]),
      mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith [bb.2]) he]

theorem conflict {a d r x z h : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h0 : h ≤ 0.001) (xl : x ≤ r) (cap : r ≤ a+d) (zl : (q-h)*a-d ≤ z) :
    2*c*a+0.502*d ≤ 2*(a+d)+r-A*x+b*z := by
  have k : 2*c ≤ 3-A+b*(q-h) := by
    linarith only [contact,ab.2,
      mul_le_mul ab.2.le sb.2.le (by linarith [sb.1]) (by norm_num),
      mul_le_mul_of_nonneg_left h0 (show 0 ≤ b by linarith [bb.1]),bb.2]
  linarith only [mul_le_mul_of_nonneg_right k ha,
    mul_le_mul_of_nonneg_right (show 0.502 ≤ 3-A-b by linarith [ab.2,bb.2]) hd,
    mul_le_mul_of_nonneg_left zl (show 0 ≤ b by linarith [bb.1]),
    mul_le_mul_of_nonneg_left xl (show 0 ≤ A by linarith [ab.1]),
    mul_le_mul_of_nonneg_left cap (show 0 ≤ A-1 by linarith [ab.1])]

end ConeStability.FiveRays.Bloch.Chords
