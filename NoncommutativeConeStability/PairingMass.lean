import NoncommutativeConeStability.Matched

noncomputable section
namespace ConeStability.Two.Pairing
private theorem invLoss (a : ℝ) (ha : 1 ≤ a) :
    0 ≤ a⁻¹ ∧ a⁻¹ ≤ 1 ∧ 1-a⁻¹ ≤ a-1 := by
  have hp : 0 < a := by linarith
  refine ⟨(inv_pos.mpr hp).le,inv_le_one_of_one_le₀ ha,?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub a 1, mul_inv_cancel₀ hp.ne']
  linarith [sq_nonneg (a-1)]

private theorem mismatch (a b q : ℝ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ a*(a⁻¹*q-b⁻¹*q) ∧ a*(a⁻¹*q-b⁻¹*q) ≤ b-a := by
  have pa : 0 < a := by linarith
  have pb := pa.trans_le hab
  have eq : a*(a⁻¹*q-b⁻¹*q) = (b-a)*(b⁻¹*q) := by
    rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc b,mul_inv_cancel₀ pa.ne',
      mul_inv_cancel₀ pb.ne']
  have hi := invLoss b (ha.trans hab)
  rw [eq]
  exact ⟨mul_nonneg (sub_nonneg.mpr hab) (mul_nonneg hi.1 hq),
    mul_le_of_le_one_right (sub_nonneg.mpr hab) (mul_le_one₀ hi.2.1 hq hq')⟩

private theorem innerRate (a b q : ℝ) (ha : 1 ≤ a) (hab : a ≤ b)
    (small : a+b ≤ 2.01083) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    1.1512 + 15.65*((1-a⁻¹)+(1-b⁻¹)) -
      0.033075*(a⁻¹*q + b⁻¹*q) + 0.053425*(a⁻¹*q + b⁻¹*q - 2*(a⁻¹*q)*(b⁻¹*q)) ≤ 1.327 - 0.008*(b⁻¹*q) := by
  obtain ⟨_,_,h₁⟩ := invLoss a ha
  obtain ⟨_,_,h₂⟩ := invLoss b (ha.trans hab)
  obtain ⟨h,k⟩ := mismatch a b q ha hab hq hq'
  have hp : 0 < a := by linarith
  have hn := nonneg_of_mul_nonneg_right h hp
  have d : a⁻¹*q-b⁻¹*q ≤ 0.011 := by
    linarith only [k,ha,small,mul_le_mul_of_nonneg_right ha hn]
  have hy := mul_nonneg (invLoss b (ha.trans hab)).1 hq
  linarith only [h₁,h₂,small,mul_self_le_mul_self hn d,hn,hy,
    sq_nonneg (a⁻¹*q+b⁻¹*q-0.46)]

/-- The reserve proportional to the smaller diagonal mean covers the
signed correction on the unmatched mass. -/
private theorem budget (a b y : ℝ) (ha : 1 ≤ a) (small : a+b ≤ 2.01083)
    (hy : 0 ≤ y) :
    a*(2*(1.327-0.008*y)) + (b-a)*y*(4/3) + (b-a)*(4/3) ≤
      801083/603249*(a+b) := by
  linarith only [ha,small,hy,mul_le_mul_of_nonneg_right ha hy,
    mul_le_mul_of_nonneg_right small hy]

/-- Pair mass a on both sides. The remaining mass b - a and the signed diagonal
correction each cost at most four thirds times the defect times b - a. -/
theorem restore (a b m n q r δ : ℝ) (hd : 0 ≤ δ)
    (ha : 1 ≤ a) (hab : a ≤ b) (small : a+b ≤ 2.01083)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : |r| ≤ 4/3*δ) (hn : |b⁻¹*n| ≤ 4/3*δ)
    (h : |a⁻¹*m-b⁻¹*n-(a⁻¹*q-b⁻¹*q)*r| ≤
      2*δ*(1.1512 + 15.65*((1-a⁻¹)+(1-b⁻¹)) -
        0.033075*(a⁻¹*q + b⁻¹*q) + 0.053425*(a⁻¹*q + b⁻¹*q - 2*(a⁻¹*q)*(b⁻¹*q)))) :
    |m-n| ≤ 801083/603249*δ*(a+b) := by
  have pa : 0 < a := by linarith
  have pb := pa.trans_le hab
  have d := h.trans (mul_le_mul_of_nonneg_left (innerRate a b q ha hab small hq hq')
    (show 0 ≤ 2*δ by positivity))
  have hy := mul_nonneg (inv_pos.mpr pb).le hq
  have corr : a*(a⁻¹*q-b⁻¹*q) = (b-a)*(b⁻¹*q) := by
    rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc b,mul_inv_cancel₀ pa.ne',
      mul_inv_cancel₀ pb.ne']
  have h₀ : 0 ≤ a*(a⁻¹*q-b⁻¹*q) := (mul_nonneg (sub_nonneg.mpr hab) hy).trans corr.ge
  have e : m-n = a*(a⁻¹*m-b⁻¹*n-(a⁻¹*q-b⁻¹*q)*r) +
      a*(a⁻¹*q-b⁻¹*q)*r - (b-a)*(b⁻¹*n) := by
    rw [mul_sub, mul_sub, sub_mul b a, ← mul_assoc a a⁻¹, ← mul_assoc b b⁻¹,
      mul_inv_cancel₀ pa.ne', mul_inv_cancel₀ pb.ne']
    ring
  rw [e]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul a,abs_mul (a * _) r,abs_mul (b-a),abs_of_pos pa,abs_of_nonneg h₀,
    abs_of_nonneg (sub_nonneg.mpr hab)]
  have u := mul_le_mul_of_nonneg_left hr h₀
  rw [corr] at u ⊢
  linarith only [u, mul_le_mul_of_nonneg_left d pa.le,
    mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_right (budget a b _ ha small hy) hd]

end ConeStability.Two.Pairing
