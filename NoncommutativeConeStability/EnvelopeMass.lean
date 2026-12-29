import NoncommutativeConeStability.Axis

noncomputable section
namespace ConeStability.Two.Envelope
private theorem mismatch (a b q : ℝ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ a*(a⁻¹*q-b⁻¹*q) ∧ a*(a⁻¹*q-b⁻¹*q) ≤ b-a := by
  have pa : 0 < a := by linarith
  have pb := pa.trans_le hab
  have eq : a*(a⁻¹*q-b⁻¹*q) = (b-a)*(b⁻¹*q) := by
    rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc b,mul_inv_cancel₀ pa.ne',
      mul_inv_cancel₀ pb.ne']
  rw [eq]
  exact ⟨mul_nonneg (sub_nonneg.mpr hab) (mul_nonneg (inv_pos.mpr pb).le hq),
    mul_le_of_le_one_right (sub_nonneg.mpr hab) (mul_le_one₀ (inv_le_one_of_one_le₀ (ha.trans hab)) hq hq')⟩

private theorem innerRate (a b q : ℝ) (ha : 1 ≤ a) (hab : a ≤ b)
    (small : a+b ≤ 2.0118) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    1.146 + (13+61/72)*((1-a⁻¹)+(1-b⁻¹)) + 0.022*(a⁻¹*q + b⁻¹*q - 2*(a⁻¹*q)*(b⁻¹*q)) ≤ 1.319441 := by
  obtain ⟨h,k⟩ := mismatch a b q ha hab hq hq'
  have hp : 0 < a := by linarith
  have hn := nonneg_of_mul_nonneg_right h hp
  have d : a⁻¹*q-b⁻¹*q ≤ 0.012 := by
    linarith only [k,ha,small,mul_le_mul_of_nonneg_right ha hn]
  -- Use a common supporting line for the two reciprocal masses.
  have inv (x : ℝ) (hx : 1 ≤ x) : 2*1.0059-x ≤ 1.0059^2*x⁻¹ := by
    have px : 0 < x := by linarith
    apply le_of_mul_le_mul_right _ px
    rw [mul_assoc, inv_mul_cancel₀ px.ne']
    linarith only [sq_nonneg (x-1.0059)]
  linarith only [inv a ha,inv b (ha.trans hab),small,mul_self_le_mul_self hn d,
    sq_nonneg (a⁻¹*q+b⁻¹*q-1)]

private theorem budget (a b y : ℝ) (ha : 1 ≤ a) (small : a+b ≤ 2.0118)
    (hy : y ≤ 1) (hab : a ≤ b) :
    a*(2*1.319441) + (b-a)*y*(4/3) + (b-a)*(4/3) ≤
      1.32736*(a+b) := by
  linarith only [ha,small,mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hab)]

/-- Pair mass a on both sides. The remaining mass b - a and the signed diagonal
correction each cost at most four thirds times the defect times b - a. -/
theorem restore (a b m n q r δ : ℝ) (hd : 0 ≤ δ)
    (ha : 1 ≤ a) (hab : a ≤ b) (small : a+b ≤ 2.0118)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : |r| ≤ 4/3*δ) (hn : |b⁻¹*n| ≤ 4/3*δ)
    (h : |a⁻¹*m-b⁻¹*n-(a⁻¹*q-b⁻¹*q)*r| ≤
      2*δ*(1.146 + (13+61/72)*((1-a⁻¹)+(1-b⁻¹)) + 0.022*(a⁻¹*q + b⁻¹*q - 2*(a⁻¹*q)*(b⁻¹*q)))) :
    |m-n| ≤ 1.32736*δ*(a+b) := by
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
    mul_le_mul_of_nonneg_right (budget a b _ ha small (mul_le_one₀ (inv_le_one_of_one_le₀ (ha.trans hab)) hq hq') hab) hd]

end ConeStability.Two.Envelope
