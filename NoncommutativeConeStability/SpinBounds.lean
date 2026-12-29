import NoncommutativeConeStability.SpinCore

noncomputable section
namespace ConeStability.Spin

theorem s_sq : s^2 = 1-q^2 := Real.sq_sqrt (by norm_num [q])
theorem A_sq : A^2 = 2*(1-B^2) := Real.sq_sqrt (by norm_num [B])
theorem s_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num [q])
theorem A_pos : 0 < A := Real.sqrt_pos.mpr (by norm_num [B])

theorem As_range : 1.100927 < A*s ∧ A*s < 1.100928 := by
  have e : (A*s)^2 = 2*(1-B^2)*(1-q^2) := by rw [mul_pow,A_sq,s_sq]
  norm_num [q,B] at e
  have h := mul_pos A_pos s_pos
  constructor <;> nlinarith only [e,h]

theorem c_range : 1.16071 < c ∧ c < 1.16072 := by
  unfold c B q
  constructor <;> linarith only [As_range]

theorem n_range : 0.82790 < n ∧ n < 0.82791 := by
  unfold n
  have t := Real.sq_sqrt (show 0 ≤ q^2+s^2/4 by positivity)
  have k := Real.sqrt_nonneg (q^2+s^2/4)
  have e := s_sq
  unfold q at *
  constructor <;> nlinarith only [t,k,e]

theorem f_range : 0 ≤ f ∧ f < 0.184 := by
  unfold f
  have t := Real.sq_sqrt (show 0 ≤ A^2+B^2 by positivity)
  have k := Real.sqrt_nonneg (A^2+B^2)
  have e := A_sq
  unfold B at *
  constructor <;> nlinarith only [t,k,e]

theorem M_range : -0.329965 < M ∧ M < -0.32996 := by
  unfold M B q
  constructor <;> linarith only [As_range]

theorem conflict_sq : l^2+A^2+B^2+2*l*M < 1.4^2 := by
  have h := A_sq
  unfold l B at *
  linarith only [M_range,h]

theorem barrier_margin : 0.335 < (1+M)/2 := by linarith only [M_range]
theorem conflict_margin : c < (2+l+M)/2 := by unfold l; linarith only [M_range,c_range]
theorem edge_margin : 11*c/8 < 2*n := by linarith only [n_range,c_range]
theorem edge_cost : c-n < 0.333 := by linarith only [n_range,c_range]
theorem plane_margin : A*s < 1+B*q := by unfold B q; linarith only [As_range]
theorem span_margin : A^2/4+B^2 ≤ 1 := by rw [A_sq]; norm_num [B]

end ConeStability.Spin
