import NoncommutativeConeStability.SpinFrame

noncomputable section
namespace ConeStability.Spin
open scoped RealInnerProductSpace

private theorem mixed (i h : Bool) (j k : Fin 3) (a b u v : ℝ) :
    ⟪a • dir i j + b • axis, u • dir h k + v • axis⟫ =
      a*u*⟪dir i j, dir h k⟫ + b*v := by
  have orth : ⟪axis, dir h k⟫ = 0 := by rw [real_inner_comm, dir_axis]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    dir_axis, orth, real_inner_self_eq_norm_sq, axis_norm]
  ring

theorem p_same (i : Bool) (j k : Fin 3) :
    ⟪p i j, p i k⟫ = s^2*(if j = k then 1 else -1/2) + q^2 := by
  unfold p
  rw [mixed, dir_same, sq, sq]

theorem p_cross (i : Bool) (j k : Fin 3) :
    ⟪p i j, p (!i) k⟫ = q^2 := by
  unfold p
  rw [mixed, dir_cross, mul_zero, zero_add, sq]

theorem p_norm (i : Bool) (j : Fin 3) : ‖p i j‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, p_same, if_pos rfl, mul_one, s,
    Real.sq_sqrt (by norm_num [q])]
  ring

theorem coef_norm (i : Bool) (j : Fin 3) : ‖coef i j‖^2 = A^2+B^2 := by
  unfold coef
  rw [← real_inner_self_eq_norm_sq, mixed, dir_same, if_pos rfl, mul_one, sq, sq]

theorem cp_same (i : Bool) (j k : Fin 3) :
    ⟪coef i j, p i k⟫ = if j = k then A*s+B*q else M := by
  unfold coef p
  rw [mixed, dir_same]
  split
  · rw [mul_one]
  · unfold M
    ring

theorem cp_cross (i : Bool) (j k : Fin 3) :
    ⟪coef i j, p (!i) k⟫ = B*q := by
  unfold coef p
  rw [mixed, dir_cross, mul_zero, zero_add]

private theorem total (i : Bool) :
    ∑ j, ray i j = ((1+1+1 : ℝ), q • axis + q • axis + q • axis) := by
  have h := dir_sum i
  rw [Fin.sum_univ_three] at h ⊢
  apply Prod.ext
  · rfl
  · change p i 0 + p i 1 + p i 2 = q • axis + q • axis + q • axis
    unfold p
    rw [add_add_add_comm (s • dir i 0), add_add_add_comm, ← smul_add s, ← smul_add s,
      h, smul_zero, zero_add]

theorem ray_sum : ∑ j, ray true j = ∑ j, ray false j := by
  rw [total, total]

end ConeStability.Spin
