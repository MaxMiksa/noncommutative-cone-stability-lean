import NoncommutativeConeStability.CliffordGeometry
import NoncommutativeConeStability.SpinGram

noncomputable section

namespace ConeStability.Spin
open scoped Matrix

private lemma last_coordinate (i : Bool) (j : Fin 3) : p i j 4 = q := by
  have hz : dir i j 4 = 0 := by cases i <;> rfl
  have ho : axis 4 = 1 := rfl
  simp [p,hz,ho]

theorem J_ray_diag (i h : Bool) (j k : Fin 3) (a : Fin 4) :
    J (ray i j) a a = J (ray h k) a a :=
  J_diag _ _ ((last_coordinate i j).trans (last_coordinate h k).symm) a

theorem J_ray_not_commute (i h : Bool) (j k : Fin 3) (hne : (i,j) ≠ (h,k)) :
    J (ray i j) * J (ray h k) ≠ J (ray h k) * J (ray i j) := by
  apply J_not_commute _ _ (p_norm i j) (p_norm h k)
  by_cases e : i = h
  · subst h
    have d : j ≠ k := by rintro rfl; exact hne rfl
    rw [p_same,if_neg d,s,Real.sq_sqrt (by norm_num [q]),abs_lt]
    norm_num [q]
  · have d : h = !i := by cases i <;> cases h <;> simp_all
    rw [d,p_cross,abs_of_nonneg (sq_nonneg _)]
    norm_num [q]

theorem J_ray_rank (i : Bool) (j : Fin 3) : (J (ray i j)).rank = 2 :=
  J_rank _ (p_norm i j)

theorem J_ray_projection (i : Bool) (j : Fin 3) :
    (J (ray i j))ᴴ = J (ray i j) ∧ J (ray i j) * J (ray i j) = J (ray i j) :=
  J_projection _ (p_norm i j)

end ConeStability.Spin
