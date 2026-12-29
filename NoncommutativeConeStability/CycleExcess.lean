import NoncommutativeConeStability.Diagonal

noncomputable section
namespace ConeStability.Diagonal.Cycle
open Finset

def excess (s M x y : ℝ) := max (s-x-y-M) 0

private theorem omitOne (x : Fin 3 → ℝ) (s M : ℝ)
    (he : ∑ i, x i = s) (h : ∀ i, x i ≤ M) (i : Fin 3) :
    s - x i ≤ 2*M := by
  rw [Fin.sum_univ_three] at he
  fin_cases i <;> simp <;> linarith only [he,h 0,h 1,h 2]

private theorem omitTwo (x : Fin 3 → ℝ) (s M : ℝ)
    (he : ∑ i, x i = s) (h : ∀ i, x i ≤ M) (i j : Fin 3) (ne : i ≠ j) :
    s - x i - x j ≤ M := by
  rw [Fin.sum_univ_three] at he
  fin_cases i <;> fin_cases j <;> simp at ne ⊢ <;> linarith only [he,h 0,h 1,h 2]

private theorem row (y : Fin 3 → ℝ) (s M a : ℝ)
    (he : ∑ i, y i = s) (h : ∀ i, y i ≤ M) (hy : ∀ i, 0 ≤ y i)
    (ha : 0 ≤ a) (hs : s-a ≤ 2*M) :
    ∑ j, excess s M a (y j) ≤ min M (3*M-s) := by
  apply le_min
  · rw [Fin.sum_univ_three] at he ⊢
    unfold excess
    simp only [max_def]
    split_ifs <;> linarith only [he,h 0,h 1,h 2,hy 0,hy 1,hy 2,ha,hs]
  · calc
      _ ≤ ∑ j, (M - y j) := by
        apply sum_le_sum
        intro j _
        exact max_le (by linarith only [hs]) (sub_nonneg.mpr (h j))
      _ = _ := by rw [sum_sub_distrib,he]; simp

theorem excessTotal (x y : Fin 3 → ℝ) (s M : ℝ)
    (ex : ∑ i, x i = s) (ey : ∑ j, y j = s)
    (ux : ∀ i, x i ≤ M) (uy : ∀ j, y j ≤ M)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    ∑ i, ∑ j, excess s M (x i) (y j) ≤ min M (3*M-s) := by
  have sep (i j k l : Fin 3) (hi : i ≠ k) (hj : j ≠ l)
      (a : excess s M (x i) (y j) ≠ 0) : excess s M (x k) (y l) = 0 := by
    have p : 0 < s-x i-y j-M := lt_of_not_ge fun e => a (max_eq_right e)
    exact max_eq_right (by linarith only [p,omitTwo x s M ex ux i k hi,omitTwo y s M ey uy j l hj])
  by_cases two : ∃ i j k : Fin 3, j ≠ k ∧ excess s M (x i) (y j) ≠ 0 ∧
      excess s M (x i) (y k) ≠ 0
  · obtain ⟨i,j,k,ne,a,b⟩ := two
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · exact row y s M _ ey uy hy (hx i) (omitOne x s M ex ux i)
    intro u _ hu
    apply sum_eq_zero
    intro v _
    by_cases e : j = v
    · exact sep i k u v hu.symm (e ▸ ne.symm) b
    exact sep i j u v hu.symm e a
  by_cases someCell : ∃ i j, excess s M (x i) (y j) ≠ 0
  · obtain ⟨i,j,a⟩ := someCell
    rw [sum_comm,sum_eq_single_of_mem j (mem_univ j)]
    · have r := row x s M _ ex ux hx (hy j) (omitOne y s M ey uy j)
      simpa only [excess,sub_right_comm s (y j)] using r
    intro v _ hv
    apply sum_eq_zero
    intro u _
    by_cases e : i = u
    · subst u
      exact by_contra fun b => two ⟨i,j,v,hv.symm,a,b⟩
    exact sep i j u v e hv.symm a
  push_neg at someCell
  simp only [someCell,sum_const_zero]
  rw [Fin.sum_univ_three] at ex
  exact le_min ((hx 0).trans (ux 0)) (by linarith only [ex,ux 0,ux 1,ux 2])

end ConeStability.Diagonal.Cycle
