import NoncommutativeConeStability.SimplexClifford

noncomputable section
namespace ConeStability.SimplexFamily
open SimplexClifford
open scoped RealInnerProductSpace

structure Parameters where
  h : ℕ
  t : ℝ
  q : ℝ
  B : ℝ
  ht : ((h+1 : ℕ) : ℝ)*t = 1
  tr : 0 < t ∧ t ≤ 1/2
  qr : 0 ≤ q ∧ q ≤ 0.49
  br : 0 ≤ B ∧ B ≤ 0.451

variable (D : Parameters)
abbrev V := Space (D.h+1)
abbrev Vertex := Option (Fin (D.h+1))

def axis : V D := EuclideanSpace.single none 1
def unit (i : Bool) (j : Fin (D.h+1)) : V D := EuclideanSpace.single (some (i,j)) 1
def row (i : Bool) : V D := ∑ j, unit D i j

theorem axis_norm : ‖axis D‖ = 1 := by simp [axis]

lemma prod_unit (i b : Bool) (j k : Fin (D.h+1)) :
    ⟪unit D i j,unit D b k⟫ = if i = b ∧ j = k then 1 else 0 := by
  simp [unit,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,eq_comm]

lemma prod_row (i b : Bool) (j : Fin (D.h+1)) :
    ⟪unit D i j,row D b⟫ = if i = b then 1 else 0 := by
  rw [row,inner_sum]
  by_cases e : i = b <;> simp only [prod_unit,e] <;> simp [e]

lemma row_prod (i b : Bool) (j : Fin (D.h+1)) :
    ⟪row D i,unit D b j⟫ = if i = b then 1 else 0 := by
  rw [real_inner_comm,prod_row]
  simp only [eq_comm]

lemma rows (i b : Bool) :
    ⟪row D i,row D b⟫ = if i = b then ((D.h+1 : ℕ) : ℝ) else 0 := by
  conv_lhs => lhs; rw [row]
  rw [sum_inner]
  by_cases e : i = b <;> simp only [prod_row] <;> simp [e]

def height := Real.sqrt D.t
def width := Real.sqrt (1+D.t)
def shift := (height D - width D)*D.t

/-- The extra vertex lies on the negative all-ones ray. The remaining
vertices are shifted coordinate vectors in the same transverse block. -/
def dir (i : Bool) : Vertex D → V D
  | none => (-height D) • row D i
  | some j => width D • unit D i j + shift D • row D i

theorem dir_axis (i : Bool) (j : Vertex D) : ⟪dir D i j,axis D⟫ = 0 := by
  cases j <;> simp only [dir,row,inner_add_left,real_inner_smul_left,sum_inner] <;> simp [unit,axis,
    EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

theorem dir_cross (i : Bool) (j k : Vertex D) : ⟪dir D i j,dir D (!i) k⟫ = 0 := by
  cases j <;> cases k <;> simp only [dir,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,prod_unit,prod_row,row_prod,rows] <;> simp

theorem dir_same (i : Bool) (j k : Vertex D) :
    ⟪dir D i j,dir D i k⟫ = if j = k then 1 else -D.t := by
  have a : height D ^ 2 = D.t := Real.sq_sqrt D.tr.1.le
  have b : width D ^ 2 = 1+D.t := Real.sq_sqrt (by linarith [D.tr])
  have e : shift D * ((D.h+1 : ℕ) : ℝ) = height D - width D := by
    rw [shift,mul_assoc,mul_comm D.t,D.ht,mul_one]
  cases j <;> cases k <;>
    simp only [dir,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,prod_unit,prod_row,row_prod,rows,if_true,true_and,
      Option.some.injEq,reduceCtorEq,if_false]
  · linarith only [congrArg (fun z : ℝ => z * ((D.h+1 : ℕ) : ℝ)) a,D.ht]
  · linarith only [a,congrArg (fun z => height D*z) e]
  · linarith only [a,congrArg (fun z => height D*z) e]
  · have u := congrArg (fun z => shift D*z) e
    have v := congrArg (fun z => z*D.t) (sub_eq_sub_iff_add_eq_add.mpr
      (show height D ^ 2 + (1+D.t) = D.t + width D ^ 2 by rw [a,b]))
    rw [e]
    unfold shift
    ring_nf at v
    split <;> linarith only [v,b]

theorem dir_sum (i : Bool) : ∑ j, dir D i j = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_eq_zero
  intro j _
  rw [inner_sum]
  have e (k : Vertex D) : ⟪dir D i j,dir D i k⟫ =
      (if j = k then 1+D.t else 0) - D.t := by
    rw [dir_same]
    split <;> ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Vertex,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul]
  rw [Nat.cast_add,Nat.cast_one,add_mul,D.ht]
  ring

end ConeStability.SimplexFamily
