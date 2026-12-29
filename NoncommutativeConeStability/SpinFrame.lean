import NoncommutativeConeStability.SpinCore

noncomputable section
namespace ConeStability.Spin
open scoped RealInnerProductSpace

def axis : V := !₂[0, 0, 0, 0, 1]

private def horizontal (j : Fin 3) : ℝ := ![1, -1/2, -1/2] j
private def vertical (j : Fin 3) : ℝ := ![0, Real.sqrt 3/2, -Real.sqrt 3/2] j

def dir (i : Bool) (j : Fin 3) : V :=
  if i then !₂[horizontal j, vertical j, 0, 0, 0]
  else !₂[0, 0, horizontal j, vertical j, 0]

def p (i : Bool) (j : Fin 3) := s • dir i j + q • axis

def ray (i : Bool) (j : Fin 3) : X := (1, p i j)

def coef (i : Bool) (j : Fin 3) := A • dir i j + B • axis

def T (i : Bool) (j : Fin 3) (x : X) := (x.1 + ⟪coef i j, x.2⟫)/2

private theorem coordinates (x y : V) :
    ⟪x, y⟫ = y 0 * x 0 + (y 1 * x 1 + (y 2 * x 2 + (y 3 * x 3 + y 4 * x 4))) := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_succ]

private theorem vector_inner (a b d e g h u v w z : ℝ) :
    ⟪(!₂[a,b,d,e,g] : V), (!₂[h,u,v,w,z] : V)⟫ =
      h*a + (u*b + (v*d + (w*e + z*g))) := by
  rw [coordinates]
  rfl

theorem axis_norm : ‖axis‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, axis, vector_inner]
  norm_num

theorem dir_axis (i : Bool) (j : Fin 3) : ⟪dir i j, axis⟫ = 0 := by
  cases i <;> simp only [dir, axis, Bool.false_eq_true, ↓reduceIte, vector_inner] <;> simp

private theorem triangle (j k : Fin 3) :
    horizontal k * horizontal j + vertical k * vertical j =
      if j = k then 1 else -1/2 := by
  fin_cases j <;> fin_cases k <;> norm_num [horizontal, vertical] <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem dir_same (i : Bool) (j k : Fin 3) :
    ⟪dir i j, dir i k⟫ = if j = k then 1 else -1/2 := by
  cases i <;> simp only [dir, Bool.false_eq_true, ↓reduceIte, vector_inner] <;> simp [triangle]

theorem dir_cross (i : Bool) (j k : Fin 3) : ⟪dir i j, dir (!i) k⟫ = 0 := by
  cases i <;> simp only [dir, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, vector_inner] <;> simp

theorem dir_sum (i : Bool) : ∑ j, dir i j = 0 := by
  rw [Fin.sum_univ_three]
  ext k
  have left : horizontal 0 = 1 := rfl
  have right : horizontal 1 = -1/2 := rfl
  have base : vertical 0 = 0 := rfl
  have top : vertical 1 = Real.sqrt 3/2 := rfl
  have hx : horizontal 2 = -1/2 := rfl
  have hy : vertical 2 = -Real.sqrt 3/2 := rfl
  cases i <;> fin_cases k <;> norm_num [dir, hx, hy, left, right, base, top] <;> ring

end ConeStability.Spin
