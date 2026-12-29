import NoncommutativeConeStability.SpinBounds
import NoncommutativeConeStability.SpinGram

noncomputable section
namespace ConeStability.Spin
open scoped RealInnerProductSpace

variable {x : X}

theorem pos_time (h : pos x) : 0 ≤ x.1 := (norm_nonneg _).trans h

theorem size_le (h : pos x) : size x ≤ x.1 := by
  unfold size
  unfold pos at h
  linarith

theorem size_scale {a : ℝ} (ha : 0 ≤ a) (x : X) : size (a • x) = a * size x := by
  simp [size,norm_smul,Real.norm_of_nonneg ha]
  ring

theorem ray_pos (i : Bool) (j : Fin 3) : pos (ray i j) := (p_norm i j).le

theorem ray_size (i : Bool) (j : Fin 3) : size (ray i j) = 1 := by
  norm_num [size,ray,p_norm]

theorem T_add (i : Bool) (j : Fin 3) (x y : X) : T i j (x+y) = T i j x + T i j y := by
  simp [T,inner_add_right]
  ring

theorem T_scale (i : Bool) (j : Fin 3) (a : ℝ) (x : X) : T i j (a • x) = a*T i j x := by
  simp only [T,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_right]
  ring

theorem T_ray (i : Bool) (j : Fin 3) : T i j (ray i j) = c := by
  rw [T,ray,cp_same,if_pos rfl,c]
  ring

theorem norm_pair (i : Bool) (j k : Fin 3) : ‖coef i j + coef (!i) k‖ ≤ 2 := by
  have g : ⟪coef i j,coef (!i) k⟫ = B^2 := by
    have eq : ⟪axis,dir (!i) k⟫ = 0 := by rw [real_inner_comm,dir_axis]
    simp only [coef,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      dir_cross,dir_axis,eq,real_inner_self_eq_norm_sq,axis_norm,norm_smul,Real.norm_of_nonneg (by norm_num [B] : 0 ≤ B)]
    ring
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_add_sq_real,coef_norm,coef_norm,g,A_sq]
  norm_num [B]

theorem T_pair (h : pos x) (i : Bool) (j k : Fin 3) :
    0 ≤ T i j x + T (!i) k x ∧ T i j x + T (!i) k x ≤ 2*size x := by
  have v := abs_le.mp ((abs_real_inner_le_norm (coef i j + coef (!i) k) x.2).trans
    (mul_le_mul_of_nonneg_right (norm_pair i j k) (norm_nonneg _)))
  rw [inner_add_left] at v
  unfold T size
  unfold pos at h
  constructor <;> linarith only [h,v]

theorem T_range (h : pos x) (i : Bool) (j : Fin 3) :
    -(f*‖x.2‖) ≤ T i j x ∧ T i j x ≤ size x + f*‖x.2‖ := by
  have e : ‖coef i j‖ = 2*f+1 := by
    unfold f
    rw [← coef_norm i j,Real.sqrt_sq (norm_nonneg _)]
    ring
  have g := abs_le.mp (abs_real_inner_le_norm (coef i j) x.2)
  rw [e] at g
  unfold pos at h
  unfold T size
  constructor <;> linarith only [g,h]

def L (i : Bool) (j : Fin 3) (x : X) := (x.1+l*⟪p i j,x.2⟫)/2

theorem L_add (i : Bool) (j : Fin 3) (x y : X) : L i j (x+y) = L i j x + L i j y := by
  simp [L,inner_add_right]
  ring

theorem L_scale (i : Bool) (j : Fin 3) (a : ℝ) (x : X) : L i j (a • x) = a*L i j x := by
  simp only [L,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_right]
  ring

theorem L_bounds (h : pos x) (i : Bool) (j : Fin 3) :
    0 ≤ L i j x ∧ L i j x ≤ size x := by
  have g := abs_le.mp (abs_real_inner_le_norm (p i j) x.2)
  rw [p_norm] at g
  unfold pos at h
  unfold L size l
  constructor <;> linarith only [h,g,norm_nonneg x.2]

theorem LT_ray (i : Bool) {j k : Fin 3} (ne : j ≠ k) :
    c ≤ L i j (ray i j) + T i k (ray i j) := by
  simp only [L,T,ray,real_inner_self_eq_norm_sq,p_norm,cp_same,if_neg ne.symm]
  linarith only [conflict_margin]

theorem LT_bounds (h : pos x) (i : Bool) {j k : Fin 3} (ne : j ≠ k) :
    0.30*x.1 ≤ L i j x + T i k x := by
  have u : ‖coef i k + l • p i j‖ ≤ 1.4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [norm_add_sq_real,norm_smul,p_norm,real_inner_smul_right,cp_same,if_neg ne.symm,
      coef_norm,Real.norm_of_nonneg (by norm_num [l] : 0 ≤ l)]
    linarith only [conflict_sq]
  have g := (abs_le.mp ((abs_real_inner_le_norm (coef i k + l • p i j) x.2).trans
    (mul_le_mul_of_nonneg_right u (norm_nonneg _)))).1
  rw [inner_add_left,real_inner_smul_left] at g
  unfold L T
  unfold pos at h
  linarith only [h,g]

end ConeStability.Spin
