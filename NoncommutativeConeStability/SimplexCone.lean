import NoncommutativeConeStability.SimplexFrame
import NoncommutativeConeStability.SimplexMaps

noncomputable section
namespace ConeStability.SimplexFamily
open SimplexClifford
open scoped RealInnerProductSpace

/-- Scalar hypotheses used by the cone argument. Here the two transverse blocks
have dimension h + 1, and t is the reciprocal of this dimension. -/
structure Scheme extends Parameters where
  s : ℝ
  A : ℝ
  n : ℝ
  s_sq : s^2 = 1-q^2
  A_sq : A^2 = 2*(1-B^2)
  s_pos : 0 < s
  n_sq : (2*n-1)^2 = q^2+s^2*((1-t)/2)
  n_range : 0.82 < n
  c_range : 1 < (1+A*s+B*q)/2
  M_range : -0.332 ≤ B*q-A*s*t ∧ B*q-A*s*t ≤ -0.2
  conflict_margin : (1+A*s+B*q)/2 < (2+0.66+(B*q-A*s*t))/2
  edge_margin : (1+(1+t)/4)*((1+A*s+B*q)/2) < 2*n
  edge_cost : (1+A*s+B*q)/2-n < (1+(B*q-A*s*t))/2

variable (D : Scheme)

abbrev X := Cone (D.h+1)
def c := (1+D.A*D.s+D.B*D.q)/2
def M := D.B*D.q-D.A*D.s*D.t
/-- The smallest same-side support value bounds every ordinary point.
This avoids a separate estimate on the norm of the combined supports. -/
def r := (1+M D)/2
def f := (Real.sqrt (D.A^2+D.B^2)-1)/2
def l : ℝ := 0.66

lemma c_range : 1 < c D := D.c_range
lemma M_range : -0.332 ≤ M D ∧ M D ≤ -0.2 := D.M_range
lemma r_range : 0.33 < r D ∧ r D ≤ 0.4 := by
  unfold r
  constructor <;> linarith only [M_range D]
lemma f_range : 0 ≤ f D ∧ f D < 0.208 := by
  unfold f
  have e := Real.sq_sqrt (show 0 ≤ D.A^2+D.B^2 by positivity)
  have a : D.B^2 ≤ 0.451^2 := pow_le_pow_left₀ D.br.1 D.br.2 2
  constructor <;> nlinarith only [e,a,D.A_sq,sq_nonneg D.B,Real.sqrt_nonneg (D.A^2+D.B^2)]
lemma Bq : 0 ≤ D.B*D.q ∧ D.B*D.q ≤ 0.221 :=
  ⟨mul_nonneg D.br.1 D.qr.1,(mul_le_mul D.br.2 D.qr.2 D.qr.1 (by norm_num)).trans (by norm_num)⟩

def p (i : Bool) (j : Vertex D.toParameters) := D.s • dir D.toParameters i j + D.q • (axis D.toParameters)

def ray (i : Bool) (j : Vertex D.toParameters) : X D := (1, p D i j)

def coef (i : Bool) (j : Vertex D.toParameters) := D.A • dir D.toParameters i j + D.B • (axis D.toParameters)

def T (i : Bool) (j : Vertex D.toParameters) (x : X D) := (x.1 + ⟪coef D i j, x.2⟫)/2

private theorem mixed (i h : Bool) (j k : Vertex D.toParameters) (a b u v : ℝ) :
    ⟪a • dir D.toParameters i j + b • (axis D.toParameters), u • dir D.toParameters h k + v • (axis D.toParameters)⟫ =
      a*u*⟪dir D.toParameters i j, dir D.toParameters h k⟫ + b*v := by
  have orth : ⟪(axis D.toParameters), dir D.toParameters h k⟫ = 0 := by rw [real_inner_comm, (dir_axis D.toParameters)]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    (dir_axis D.toParameters), orth, real_inner_self_eq_norm_sq, (axis_norm D.toParameters)]
  ring

theorem p_same (i : Bool) (j k : Vertex D.toParameters) :
    ⟪p D i j, p D i k⟫ = D.s^2*(if j = k then 1 else -D.t) + D.q^2 := by
  unfold p
  rw [(mixed D), (dir_same D.toParameters), sq, sq]

theorem p_cross (i : Bool) (j k : Vertex D.toParameters) :
    ⟪p D i j, p D (!i) k⟫ = D.q^2 := by
  unfold p
  rw [(mixed D), (dir_cross D.toParameters), mul_zero, zero_add, sq]

theorem p_norm (i : Bool) (j : Vertex D.toParameters) : ‖p D i j‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, (p_same D), if_pos rfl, mul_one,D.s_sq]
  ring

theorem coef_norm (i : Bool) (j : Vertex D.toParameters) : ‖coef D i j‖^2 = D.A^2+D.B^2 := by
  unfold coef
  rw [← real_inner_self_eq_norm_sq, (mixed D), (dir_same D.toParameters), if_pos rfl, mul_one, sq, sq]

theorem cp_same (i : Bool) (j k : Vertex D.toParameters) :
    ⟪coef D i j, p D i k⟫ = if j = k then D.A*D.s+D.B*D.q else (M D) := by
  unfold coef p
  rw [(mixed D), (dir_same D.toParameters)]
  split
  · rw [mul_one]
  · unfold M
    ring

theorem cp_cross (i : Bool) (j k : Vertex D.toParameters) :
    ⟪coef D i j, p D (!i) k⟫ = D.B*D.q := by
  unfold coef p
  rw [(mixed D), (dir_cross D.toParameters), mul_zero, zero_add]

theorem ray_sum : ∑ j, ray D true j = ∑ j, ray D false j := by
  apply Prod.ext
  · rw [Prod.fst_sum,Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum,Prod.snd_sum]
    simp only [ray,p,Finset.sum_add_distrib,← Finset.smul_sum,(dir_sum D.toParameters),smul_zero]

variable {x : X D}

theorem pos_time (h : pos x) : 0 ≤ x.1 := (norm_nonneg _).trans h

theorem size_le (h : pos x) : size x ≤ x.1 := by
  unfold size
  unfold pos at h
  linarith

theorem size_scale {a : ℝ} (ha : 0 ≤ a) (x : X D) : size (a • x) = a * size x := by
  simp [size,norm_smul,Real.norm_of_nonneg ha]
  ring

theorem ray_pos (i : Bool) (j : Vertex D.toParameters) : pos (ray D i j) := (p_norm D i j).le

theorem ray_size (i : Bool) (j : Vertex D.toParameters) : size (ray D i j) = 1 := by
  norm_num [size,ray,(p_norm D)]

theorem T_add (i : Bool) (j : Vertex D.toParameters) (x y : X D) : T D i j (x+y) = T D i j x + T D i j y := by
  simp [T,inner_add_right]
  ring

theorem T_scale (i : Bool) (j : Vertex D.toParameters) (a : ℝ) (x : X D) : T D i j (a • x) = a*T D i j x := by
  simp only [T,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_right]
  ring

theorem T_ray (i : Bool) (j : Vertex D.toParameters) : T D i j (ray D i j) = (c D) := by
  rw [T,ray,(cp_same D),if_pos rfl,c]
  ring

theorem norm_pair (i : Bool) (j k : Vertex D.toParameters) : ‖coef D i j + coef D (!i) k‖ ≤ 2 := by
  have g : ⟪coef D i j,coef D (!i) k⟫ = D.B^2 := by
    have eq : ⟪(axis D.toParameters),dir D.toParameters (!i) k⟫ = 0 := by rw [real_inner_comm,(dir_axis D.toParameters)]
    simp only [coef,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      (dir_cross D.toParameters),(dir_axis D.toParameters),eq,real_inner_self_eq_norm_sq,(axis_norm D.toParameters),
      norm_smul,Real.norm_of_nonneg D.br.1]
    ring
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_add_sq_real,(coef_norm D),(coef_norm D),g,D.A_sq]
  linarith

theorem T_pair (h : pos x) (i : Bool) (j k : Vertex D.toParameters) :
    0 ≤ T D i j x + T D (!i) k x ∧ T D i j x + T D (!i) k x ≤ 2*size x := by
  have v := abs_le.mp ((abs_real_inner_le_norm (coef D i j + coef D (!i) k) x.2).trans
    (mul_le_mul_of_nonneg_right (norm_pair D i j k) (norm_nonneg _)))
  rw [inner_add_left] at v
  unfold T size
  unfold pos at h
  constructor <;> linarith only [h,v]

theorem T_range (h : pos x) (i : Bool) (j : Vertex D.toParameters) :
    -((f D)*‖x.2‖) ≤ T D i j x ∧ T D i j x ≤ size x + (f D)*‖x.2‖ := by
  have e : ‖coef D i j‖ = 2*(f D)+1 := by
    unfold f
    rw [← coef_norm D i j,Real.sqrt_sq (norm_nonneg _)]
    ring
  have g := abs_le.mp (abs_real_inner_le_norm (coef D i j) x.2)
  rw [e] at g
  unfold pos at h
  unfold T size
  constructor <;> linarith only [g,h]

def L (i : Bool) (j : Vertex D.toParameters) (x : X D) := (x.1+l*⟪p D i j,x.2⟫)/2

theorem L_add (i : Bool) (j : Vertex D.toParameters) (x y : X D) : L D i j (x+y) = L D i j x + L D i j y := by
  simp [L,inner_add_right]
  ring

theorem L_scale (i : Bool) (j : Vertex D.toParameters) (a : ℝ) (x : X D) : L D i j (a • x) = a*L D i j x := by
  simp only [L,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_right]
  ring

theorem L_bounds (h : pos x) (i : Bool) (j : Vertex D.toParameters) :
    0 ≤ L D i j x ∧ L D i j x ≤ size x := by
  have g := abs_le.mp (abs_real_inner_le_norm (p D i j) x.2)
  rw [(p_norm D)] at g
  unfold pos at h
  unfold L size l
  constructor <;> linarith only [h,g,norm_nonneg x.2]

theorem LT_ray (i : Bool) {j k : Vertex D.toParameters} (ne : j ≠ k) :
    (c D) ≤ L D i j (ray D i j) + T D i k (ray D i j) := by
  simp only [L,T,ray,real_inner_self_eq_norm_sq,(p_norm D),(cp_same D),if_neg ne.symm]
  linarith only [show c D ≤ (2+l+(M D))/2 from D.conflict_margin.le]

def Tip (i : Bool) (x : X D) := ∃ j, 0 < x.1 ∧ x = x.1 • ray D i j

def Face (i : Bool) (x : X D) :=
  ∃ k m : Vertex D.toParameters, k ≠ m ∧ ∃ b d : ℝ, 0 ≤ b ∧ 0 ≤ d ∧ 0 < b+d ∧
    x = b • ray D i k + d • ray D i m
end ConeStability.SimplexFamily
