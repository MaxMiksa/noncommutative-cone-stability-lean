import NoncommutativeConeStability.ChordsValues

noncomputable section
namespace ConeStability.FiveRays.Bloch.Chords
set_option maxHeartbeats 1000000

def point (a d w : ℝ) : H :=
  (WithLp.equiv 1 (ℝ × Space)).symm (1/2,
    (WithLp.equiv 2 (ℝ × Plane)).symm (w/2,
      (WithLp.equiv 2 (ℝ × ℝ)).symm (a/2,d/2)))

theorem point_time (a d w) : time (point a d w) = 1/2 := rfl
theorem point_z (a d w) : z (point a d w) = w/2 := rfl
theorem point_u (a d w) : u (point a d w) = a/2 := rfl
theorem point_v (a d w) : v (point a d w) = d/2 := rfl
theorem point_T (a d w) : T (point a d w) = 1 := by
  rw [T,tr_eq,point_time]; norm_num
theorem point_Z (a d w) : Z (point a d w) = w := by
  change 2*z _ = _
  rw [point_z]; ring
theorem point_X (a d w) : X true (point a d w) = a := by
  change 2*u _ = _
  rw [point_u]; ring
theorem point_Y (a d w) : X false (point a d w) = d := by
  change 2*v _ = _
  rw [point_v]; ring

theorem sphere {a d w : ℝ} (k : a^2+d^2+w^2 = 1) :
    cone (point a d w) ∧ ‖point a d w‖ = 1 ∧ R (point a d w) = T (point a d w) := by
  have e := space_sq (point a d w)
  rw [point_z,point_u,point_v] at e
  have r : ‖(point a d w).snd‖ = 1/2 := by
    nlinarith [norm_nonneg (point a d w).snd]
  have p : cone (point a d w) := by
    change ‖(point a d w).snd‖ ≤ time (point a d w)
    rw [r,point_time]
  have n : ‖point a d w‖ = 1 := by
    rw [positive_norm p,r,point_time]; norm_num
  exact ⟨p,n,by rw [R,point_T,n]; norm_num⟩

def width (w : ℝ) := Real.sqrt (1-w^2)
def U (a : ℝ) := point a 0 q
def V (e : ℝ) := point 0 (width (q+e)) (q+e)
def W := point 0 (-s) q
def mass (h : ℝ) := width (q+h/2)+width (q+ - (h/2))
def half (h : ℝ) := s + mass h/2

structure Mark (h : ℝ) (i : Bool) (x : H) : Prop where
  mem : cone x
  size : ‖x‖ = 1
  tr : T x = 1
  tip : Tip h i x

variable {h e : ℝ}

theorem north (d : Small h) {a : ℝ} (k : |a| = s) : Mark h true (U a) := by
  have r : a^2+0^2+q^2 = 1 := by linarith [sq_abs a,congrArg (· ^ 2) k,circle]
  obtain ⟨p,n,t⟩ := sphere r
  refine ⟨p,n,point_T _ _ _,⟨?_,t,?_,?_⟩⟩
  · constructor <;> simp only [U,point_T,point_X,point_Y,point_Z,Bool.not_true,k,mul_one] <;>
      first | contradiction | linarith [d.pos] | simp
  · rw [U,point_T,point_X,k,mul_one]; linarith [d.pos]
  · intro j; contradiction

theorem south (d : Small h) : Mark h false W := by
  have r : (0:ℝ)^2+(-s)^2+q^2 = 1 := by linarith [circle]
  obtain ⟨p,n,t⟩ := sphere r
  have sp : 0 < s := by linarith [sb.1]
  refine ⟨p,n,point_T _ _ _,⟨?_,t,?_,?_⟩⟩
  · constructor <;> simp [W,point_T,point_X,point_Y,point_Z,abs_of_pos sp,sp.ne'] <;>
      linarith [d.pos]
  · rw [W,point_T,point_Y,abs_neg,abs_of_pos sp,mul_one]; linarith [d.pos]
  · simp [W,point_T,point_Y,point_Z,sp]

theorem width_band (d : Small h) (lo : -h/2 ≤ e) (hi : e ≤ h/2) :
    width (q+e)^2+(q+e)^2 = 1 ∧ 0 < width (q+e) ∧
    s-h ≤ width (q+e) ∧ width (q+e) ≤ s+h := by
  have l : 0.71 < q+e := by linarith [qb.1,d.top]
  have u : q+e < 0.72 := by linarith [qb.2,d.top]
  have sq : 0 < 1-(q+e)^2 := by nlinarith
  have eq : width (q+e)^2+(q+e)^2 = 1 := by
    rw [width,Real.sq_sqrt sq.le]; ring
  have pos : 0 < width (q+e) := Real.sqrt_pos.2 sq
  have a : 0 ≤ q+e+q := by linarith [qb.1]
  have k := mul_le_mul_of_nonneg_right lo a
  have j := mul_le_mul_of_nonneg_right hi a
  have m := mul_le_mul_of_nonneg_right (show q+e+q ≤ 1.5 by linarith [qb.2]) d.pos.le
  have w := mul_le_mul_of_nonneg_right sb.1.le d.pos.le
  have z := mul_le_mul_of_nonneg_right d.top d.pos.le
  refine ⟨eq,pos,?_,?_⟩
  · have m1 : (s-h)^2 ≤ width (q+e)^2 := by linarith only [eq,circle,j,m,w,z,d.pos]
    nlinarith only [m1,pos]
  · have m1 : width (q+e)^2 ≤ (s+h)^2 := by
      linarith only [eq,circle,k,m,w,sq_nonneg h,d.pos]
    nlinarith only [m1,show 0 ≤ s+h by linarith [sb.1,d.pos]]

theorem tilted (d : Small h) (lo : -h/2 ≤ e) (hi : e ≤ h/2) (ne : e ≠ 0) :
    Mark h false (V e) := by
  obtain ⟨eq,pos,l,u⟩ := width_band d lo hi
  have r : (0:ℝ)^2+width (q+e)^2+(q+e)^2 = 1 := by linarith
  obtain ⟨p,n,t⟩ := sphere r
  refine ⟨p,n,point_T _ _ _,⟨?_,t,?_,?_⟩⟩
  · constructor <;> simp [V,point_T,point_X,point_Y,point_Z,abs_of_pos pos,pos.ne',ne] <;>
      linarith [d.pos]
  · rw [V,point_T,point_Y,abs_of_pos pos,mul_one]; exact l
  · simp [V,point_T,point_Y,point_Z,ne,not_lt_of_ge pos.le]

theorem rays (d : Small h) :
    Mark h true (U s) ∧ Mark h true (U (-s)) ∧ Mark h false (V (h/2)) ∧
    Mark h false (V (-(h/2))) ∧ Mark h false W ∧ 0 < s ∧ 0 < mass h ∧ 0 < half h := by
  have sp : 0 < s := by linarith [sb.1]
  have a : -h/2 ≤ h/2 := by linarith [d.pos]
  have k : -h/2 ≤ -(h/2) := by linarith
  have j : -(h/2) ≤ h/2 := by linarith [d.pos]
  have m : 0 < mass h := add_pos (width_band d a le_rfl).2.1 (width_band d k j).2.1
  exact ⟨north d (abs_of_pos sp),north d (by rw [abs_neg,abs_of_pos sp]),
    tilted d a le_rfl (by linarith [d.pos]),tilted d k j (by linarith [d.pos]),
    south d,sp,m,by unfold half; linarith⟩

theorem balance (h : ℝ) :
    half h • U s + half h • U (-s) =
    s • V (h/2)+s • V (-(h/2))+mass h • W := by
  apply Bloch.ext <;>
    simp only [U,V,W,half,mass,map_add,map_smul,smul_eq_mul,first_eq,point_time,
      point_z,point_u,point_v,tr_eq] <;> ring

end ConeStability.FiveRays.Bloch.Chords
