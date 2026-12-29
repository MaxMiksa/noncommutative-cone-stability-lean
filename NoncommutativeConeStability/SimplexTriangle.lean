import NoncommutativeConeStability.SpinFrame
import NoncommutativeConeStability.TriangleClip

noncomputable section

open ConeStability.Spin (V X pos size axis dir axis_norm dir_axis dir_same dir_cross dir_sum)

namespace ConeStability.Simplex
def q : ℝ := 0.487
def s := Real.sqrt (1-q^2)
def B : ℝ := 0.451
def A := Real.sqrt (2*(1-B^2))
def c := (1+A*s+B*q)/2
def n := (1+Real.sqrt (q^2+s^2/4))/2
def M := B*q-A*s/2
def l : ℝ := 0.66
def f := (Real.sqrt (A^2+B^2)-1)/2
end ConeStability.Simplex

namespace ConeStability.Simplex
theorem s_sq : s^2 = 1-q^2 := Real.sq_sqrt (by norm_num [q])
theorem A_sq : A^2 = 2*(1-B^2) := Real.sq_sqrt (by norm_num [B])
theorem s_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num [q])
theorem A_pos : 0 < A := Real.sqrt_pos.mpr (by norm_num [B])

theorem As_range : 1.1024249 < A*s ∧ A*s < 1.1024250 := by
  have e : (A*s)^2 = 2*(1-B^2)*(1-q^2) := by rw [mul_pow,A_sq,s_sq]
  norm_num [q,B] at e
  have h := mul_pos A_pos s_pos
  constructor <;> nlinarith only [e,h]

theorem c_range : 1.161030 < c ∧ c < 1.161031 := by
  unfold c B q
  constructor <;> linarith only [As_range]

theorem n_range : 0.827061 < n ∧ n < 0.827062 := by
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

theorem M_range : -0.331576 < M ∧ M < -0.331575 := by
  unfold M B q
  constructor <;> linarith only [As_range]

theorem conflict_sq : l^2+A^2+B^2+2*l*M < 1.4^2 := by
  have h := A_sq
  unfold l B at *
  linarith only [M_range,h]

theorem barrier_margin : 0.3341 < (1+M)/2 := by linarith only [M_range]
theorem conflict_margin : c < (2+l+M)/2 := by unfold l; linarith only [M_range,c_range]
theorem edge_margin : 11*c/8 < 2*n := by linarith only [n_range,c_range]
theorem edge_cost : c-n < 0.334 := by linarith only [n_range,c_range]
theorem plane_margin : A*s < 1+B*q := by unfold B q; linarith only [As_range]
theorem span_margin : A^2/4+B^2 ≤ 1 := by rw [A_sq]; norm_num [B]
end ConeStability.Simplex

namespace ConeStability.Simplex
open scoped RealInnerProductSpace

def p (i : Bool) (j : Fin 3) := s • dir i j + q • axis

def ray (i : Bool) (j : Fin 3) : X := (1, p i j)

def coef (i : Bool) (j : Fin 3) := A • dir i j + B • axis

def T (i : Bool) (j : Fin 3) (x : X) := (x.1 + ⟪coef i j, x.2⟫)/2

end ConeStability.Simplex

namespace ConeStability.Simplex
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
end ConeStability.Simplex

namespace ConeStability.Simplex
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
end ConeStability.Simplex

namespace ConeStability.Simplex
open scoped RealInnerProductSpace

def Tip (i : Bool) (x : X) := ∃ j, 0 < x.1 ∧ x = x.1 • ray i j

def Face (i : Bool) (x : X) :=
  ∃ k m : Fin 3, k ≠ m ∧ ∃ b d : ℝ, 0 ≤ b ∧ 0 ≤ d ∧ 0 < b+d ∧
    x = b • ray i k + d • ray i m
end ConeStability.Simplex

namespace ConeStability.Simplex
open scoped RealInnerProductSpace

variable {i : Bool} {x y : X}

theorem tip_face (h : Tip i x) : Face i x := by
  obtain ⟨j,t,e⟩ := h
  obtain ⟨k,hk⟩ := exists_ne j
  exact ⟨j,k,hk.symm,x.1,0,t.le,le_rfl,by simpa using t,by simpa using e⟩

theorem tip_join (hx : Tip i x) (hy : Tip i y) : Face i (x+y) := by
  obtain ⟨j,t,e⟩ := hx
  obtain ⟨k,u,g⟩ := hy
  by_cases h : j = k
  · subst k
    apply tip_face
    exact ⟨j,add_pos t u,by rw [Prod.fst_add,add_smul]; exact congrArg₂ (·+·) e g⟩
  exact ⟨j,k,h,x.1,y.1,t.le,u.le,add_pos t u,congrArg₂ (·+·) e g⟩

private theorem forced {j : Fin 3} (hx : pos x) (nx : x ≠ 0)
    (h : ⟪p i j,x.2⟫ = x.1) : Tip i x := by
  have z := pos_time hx
  have e : x.2 = x.1 • p i j := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg z,p_norm,real_inner_smul_right,
      real_inner_comm,h]
    have t := pow_le_pow_left₀ (norm_nonneg x.2) hx 2
    exact le_antisymm (by linarith only [t]) (by
      have a := abs_real_inner_le_norm (p i j) x.2
      rw [h,p_norm,one_mul,abs_of_nonneg z] at a
      linarith only [pow_le_pow_left₀ z a 2])
  have v : x = x.1 • ray i j := Prod.ext (mul_one _).symm e
  exact ⟨j,z.lt_of_ne (fun g => nx (by simpa [← g] using v)),v⟩

theorem tip_split (hx : pos x) (hy : pos y) (nx : x ≠ 0) (ny : y ≠ 0)
    (h : Tip i (x+y)) : Tip i x ∧ Tip i y := by
  obtain ⟨j,_,e⟩ := h
  have eq := congrArg (fun z : X => ⟪p i j,z.2⟫) e
  simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,ray,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,p_norm,one_pow,mul_one] at eq
  have b (v : X) (hv : pos v) : ⟪p i j,v.2⟫ ≤ v.1 := by
    have d := abs_real_inner_le_norm (p i j) v.2
    rw [p_norm,one_mul] at d
    exact (le_abs_self _).trans (d.trans hv)
  exact ⟨forced (j:=j) hx nx (by linarith only [eq,b x hx,b y hy]),
    forced (j:=j) hy ny (by linarith only [eq,b x hx,b y hy])⟩

private theorem face_radius (h : Face i x) : Real.sqrt (q^2+s^2/4)*x.1 ≤ ‖x.2‖ := by
  obtain ⟨k,m,ne,b,d,hb,hd,_,rfl⟩ := h
  change Real.sqrt _ * (b*1+d*1) ≤ ‖b • p i k + d • p i m‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),norm_add_sq_real,norm_smul,norm_smul,
    Real.norm_of_nonneg hb,Real.norm_of_nonneg hd,p_norm,p_norm,real_inner_smul_left,
    real_inner_smul_right,p_same,if_neg ne,s_sq]
  unfold q
  linarith only [sq_nonneg (b-d)]

theorem face_size (h : Face i x) : n*x.1 ≤ size x := by
  unfold n size
  linarith only [face_radius h]

theorem face_disjoint (h : Face i x) : ¬ Face (!i) x := by
  intro g
  have k := face_size h
  obtain ⟨a,b,_,u,v,_,_,t,e⟩ := h
  obtain ⟨j,m,_,w,z,_,_,_,r⟩ := g
  have a1 : x.1 = u+v := by simpa [ray] using congrArg Prod.fst e
  have b1 : x.1 = w+z := by simpa [ray] using congrArg Prod.fst r
  have val : ‖x.2‖^2 = (q*x.1)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [e]
    conv_lhs => rhs; rw [r]
    simp only [Prod.snd_add,Prod.smul_snd,ray,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,p_cross]
    rw [show (q*x.1)^2 = q^2*(u+v)*(w+z) by rw [← a1,← b1]; ring]
    ring
  have posx : 0 < x.1 := a1.symm ▸ t
  have eq : ‖x.2‖ ≤ q*x.1 :=
    le_of_sq_le_sq val.le (mul_nonneg (by norm_num [q]) posx.le)
  unfold size at k
  unfold q at eq
  linarith only [eq,k,mul_lt_mul_of_pos_right n_range.1 posx,posx]

theorem face_T (h : Face i x) (j : Fin 3) :
    0.3341*x.1 ≤ T i j x ∧ T i j x ≤ c*x.1 := by
  have one (a : Fin 3) : 0.3341 ≤ T i j (ray i a) ∧ T i j (ray i a) ≤ c := by
    simp only [T,ray,cp_same]
    split
    · rw [← add_assoc,show (1+A*s+B*q)/2 = c from rfl]
      exact ⟨by linarith only [c_range],le_rfl⟩
    · constructor <;> linarith only [c_range,barrier_margin,M_range]
  obtain ⟨k,m,_,b,d,hb,hd,_,rfl⟩ := h
  rw [T_add,T_scale,T_scale,show (b • ray i k + d • ray i m).1 = b+d by simp [ray]]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (one k).1 hb,mul_le_mul_of_nonneg_left (one m).1 hd]
  · linarith only [mul_le_mul_of_nonneg_left (one k).2 hb,mul_le_mul_of_nonneg_left (one m).2 hd]

theorem face_cross (h : Face i x) (j : Fin 3) : 0 ≤ T (!i) j x := by
  have a (k : Fin 3) : 0 ≤ T (!i) j (ray i k) := by
    have b := cp_cross (!i) j k
    rw [Bool.not_not] at b
    simp only [T,ray,b]
    norm_num [B,q]
  obtain ⟨k,m,_,b,d,hb,hd,_,rfl⟩ := h
  rw [T_add,T_scale,T_scale]
  exact add_nonneg (mul_nonneg hb (a k)) (mul_nonneg hd (a m))
end ConeStability.Simplex

namespace ConeStability.Simplex
open scoped RealInnerProductSpace

private theorem opposite_norm {i : Bool} {j k m : Fin 3} {a b d : ℝ} {z : V}
    (hk : k ≠ m) (hz : z = b • p (!i) k + d • p (!i) m - a • p i j) :
    ‖z‖ ^ 2 = q ^ 2 * (b + d - a) ^ 2 +
      s ^ 2 * (a ^ 2 + (b + d) ^ 2 / 4 + 3 * (b - d) ^ 2 / 4) := by
  have rev (r : Fin 3) : ⟪p (!i) r, p i j⟫ = q ^ 2 := by
    rw [real_inner_comm, p_cross]
  rw [hz, norm_sub_sq_real, norm_add_sq_real, inner_add_left]
  simp only [norm_smul, p_norm, Real.norm_eq_abs, mul_one, sq_abs,
    real_inner_smul_left, real_inner_smul_right, rev, p_same, if_neg hk, s_sq]
  ring

private theorem opposite_estimates {a b d h : ℝ}
    (ha : 0 < a) (hh : 0 ≤ h) (hp : h ≤ b + d - a)
    (he : h ^ 2 = q ^ 2 * (b + d - a) ^ 2 +
      s ^ 2 * (a ^ 2 + (b + d) ^ 2 / 4 + 3 * (b - d) ^ 2 / 4)) :
    a ≤ 3/8 * (b + d) ∧ 0.4 * (b + d) ≤ h := by
  rw [s_sq, q] at he
  have ht : 0 < b + d := by linarith only [hp, hh, ha]
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith only [he, pow_le_pow_left₀ hh hp 2, sq_nonneg (b - d)]
  · by_contra! hlt
    linarith only [he, pow_lt_pow_left₀ hlt hh (by decide : 2 ≠ 0),
      sq_nonneg (b + d - a), sq_nonneg a, sq_nonneg (b - d), sq_nonneg (b + d)]

private theorem transverse_zero (i : Bool) (j r t : Fin 3) (v w : ℝ) :
    ⟪dir i j, v • p (!i) r + w • p (!i) t⟫ = 0 := by
  simp only [p, inner_add_right, real_inner_smul_right, dir_cross, dir_axis, mul_zero, add_zero]

private theorem opposite_off_edges {i : Bool} {j k m : Fin 3} {a b d : ℝ} {z : V}
    (ha : 0 < a) (ht : 0 < b + d) (hk : k ≠ m)
    (hz : z = b • p (!i) k + d • p (!i) m - a • p i j)
    (u : Bool) (r t : Fin 3) (v w : ℝ) :
    z ≠ v • p u r + w • p u t := by
  intro e
  rcases show u = i ∨ u = !i by cases i <;> cases u <;> simp with h | h
  · subst u
    have vanish (l : Fin 3) : ⟪dir (!i) l, z⟫ = 0 := by
      rw [e]
      simpa only [Bool.not_not] using transverse_zero (!i) l r t v w
    have cross (l : Fin 3) : ⟪dir (!i) l, dir i j⟫ = 0 := by
      rw [real_inner_comm, dir_cross]
    have left := vanish k
    have right := vanish m
    simp only [hz, p, inner_sub_right, inner_add_right, real_inner_smul_right,
      dir_same, dir_axis, cross, if_true, if_neg hk, if_neg hk.symm] at left right
    linarith only [left, right, mul_pos ht s_pos]
  · subst u
    have vanish : ⟪dir i j, z⟫ = 0 := by rw [e, transverse_zero]
    rw [hz, inner_sub_right, transverse_zero] at vanish
    simp only [p, inner_add_right, real_inner_smul_right, dir_same, if_true,
      dir_axis] at vanish
    linarith only [vanish, mul_pos ha s_pos]

private theorem same_lower (i : Bool) (r t : Fin 3) :
    -0.332 ≤ ⟪coef i r, p i t⟫ := by
  rw [cp_same]
  split
  · unfold B q
    linarith only [As_range]
  · linarith only [M_range]

theorem opposite {i : Bool} {j k m : Fin 3} {a b d : ℝ} {y : X}
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hk : k ≠ m) (hy : pos y)
    (e : a • ray i j + y = b • ray (!i) k + d • ray (!i) m) :
    a ≤ 3/8*(b+d) ∧ (∀ r, T i r y ≤ size y) ∧ (∀ r, 0 ≤ T (!i) r y) ∧
    (∀ (u : Bool) (r t : Fin 3) (v w : ℝ), 0 ≤ v → 0 ≤ w →
      y ≠ v • ray u r + w • ray u t) := by
  have time : y.1 = b + d - a := by
    have h := congrArg Prod.fst e
    change a * 1 + y.1 = b * 1 + d * 1 at h
    linarith only [h]
  have space : y.2 = b • p (!i) k + d • p (!i) m - a • p i j := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact congrArg Prod.snd e
  unfold pos at hy
  rw [time] at hy
  obtain ⟨bound, lower⟩ := opposite_estimates ha (norm_nonneg _) hy (opposite_norm hk space)
  have ht : 0 < b + d := by linarith only [bound, ha]
  refine ⟨bound, ?_, ?_, ?_⟩
  · intro r
    have proj : ⟪coef i r, y.2⟫ ≤ ‖y.2‖ := by
      rw [space, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, cp_cross, cp_cross, ← space]
      unfold B q
      linarith only [mul_le_mul_of_nonneg_left (same_lower i r j) ha.le, bound, lower, ht]
    unfold T size
    linarith only [proj]
  · intro r
    have cross : ⟪coef (!i) r, p i j⟫ = B*q := by
      simpa only [Bool.not_not] using cp_cross (!i) r j
    unfold T
    rw [time, space, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, cross]
    unfold B q
    linarith only [mul_le_mul_of_nonneg_left (same_lower (!i) r k) hb,
      mul_le_mul_of_nonneg_left (same_lower (!i) r m) hd, bound, ht]
  · intro u r t v w _ _ eq
    exact opposite_off_edges ha ht hk space u r t v w (congrArg Prod.snd eq)
end ConeStability.Simplex
