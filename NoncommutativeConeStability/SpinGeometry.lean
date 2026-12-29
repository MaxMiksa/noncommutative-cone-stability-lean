import NoncommutativeConeStability.SpinLaws
import NoncommutativeConeStability.SpinFaces

noncomputable section
namespace ConeStability.Spin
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
    0.335*x.1 ≤ T i j x ∧ T i j x ≤ c*x.1 := by
  have one (a : Fin 3) : 0.335 ≤ T i j (ray i a) ∧ T i j (ray i a) ≤ c := by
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

end ConeStability.Spin
