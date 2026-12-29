import NoncommutativeConeStability.SimplexCone

noncomputable section
namespace ConeStability.SimplexFamily
open SimplexClifford
open scoped RealInnerProductSpace
variable (D : Scheme)

variable {i : Bool} {x y : X D}

theorem tip_face (h : Tip D i x) : Face D i x := by
  obtain ⟨j,t,e⟩ := h
  haveI : Nontrivial (Vertex D.toParameters) := ⟨⟨none,some 0,by simp⟩⟩
  obtain ⟨k,hk⟩ := exists_ne j
  exact ⟨j,k,hk.symm,x.1,0,t.le,le_rfl,by simpa using t,by simpa using e⟩

theorem tip_join (hx : Tip D i x) (hy : Tip D i y) : Face D i (x+y) := by
  obtain ⟨j,t,e⟩ := hx
  obtain ⟨k,u,g⟩ := hy
  by_cases h : j = k
  · subst k
    apply (tip_face D)
    exact ⟨j,add_pos t u,by rw [Prod.fst_add,add_smul]; exact congrArg₂ (·+·) e g⟩
  exact ⟨j,k,h,x.1,y.1,t.le,u.le,add_pos t u,congrArg₂ (·+·) e g⟩

private theorem forced {j : Vertex D.toParameters} (hx : pos x) (nx : x ≠ 0)
    (h : ⟪p D i j,x.2⟫ = x.1) : Tip D i x := by
  have z := pos_time D hx
  have e : x.2 = x.1 • p D i j := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg z,(p_norm D),real_inner_smul_right,
      real_inner_comm,h]
    have t := pow_le_pow_left₀ (norm_nonneg x.2) hx 2
    exact le_antisymm (by linarith only [t]) (by
      have a := abs_real_inner_le_norm (p D i j) x.2
      rw [h,(p_norm D),one_mul,abs_of_nonneg z] at a
      linarith only [pow_le_pow_left₀ z a 2])
  have v : x = x.1 • ray D i j := Prod.ext (mul_one _).symm e
  exact ⟨j,z.lt_of_ne (fun g => nx (by simpa [← g] using v)),v⟩

theorem tip_split (hx : pos x) (hy : pos y) (nx : x ≠ 0) (ny : y ≠ 0)
    (h : Tip D i (x+y)) : Tip D i x ∧ Tip D i y := by
  obtain ⟨j,_,e⟩ := h
  have eq := congrArg (fun z : X D => ⟪p D i j,z.2⟫) e
  simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,ray,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,(p_norm D),one_pow,mul_one] at eq
  have b (v : X D) (hv : pos v) : ⟪p D i j,v.2⟫ ≤ v.1 := by
    have d := abs_real_inner_le_norm (p D i j) v.2
    rw [(p_norm D),one_mul] at d
    exact (le_abs_self _).trans (d.trans hv)
  exact ⟨forced D (j:=j) hx nx (by linarith only [eq,b x hx,b y hy]),
    forced D (j:=j) hy ny (by linarith only [eq,b x hx,b y hy])⟩

private theorem face_radius (h : Face D i x) : (2*D.n-1)*x.1 ≤ ‖x.2‖ := by
  obtain ⟨k,m,ne,b,d,hb,hd,_,rfl⟩ := h
  change (2*D.n-1) * (b*1+d*1) ≤ ‖b • p D i k + d • p D i m‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,D.n_sq,norm_add_sq_real,norm_smul,norm_smul,
    Real.norm_of_nonneg hb,Real.norm_of_nonneg hd,(p_norm D),(p_norm D),real_inner_smul_left,
    real_inner_smul_right,(p_same D),if_neg ne]
  have z := mul_nonneg (sq_nonneg D.s) (mul_nonneg
    (show 0 ≤ 1+D.t by linarith [D.tr.1]) (sq_nonneg (b-d)))
  rw [D.s_sq] at z ⊢
  linarith only [z]

theorem face_size (h : Face D i x) : D.n*x.1 ≤ size x := by
  unfold size
  linarith only [face_radius D h]

theorem face_disjoint (h : Face D i x) : ¬ Face D (!i) x := by
  intro g
  have k := face_size D h
  obtain ⟨a,b,_,u,v,_,_,t,e⟩ := h
  obtain ⟨j,m,_,w,z,_,_,_,r⟩ := g
  have a1 : x.1 = u+v := by simpa [ray] using congrArg Prod.fst e
  have b1 : x.1 = w+z := by simpa [ray] using congrArg Prod.fst r
  have val : ‖x.2‖^2 = (D.q*x.1)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [e]
    conv_lhs => rhs; rw [r]
    simp only [Prod.snd_add,Prod.smul_snd,ray,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,(p_cross D)]
    rw [show (D.q*x.1)^2 = D.q^2*(u+v)*(w+z) by rw [← a1,← b1]; ring]
    ring
  have posx : 0 < x.1 := a1.symm ▸ t
  have eq : ‖x.2‖ ≤ D.q*x.1 :=
    le_of_sq_le_sq val.le (mul_nonneg D.qr.1 posx.le)
  unfold size at k
  have up := mul_le_mul_of_nonneg_right D.qr.2 posx.le
  linarith only [eq,k,up,mul_lt_mul_of_pos_right D.n_range posx,posx]

theorem face_T (h : Face D i x) (j : Vertex D.toParameters) :
    (r D)*x.1 ≤ T D i j x ∧ T D i j x ≤ (c D)*x.1 := by
  have one (a : Vertex D.toParameters) : (r D) ≤ T D i j (ray D i a) ∧ T D i j (ray D i a) ≤ (c D) := by
    simp only [T,ray,(cp_same D)]
    split
    · rw [← add_assoc,show (1+D.A*D.s+D.B*D.q)/2 = (c D) from rfl]
      exact ⟨by linarith only [(c_range D),(r_range D)],le_rfl⟩
    · exact ⟨le_rfl,by linarith only [(c_range D),(M_range D)]⟩
  obtain ⟨k,m,_,b,d,hb,hd,_,rfl⟩ := h
  rw [(T_add D),(T_scale D),(T_scale D),show (b • ray D i k + d • ray D i m).1 = b+d by simp [ray]]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (one k).1 hb,mul_le_mul_of_nonneg_left (one m).1 hd]
  · linarith only [mul_le_mul_of_nonneg_left (one k).2 hb,mul_le_mul_of_nonneg_left (one m).2 hd]

theorem face_cross (h : Face D i x) (j : Vertex D.toParameters) : 0 ≤ T D (!i) j x := by
  have a (k : Vertex D.toParameters) : 0 ≤ T D (!i) j (ray D i k) := by
    have b := cp_cross D (!i) j k
    rw [Bool.not_not] at b
    simp only [T,ray,b]
    linarith only [(Bq D)]
  obtain ⟨k,m,_,b,d,hb,hd,_,rfl⟩ := h
  rw [(T_add D),(T_scale D),(T_scale D)]
  exact add_nonneg (mul_nonneg hb (a k)) (mul_nonneg hd (a m))
end ConeStability.SimplexFamily
