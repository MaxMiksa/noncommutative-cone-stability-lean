import NoncommutativeConeStability.SimplexTriangle

noncomputable section
open ConeStability.Spin (X pos size project project_neg project_le project_lower project_bound project_scale)

namespace ConeStability.Simplex
def base (i : Bool) (x : X) :=
  project (fun j => T i j x) (fun j => T (!i) j x) (size x)

variable {i : Bool} {x y : X}

theorem sum_pos (hx : pos x) (hy : pos y) : pos (x+y) :=
  (norm_add_le x.2 y.2).trans (add_le_add hx hy)

theorem base_flip (hx : pos x) (i : Bool) : -base i x = base (!i) x := by
  unfold base
  rw [Bool.not_not]
  exact project_neg (T_pair hx i)

theorem base_upper (i : Bool) (j : Fin 3) (x : X) : base i x ≤ T i j x :=
  project_le (fun k => T i k x) (fun k => T (!i) k x) (size x) j

theorem base_lower (hx : pos x) (i : Bool) (j : Fin 3) :
    T i j x - size x ≤ base i x ∨ ∃ k, base i x = T i k x :=
  project_lower (t := fun k => T i k x) (u := fun k => T (!i) k x)
    (fun a b => (T_pair hx i a b).2) j

theorem base_bound (hx : pos x) (i : Bool) : base i x ≤ 0.184*‖x.2‖ := by
  have h : base i x ≤ f*‖x.2‖ :=
    project_bound (t := fun j => T i j x) (u := fun j => T (!i) j x)
      (mul_nonneg f_range.1 (norm_nonneg _)) (fun j => (T_range hx i j).2)
      (fun j => (T_range hx (!i) j).1)
  exact h.trans (mul_le_mul_of_nonneg_right f_range.2.le (norm_nonneg _))

theorem base_nonpos (ht : ∀ j, T i j x ≤ size x) (hu : ∀ j, 0 ≤ T (!i) j x) :
    base i x ≤ 0 :=
  project_bound (t := fun j => T i j x) (u := fun j => T (!i) j x)
    (le_refl 0) (fun j => by simpa only [add_zero] using ht j)
    (fun j => by simpa only [neg_zero] using hu j)

theorem base_scale {a : ℝ} (ha : 0 ≤ a) (i : Bool) (x : X) :
    base i (a • x) = a*base i x := by
  simp only [base,T_scale,size_scale ha]
  exact project_scale ha (fun j => T i j x) (fun j => T (!i) j x) (size x)

theorem size_nonneg_of_pos (hx : pos x) : 0 ≤ size x :=
  div_nonneg (add_nonneg (pos_time hx) (norm_nonneg _)) (by norm_num)

theorem edge_budget (hx : pos x) (h : n*x.1 ≤ size x) :
    0 ≤ c*x.1 - size x ∧ c*x.1 - size x ≤ 0.334*x.1 := by
  have ht := pos_time hx
  constructor
  · linarith only [size_le hx,mul_le_mul_of_nonneg_right (show 1 ≤ c by
      linarith only [c_range]) ht]
  · linarith only [h,mul_le_mul_of_nonneg_right edge_cost.le ht]
end ConeStability.Simplex

namespace ConeStability.Simplex
open Classical

def faceValue (i : Bool) (x : X) :=
  if Tip i x then c*x.1 else c*x.1-size x

/-- The two orientations give opposite values on the cone. -/
def F (i : Bool) (x : X) :=
  if Face i x then faceValue i x else
  if Face (!i) x then -faceValue (!i) x else base i x

variable {i : Bool} {x : X} {a : ℝ}

theorem generic (h : ¬Face i x) (k : ¬Face (!i) x) : F i x = base i x := by
  rw [F,if_neg h,if_neg k]

theorem edgeValue (h : Face i x) (k : ¬Tip i x) : F i x = c*x.1-size x := by
  rw [F,if_pos h,faceValue,if_neg k]

theorem face_time (h : Face i x) : 0 < x.1 := by
  obtain ⟨j,k,_,b,d,_,_,hp,rfl⟩ := h
  simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,ray,mul_one] using hp

private theorem scale_tip (ha : 0 < a) (h : Tip i x) : Tip i (a • x) := by
  obtain ⟨j,hx,e⟩ := h
  refine ⟨j,mul_pos ha hx,?_⟩
  change a • x = (a*x.1) • ray i j
  rw [mul_smul,← e]

private theorem scale_face (ha : 0 < a) (h : Face i x) : Face i (a • x) := by
  obtain ⟨j,k,hjk,b,d,hb,hd,hp,rfl⟩ := h
  refine ⟨j,k,hjk,a*b,a*d,mul_nonneg ha.le hb,mul_nonneg ha.le hd,?_,?_⟩
  · rw [← mul_add]
    exact mul_pos ha hp
  · rw [smul_add,mul_smul,mul_smul]

theorem F_zero (i : Bool) : F i 0 = 0 := by
  have hn (b) : ¬Face b 0 := fun g => (lt_irrefl (0:ℝ)) (face_time g)
  rw [generic (hn i) (hn (!i))]
  simpa only [zero_smul,zero_mul] using base_scale (le_refl (0:ℝ)) i (0 : X)

theorem homogeneous (i : Bool) (ha : 0 ≤ a) (x : X) : F i (a • x) = a*F i x := by
  rcases ha.eq_or_lt with e|hp
  · subst a
    rw [zero_smul,F_zero,zero_mul]
  have hf (b) : Face b (a • x) ↔ Face b x :=
    ⟨fun g => by simpa only [inv_smul_smul₀ hp.ne'] using scale_face (inv_pos.mpr hp) g,
      scale_face hp⟩
  have ht (b) : Tip b (a • x) ↔ Tip b x :=
    ⟨fun g => by simpa only [inv_smul_smul₀ hp.ne'] using scale_tip (inv_pos.mpr hp) g,
      scale_tip hp⟩
  have hv (b) : faceValue b (a • x) = a*faceValue b x := by
    simp only [faceValue,ht,Prod.smul_fst,smul_eq_mul,size_scale ha]
    split <;> ring
  simp only [F,hf,hv,base_scale ha,mul_ite,mul_neg]
end ConeStability.Simplex

namespace ConeStability.Simplex
variable {i : Bool} {x y : X}

theorem swap (i : Bool) (hx : pos x) : F (!i) x = -F i x := by
  unfold F
  rw [Bool.not_not]
  by_cases h : Face i x
  · rw [if_neg (face_disjoint h),if_pos h,if_pos h]
  rw [if_neg h,if_neg h]
  split
  · simp
  · exact (base_flip hx i).symm

theorem tipValue (h : Tip i x) : F i x = c*x.1 := by
  rw [F,if_pos (tip_face h),faceValue,if_pos h]

theorem rayValue (i : Bool) (j : Fin 3) : F i (ray i j) = c := by
  have ht : Tip i (ray i j) := ⟨j,zero_lt_one,by change _ = (1:ℝ) • _; rw [one_smul]⟩
  rw [tipValue ht]
  exact mul_one _

theorem otherRayValue (i : Bool) (j : Fin 3) : F i (ray (!i) j) = -c := by
  have h := swap i (ray_pos (!i) j)
  rw [rayValue] at h
  linarith only [h]

theorem face_nonneg (hx : pos x) (h : Face i x) : 0 ≤ F i x := by
  by_cases t : Tip i x
  · rw [tipValue t]
    exact mul_nonneg (by linarith only [c_range]) (pos_time hx)
  rw [edgeValue h t]
  exact (edge_budget hx (face_size h)).1

theorem ordinary (hx : pos x) (ht : ¬Tip i x) : F i x ≤ 0.334*x.1 := by
  by_cases h : Face i x
  · rw [edgeValue h ht]
    exact (edge_budget hx (face_size h)).2
  by_cases k : Face (!i) x
  · have hn := face_nonneg hx k
    rw [swap i hx] at hn
    linarith only [hn,pos_time hx]
  rw [generic h k]
  linarith only [base_bound hx i,show ‖x.2‖ ≤ x.1 from hx,pos_time hx]

/-- A single family of upper barriers covers both signs away from the chosen tips. -/
theorem barrier (hx : pos x) (ht : ¬Tip i x) (j : Fin 3) : F i x ≤ T i j x := by
  by_cases h : Face i x
  · linarith only [ordinary hx ht,(face_T h j).1,pos_time hx]
  by_cases k : Face (!i) x
  · have hn := face_nonneg hx k
    have hc := face_cross k j
    rw [Bool.not_not] at hc
    rw [swap i hx] at hn
    linarith only [hn,hc]
  rw [generic h k]
  exact base_upper i j x

theorem tip_support (h : Tip i x) :
    ∃ j, F i x = T i j x ∧ ∀ k, F i x ≤ L i j x + T i k x ∨ j = k := by
  rw [tipValue h]
  obtain ⟨j,hp,e⟩ := h
  refine ⟨j,?_,?_⟩
  · calc
      c*x.1 = T i j (x.1 • ray i j) := by rw [T_scale,T_ray,mul_comm]
      _ = T i j x := congrArg (T i j) e.symm
  intro k
  by_cases ne : j = k
  · exact .inr ne
  left
  calc
    c*x.1 ≤ L i j (x.1 • ray i j) + T i k (x.1 • ray i j) := by
      rw [L_scale,T_scale,← mul_add,mul_comm c]
      exact mul_le_mul_of_nonneg_left (LT_ray i ne) hp.le
    _ = L i j x + T i k x := congrArg (fun z => L i j z + T i k z) e.symm

theorem clipped_sum (hx : pos x) (hy : pos y) (h : Tip i x) (k : ¬Tip i y) :
    F i x + F i y ≤ size (x+y) + base i (x+y) := by
  obtain ⟨j,hj,g⟩ := tip_support h
  have hw := sum_pos hx hy
  have u : F i x + F i y ≤ T i j (x+y) := by
    rw [T_add,hj]
    exact add_le_add le_rfl (barrier hy k j)
  rcases base_lower hw i j with v|⟨r,hr⟩
  · linarith only [u,v]
  rw [hr]
  rcases g r with w|rfl
  · have b := (L_bounds hw i j).2
    rw [L_add] at b
    rw [T_add]
    linarith only [w,b,(L_bounds hy i j).1,barrier hy k r]
  · linarith only [u,size_nonneg_of_pos hw]
end ConeStability.Simplex

namespace ConeStability.Simplex
variable {i : Bool} {x y : X}

private theorem opposite_sum (hy : pos y) (h : Tip i x) (g : Face (!i) (x+y)) :
    F i x + F i y ≤ 2*size (x+y) - c*(x+y).1 := by
  have hs := face_size g
  have hp := face_time g
  rw [tipValue h]
  obtain ⟨j,hx,ex⟩ := h
  obtain ⟨k,m,ne,b,d,hb,hd,_,e⟩ := g
  have et : (x+y).1 = b+d := by
    rw [e]
    change b*1+d*1 = b+d
    ring
  have eq : x.1 • ray i j + y = b • ray (!i) k + d • ray (!i) m := by
    rw [← ex,e]
  obtain ⟨ratio,ht,hu,off⟩ := opposite hx hb hd ne hy eq
  have hn (u) : ¬Face u y := by
    rintro ⟨r,t,_,v,w,hv,hw,_,he⟩
    exact off u r t v w hv hw he
  rw [generic (hn i) (hn (!i))]
  rw [← et] at ratio
  have scaled := mul_le_mul_of_nonneg_left ratio (show 0 ≤ c by linarith only [c_range])
  linarith only [scaled,base_nonpos ht hu,hs,mul_le_mul_of_nonneg_right edge_margin.le hp.le]

private theorem face_allowance (h : Face i x) (hx : pos x) :
    c*x.1 ≤ size x + F i x := by
  by_cases t : Tip i x
  · rw [tipValue t]
    exact le_add_of_nonneg_left (size_nonneg_of_pos hx)
  rw [edgeValue h t]
  linarith

private theorem mixed_sum (hx : pos x) (hy : pos y) (h : Tip i x)
    (hn : ¬Tip (!i) (x+y)) : F i x + F i y ≤ size (x+y) + F i (x+y) := by
  have hw := sum_pos hx hy
  by_cases k : Tip i y
  · apply le_trans _ (face_allowance (tip_join h k) hw)
    rw [tipValue h,tipValue k,Prod.fst_add,mul_add]
  by_cases g : Face i (x+y)
  · obtain ⟨j,hj,_⟩ := tip_support h
    apply le_trans _ (face_allowance g hw)
    apply le_trans _ (face_T g j).2
    rw [T_add,hj]
    exact add_le_add le_rfl (barrier hy k j)
  by_cases u : Face (!i) (x+y)
  · have v := edgeValue u hn
    rw [swap i hw] at v
    linarith only [opposite_sum hy h u,v]
  rw [generic g u]
  exact clipped_sum hx hy h k

private theorem ordinary_allowance (hx : pos x) (hn : ¬Tip (!i) x) :
    0.334*x.1 ≤ size x + F i x := by
  have ht := pos_time hx
  have h := swap i hx
  by_cases k : Face (!i) x
  · have bound := ordinary hx hn
    linarith only [bound,h,face_size k,mul_le_mul_of_nonneg_right n_range.1.le ht,ht]
  by_cases g : Face i x
  · unfold size
    linarith only [ht,norm_nonneg x.2,face_nonneg hx g]
  have b := base_bound hx (!i)
  rw [← generic (i := !i) k (by rwa [Bool.not_not])] at b
  unfold size
  linarith only [b,h,ht,norm_nonneg x.2]

theorem oneSide (i : Bool) (hx : pos x) (hy : pos y) :
    F i x + F i y ≤ size (x+y) + F i (x+y) := by
  have hw := sum_pos hx hy
  by_cases nx : x = 0
  · subst x
    rw [zero_add,F_zero,zero_add]
    exact le_add_of_nonneg_left (size_nonneg_of_pos hy)
  by_cases ny : y = 0
  · subst y
    rw [add_zero,F_zero,add_zero]
    exact le_add_of_nonneg_left (size_nonneg_of_pos hx)
  by_cases hn : Tip (!i) (x+y)
  · obtain ⟨a,b⟩ := tip_split hx hy nx ny hn
    have v : F i x + F i y = F i (x+y) := by
      have e : F (!i) x + F (!i) y = F (!i) (x+y) := by
        rw [tipValue a,tipValue b,tipValue hn,Prod.fst_add,mul_add]
      rw [swap i hx,swap i hy,swap i hw] at e
      linarith only [e]
    rw [v]
    exact le_add_of_nonneg_left (size_nonneg_of_pos hw)
  by_cases h : Tip i x
  · exact mixed_sum hx hy h hn
  by_cases k : Tip i y
  · rw [add_comm x y,add_comm (F i x)]
    exact mixed_sum hy hx k (by rwa [add_comm y x])
  apply le_trans _ (ordinary_allowance hw hn)
  rw [Prod.fst_add,mul_add]
  exact add_le_add (ordinary hx h) (ordinary hy k)

theorem defect (hx : pos x) (hy : pos y) :
    |F true (x+y) - F true x - F true y| ≤ size (x+y) := by
  have p := oneSide true hx hy
  have m := oneSide (!true) hx hy
  rw [swap true hx,swap true hy,swap true (sum_pos hx hy)] at m
  exact abs_le.mpr ⟨by linarith only [p],by linarith only [m]⟩
end ConeStability.Simplex
