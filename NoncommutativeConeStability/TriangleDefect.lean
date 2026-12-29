import NoncommutativeConeStability.TriangleBarrier
import NoncommutativeConeStability.Opposite

noncomputable section
namespace ConeStability.Spin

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
    0.333*x.1 ≤ size x + F i x := by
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

end ConeStability.Spin
