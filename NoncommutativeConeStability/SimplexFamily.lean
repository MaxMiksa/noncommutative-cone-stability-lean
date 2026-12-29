import NoncommutativeConeStability.SimplexValues
import NoncommutativeConeStability.SimplexOpposite

noncomputable section
namespace ConeStability.SimplexFamily
open SimplexClifford
variable (D : Scheme)
variable {i : Bool} {x y : X D}

private theorem opposite_sum (hy : pos y) (h : Tip D i x) (g : Face D (!i) (x+y)) :
    F D i x + F D i y ≤ 2*size (x+y) - (c D)*(x+y).1 := by
  have hs := face_size D g
  have hp := face_time D g
  rw [tipValue D h]
  obtain ⟨j,hx,ex⟩ := h
  obtain ⟨k,m,ne,b,d,hb,hd,_,e⟩ := g
  have et : (x+y).1 = b+d := by
    rw [e]
    change b*1+d*1 = b+d
    ring
  have eq : x.1 • ray D i j + y = b • ray D (!i) k + d • ray D (!i) m := by
    rw [← ex,e]
  obtain ⟨ratio,ht,hu,off⟩ := opposite D hx hb hd ne hy eq
  have hn (u) : ¬Face D u y := by
    rintro ⟨r,t,_,v,w,hv,hw,_,he⟩
    exact off u r t v w hv hw he
  rw [generic D (hn i) (hn (!i))]
  rw [← et] at ratio
  have scaled := mul_le_mul_of_nonneg_left ratio (show 0 ≤ (c D) by linarith only [(c_range D)])
  linarith only [scaled,base_nonpos D ht hu,hs,mul_le_mul_of_nonneg_right (show (1+(1+D.t)/4)*c D ≤ 2*D.n from D.edge_margin.le) hp.le]

private theorem face_allowance (h : Face D i x) (hx : pos x) :
    (c D)*x.1 ≤ size x + F D i x := by
  by_cases t : Tip D i x
  · rw [tipValue D t]
    exact le_add_of_nonneg_left (size_nonneg_of_pos D hx)
  rw [edgeValue D h t]
  linarith

private theorem mixed_sum (hx : pos x) (hy : pos y) (h : Tip D i x)
    (hn : ¬Tip D (!i) (x+y)) : F D i x + F D i y ≤ size (x+y) + F D i (x+y) := by
  have hw := sum_pos D hx hy
  by_cases k : Tip D i y
  · apply le_trans _ (face_allowance D (tip_join D h k) hw)
    rw [tipValue D h,tipValue D k,Prod.fst_add,mul_add]
  by_cases g : Face D i (x+y)
  · obtain ⟨j,hj,_⟩ := tip_support D h
    apply le_trans _ (face_allowance D g hw)
    apply le_trans _ (face_T D g j).2
    rw [(T_add D),hj]
    exact add_le_add le_rfl (barrier D hy k j)
  by_cases u : Face D (!i) (x+y)
  · have v := edgeValue D u hn
    rw [swap D i hw] at v
    linarith only [opposite_sum D hy h u,v]
  rw [generic D g u]
  exact clipped_sum D hx hy h k

private theorem ordinary_allowance (hx : pos x) (hn : ¬Tip D (!i) x) :
    (r D)*x.1 ≤ size x + F D i x := by
  have ht := pos_time D hx
  have h := swap D i hx
  by_cases k : Face D (!i) x
  · have bound := ordinary D hx hn
    linarith only [bound,h,face_size D k,mul_le_mul_of_nonneg_right D.n_range.le ht,ht,
      mul_le_mul_of_nonneg_right (r_range D).2 ht]
  by_cases g : Face D i x
  · unfold size
    linarith only [ht,mul_le_mul_of_nonneg_right (r_range D).2 ht,norm_nonneg x.2,face_nonneg D hx g]
  have b := base_bound D hx (!i)
  rw [← generic D (i := !i) k (by rwa [Bool.not_not])] at b
  unfold size
  linarith only [b,h,ht,mul_le_mul_of_nonneg_right (r_range D).2 ht,norm_nonneg x.2]

theorem oneSide (i : Bool) (hx : pos x) (hy : pos y) :
    F D i x + F D i y ≤ size (x+y) + F D i (x+y) := by
  have hw := sum_pos D hx hy
  by_cases nx : x = 0
  · subst x
    rw [zero_add,(F_zero D),zero_add]
    exact le_add_of_nonneg_left (size_nonneg_of_pos D hy)
  by_cases ny : y = 0
  · subst y
    rw [add_zero,(F_zero D),add_zero]
    exact le_add_of_nonneg_left (size_nonneg_of_pos D hx)
  by_cases hn : Tip D (!i) (x+y)
  · obtain ⟨a,b⟩ := tip_split D hx hy nx ny hn
    have v : F D i x + F D i y = F D i (x+y) := by
      have e : F D (!i) x + F D (!i) y = F D (!i) (x+y) := by
        rw [tipValue D a,tipValue D b,tipValue D hn,Prod.fst_add,mul_add]
      rw [swap D i hx,swap D i hy,swap D i hw] at e
      linarith only [e]
    rw [v]
    exact le_add_of_nonneg_left (size_nonneg_of_pos D hw)
  by_cases h : Tip D i x
  · exact mixed_sum D hx hy h hn
  by_cases k : Tip D i y
  · rw [add_comm x y,add_comm (F D i x)]
    exact mixed_sum D hy hx k (by rwa [add_comm y x])
  apply le_trans _ (ordinary_allowance D hw hn)
  rw [Prod.fst_add,mul_add]
  exact add_le_add (ordinary D hx h) (ordinary D hy k)

theorem defect (hx : pos x) (hy : pos y) :
    |F D true (x+y) - F D true x - F D true y| ≤ size (x+y) := by
  have upper := oneSide D true hx hy
  have m := oneSide D (!true) hx hy
  rw [swap D true hx,swap D true hy,swap D true (sum_pos D hx hy)] at m
  exact abs_le.mpr ⟨by linarith only [upper],by linarith only [m]⟩
end ConeStability.SimplexFamily
