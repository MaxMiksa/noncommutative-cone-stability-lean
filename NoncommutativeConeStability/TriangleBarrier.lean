import NoncommutativeConeStability.TriangleValues
import NoncommutativeConeStability.SpinGeometry

noncomputable section
namespace ConeStability.Spin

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

theorem ordinary (hx : pos x) (ht : ¬Tip i x) : F i x ≤ 0.333*x.1 := by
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

end ConeStability.Spin
