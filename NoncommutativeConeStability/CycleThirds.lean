import NoncommutativeConeStability.CyclePlan

noncomputable section
namespace ConeStability.Diagonal.Cycle

variable {a d u v w : V}

def Mild (a d u : V) := ∀ i, a i+2/3*d i-u i ≤ 1.14

theorem thirds (h : Frame a d u v w) (ha : ‖a‖ ≤ 0.08) {r s t : ℝ}
    (hr : 0.08 ≤ r) (hs : 1.054 ≤ s) (ht : 1 ≤ t)
    (f : ∀ i, a i+d i/3-w i ≤ r) (g : ∀ i, u i-d i/3 ≤ r)
    (j : ∀ i, a i+2/3*d i-w i ≤ s) (k : ∀ i, a i+2/3*d i-u i ≤ t)
    (cost : r+2*s+2*t+2*1.334 ≤ 7.973) : Plan a d u v w := by
  let b := (1/3 : ℝ) • d
  have bn : ‖b‖ ≤ 1 := by
    unfold b
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/3)]
    linarith only [h.rows,norm_nonneg a]
  have eq (i) : a i+d i = u i+v i+w i := congrFun h.balance i
  have e (i) : b i = d i/3 := by change 1/3*d i = _; ring
  have cap (i) : 2/3*d i-v i ≤ 1.334 := by
    have l : 0 ≤ a i := h.left i
    have m : 0 ≤ v i := h.second i
    linarith only [eq i,l,m,(coord _ i).trans h.one,(coord _ i).trans h.three]
  refine Plan.long (i := 0) (j := u) (k := v) (l := w)
    (x := 1/3) (y := 1/3) (z := 1/3) (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ cost
  · change Stage a b b 0 v w r
    refine ⟨r,ha.trans hr,by rw [norm_zero]; linarith,?_,?_,Or.inr ⟨rfl,le_rfl⟩⟩
    · intro i
      rw [e]; exact f i
    · intro i
      linarith only [eq i,e i,g i]
  · change Stage b b a u w 0 (2*s)
    refine ⟨s,bn.trans (by linarith),h.one.trans (by linarith),?_,?_,Or.inl le_rfl⟩
    · intro i
      rw [Pi.zero_apply]
      linarith only [e i,coord d i,coord a i,h.rows,ha,hs]
    · intro i
      rw [Pi.zero_apply]
      linarith only [e i,j i]
  · change Stage b a b v 0 u (2*t)
    refine ⟨t,bn.trans ht,h.two.trans ht,?_,?_,Or.inl le_rfl⟩
    · intro i
      have z : 0 ≤ a i := h.left i
      linarith only [z,e i,k i]
    · intro i
      rw [Pi.zero_apply]
      linarith only [e i,k i]
  · change Stage b b b w u v (2*1.334)
    refine ⟨1.334,bn.trans (by norm_num),h.three.trans (by norm_num),?_,?_,Or.inl le_rfl⟩
    · intro i
      linarith only [e i,cap i]
    · intro i
      have z : 0 ≤ a i := h.left i
      linarith only [e i,eq i,z,(coord _ i).trans h.three]

theorem twoMild (h : Frame a d u v w) (ha : ‖a‖ ≤ 0.08)
    (hu : Mild a d u) (hw : Mild a d w) : Plan a d u v w := by
  apply thirds h ha (r := 0.72) (s := 1.14) (t := 1.14)
    (by norm_num) (by norm_num) (by norm_num) _ _ hw hu (by norm_num)
  · intro i
    have eq : a i+d i = u i+v i+w i := congrFun h.balance i
    have z : 0 ≤ w i := h.third i
    linarith only [eq,z,(coord _ i).trans ha,(coord _ i).trans h.one,(coord _ i).trans h.two]
  · intro i
    have eq : a i+d i = u i+v i+w i := congrFun h.balance i
    have z : 0 ≤ w i := h.third i
    have y : 0 ≤ v i := h.second i
    linarith only [eq,z,y,(coord _ i).trans ha,(coord _ i).trans h.one]

end ConeStability.Diagonal.Cycle
