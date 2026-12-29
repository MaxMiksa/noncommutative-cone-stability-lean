import NoncommutativeConeStability.CycleCosts

noncomputable section
namespace ConeStability.Diagonal.Cycle

variable {F : V → ℝ} {δ : ℝ} {a b c d u v w z : V}

private def reserve (a c d u w z : V) : V :=
  fun i => max 0 (max (d i-z i) (max (d i+c i-z i-w i) (u i-a i)))

private theorem reserveEq (a b c d u v w z : ℝ) (eq : a+b+c+d = u+v+w+z) :
    a + max 0 (max (d-z) (max (d+c-z-w) (u-a))) =
    u + max 0 (max (a-u) (max (a+d-u-z) (v-b))) := by
  simp only [add_max,add_zero,add_sub_cancel]
  rw [show a+(d-z) = u+(a+d-u-z) by ring,
    show a+(d+c-z-w) = u+(v-b) by linarith]
  rw [max_comm _ u,max_left_comm _ u,max_left_comm _ u]

structure Stage (a c d u w z : V) (price : ℝ) : Prop where
  bound : ∃ r : ℝ, ‖a‖ ≤ r ∧ ‖u‖ ≤ r ∧
    (∀ i, a i+d i-z i ≤ r) ∧ (∀ i, a i+d i+c i-z i-w i ≤ r) ∧
    (2*r ≤ price ∨ (u = 0 ∧ r ≤ price))

private theorem charge (hd : 0 ≤ δ) (hf : F 0 = 0) (df : Defect F δ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (eq : a+b+c+d = u+v+w+z)
    {p : ℝ} (s : Stage a c d u w z p) :
    |F a + F (reserve a c d u w z) - F u - F (reserve b d a v z u)| ≤ δ*p := by
  obtain ⟨r,ar,ur,h,k,cost⟩ := s.bound
  have e : a+reserve a c d u w z = u+reserve b d a v z u := by
    funext i
    exact reserveEq _ _ _ _ _ _ _ _ (congrFun eq i)
  have nn : 0 ≤ reserve a c d u w z := fun _ => le_max_left _ _
  have hn : ‖a+reserve a c d u w z‖ ≤ r := by
    apply normCap ((norm_nonneg _).trans ar) (add_nonneg ha nn)
    intro i
    simp only [Pi.add_apply,reserve,add_max,add_zero,add_sub_cancel]
    exact max_le ((coord a i).trans ar) (max_le (by linarith only [h i])
      (max_le (by linarith only [k i]) ((coord u i).trans ur)))
  have f := df _ _ ha nn
  have g := df _ _ hu (show 0 ≤ reserve b d a v z u from fun _ => le_max_left _ _)
  rw [← e] at g
  rw [abs_le] at f g ⊢
  rcases cost with l|⟨l,m⟩
  · constructor <;> linarith only [f,g,mul_le_mul_of_nonneg_left hn hd,
      mul_le_mul_of_nonneg_left l hd]
  subst u
  rw [zero_add] at e
  rw [hf,← e]
  constructor <;> linarith only [f,mul_le_mul_of_nonneg_left (hn.trans m) hd]

theorem fourMerge (hd : 0 ≤ δ) (hf : F 0 = 0) (df : Defect F δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd' : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (eq : a+b+c+d = u+v+w+z)
    {p q r t : ℝ} (s : Stage a c d u w z p) (l : Stage b d a v z u q)
    (m : Stage c a b w u v r) (n : Stage d b c z v w t) :
    |F a+F b+F c+F d-(F u+F v+F w+F z)| ≤ δ*(p+q+r+t) := by
  have e : b+c+d+a = v+w+z+u := by
    rw [add_comm _ a,← add_assoc,← add_assoc,eq,add_comm _ u,← add_assoc,← add_assoc]
  have f : c+d+a+b = w+z+u+v := by
    rw [add_comm _ b,← add_assoc,← add_assoc,e,add_comm _ v,← add_assoc,← add_assoc]
  have g : d+a+b+c = z+u+v+w := by
    rw [add_comm _ c,← add_assoc,← add_assoc,f,add_comm _ w,← add_assoc,← add_assoc]
  have A := charge hd hf df ha hu eq s
  have B := charge hd hf df hb hv e l
  have C := charge hd hf df hc hw f m
  have D := charge hd hf df hd' hz g n
  rw [abs_le] at A B C D ⊢
  constructor <;> linarith only [A,B,C,D]

theorem splitMerge (hd : 0 ≤ δ) (hom : LinearRays F) (df : Defect F δ)
    (ha : 0 ≤ a) (hd' : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (eq : a+d = u+v+w) {t x y r s l : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (sum : t+x = 1)
    (ar : ‖a‖ ≤ r) (ur : ‖u‖ ≤ r) (hr : ∀ i, a i+x*d i-w i ≤ r)
    (bs : t*‖d‖ ≤ s) (vs : ‖v‖ ≤ s) (hs : ∀ i, a i+t*d i-u i ≤ s)
    (cl : x*‖d‖ ≤ l) (wl : ‖w‖ ≤ l) (hl : ∀ i, d i-v i ≤ l)
    (cost : 2*(r+s+l) ≤ y) :
    |F a+F d-(F u+F v+F w)| ≤ δ*y := by
  have hb : 0 ≤ t • d := fun i => mul_nonneg ht (hd' i)
  have hc : 0 ≤ x • d := fun i => mul_nonneg hx (hd' i)
  have e : a+t • d+x • d = u+v+w := by rw [add_assoc,← add_smul,sum,one_smul,eq]
  have b := merge hd df ha hb hc hu hv hw e ar ur hr
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]; exact bs) vs
    (by intro i; rw [add_comm]; exact hs i)
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx]; exact cl) wl
    (by intro i; change x*d i + t*d i - v i ≤ l
        rw [← add_mul,add_comm x,sum,one_mul]; exact hl i)
  rw [hom _ _ ht hd',hom _ _ hx hd',add_assoc (F a),← add_mul,sum,one_mul] at b
  exact b.trans (by linarith only [mul_le_mul_of_nonneg_left cost hd])

end ConeStability.Diagonal.Cycle
