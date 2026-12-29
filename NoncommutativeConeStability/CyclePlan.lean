import NoncommutativeConeStability.CycleLong

noncomputable section
namespace ConeStability.Diagonal.Cycle

variable {F : V → ℝ} {δ : ℝ} {a d u v w : V}

structure Frame (a d u v w : V) : Prop where
  left : 0 ≤ a
  right : 0 ≤ d
  first : 0 ≤ u
  second : 0 ≤ v
  third : 0 ≤ w
  balance : a+d = u+v+w
  rows : ‖a‖+‖d‖ ≤ 3
  one : ‖u‖ ≤ 1
  two : ‖v‖ ≤ 1
  three : ‖w‖ ≤ 1
  high : 2.988 < ‖a+d‖

theorem Near.frame (h : Near a d u v w) : Frame a d u v w :=
  ⟨h.left,h.right,h.first,h.second,h.third,h.balance,h.rows,h.one,h.two,h.three,h.high⟩

theorem Frame.flip (h : Frame a d u v w) : Frame d a u v w :=
  ⟨h.right,h.left,h.first,h.second,h.third,(add_comm _ _).trans h.balance,
    by rw [add_comm]; exact h.rows,h.one,h.two,h.three,by rw [add_comm]; exact h.high⟩

theorem Frame.rotate (h : Frame a d u v w) : Frame a d v w u :=
  ⟨h.left,h.right,h.second,h.third,h.first,by rw [h.balance,add_assoc,add_comm u],
    h.rows,h.two,h.three,h.one,h.high⟩

theorem Frame.swap (h : Frame a d u v w) : Frame a d v u w :=
  ⟨h.left,h.right,h.second,h.first,h.third,by rw [h.balance,add_comm u],
    h.rows,h.two,h.one,h.three,h.high⟩

def InsertZero (u v w i j k l : V) :=
  (i = 0 ∧ j = u ∧ k = v ∧ l = w) ∨ (i = u ∧ j = 0 ∧ k = v ∧ l = w) ∨
  (i = u ∧ j = v ∧ k = 0 ∧ l = w) ∨ (i = u ∧ j = v ∧ k = w ∧ l = 0)

inductive Plan : V → V → V → V → V → Prop where
  | flip {a d u v w} : Plan d a u v w → Plan a d u v w
  | rotate {a d u v w} : Plan a d v w u → Plan a d u v w
  | swap {a d u v w} : Plan a d v u w → Plan a d u v w
  | contained {a d u v w} : w ≤ a → Plan a d u v w
  | subtract {a d u v w : V} {p : ℝ} :
      p-0.032 ≤ ‖a‖ → (∀ i, 0 ≤ 20*a i-19*w i) →
      (∀ i, 20*a i-19*w i ≤ 19+5*p-0.825) → Plan a d u v w
  | regroup {a d u v w : V} {p q r : ℝ} :
      ‖a‖ ≤ p → 1 ≤ p → ‖d‖ ≤ q → 2 ≤ q → 1 ≤ r →
      (∀ i, d i-w i ≤ r) → 2*p+2*q+r ≤ 7.973 → Plan a d u v w
  | short {a d u v w : V} {t x r s l : ℝ} :
      0 ≤ t → 0 ≤ x → t+x = 1 →
      ‖a‖ ≤ r → 1 ≤ r → (∀ i, a i+x*d i-w i ≤ r) →
      t*‖d‖ ≤ s → 1 ≤ s → (∀ i, a i+t*d i-u i ≤ s) →
      x*‖d‖ ≤ l → 1 ≤ l → (∀ i, d i-v i ≤ l) →
      2*(r+s+l) ≤ 7.973 → Plan a d u v w
  | long {a d u v w i j k l : V} {x y z p q r t : ℝ} :
      InsertZero u v w i j k l → 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z = 1 →
      Stage a (y • d) (z • d) i k l p → Stage (x • d) (z • d) a j l i q →
      Stage (y • d) a (x • d) k i j r → Stage (z • d) (x • d) (y • d) l j k t →
      p+q+r+t ≤ 7.973 → Plan a d u v w

private theorem subtraction (hd : 0 ≤ δ) (hom : LinearRays F) (df : Defect F δ)
    (h : Frame a d u v w) {p : ℝ} (hp : p-0.032 ≤ ‖a‖)
    (lo : ∀ i, 0 ≤ 20*a i-19*w i) (hi : ∀ i, 20*a i-19*w i ≤ 19+5*p-0.825) :
    |F a+F d-(F u+F v+F w)| ≤ δ*7.973 := by
  have hw : (0.95 : ℝ) • w ≤ a := by
    intro i
    change 0.95*w i ≤ a i
    linarith only [lo i]
  have hr : ‖a-(0.95 : ℝ) • w‖ ≤ (19+5*p-0.825)/20 := by
    apply normCap _ (sub_nonneg.mpr hw)
    · intro i
      change a i-0.95*w i ≤ _
      linarith only [hi i]
    · linarith only [lo 0,hi 0]
  refine (deduct hd hom df h.left h.right h.first h.second h.third h.balance
    (by norm_num) (by norm_num) hw).trans (mul_le_mul_of_nonneg_left ?_ hd)
  linarith only [hp,h.rows,h.one,h.two,h.three,hr]

private theorem padded (hd : 0 ≤ δ) (hom : LinearRays F) (df : Defect F δ)
    (h : Frame a d u v w) {i j k l : V} {x y z p q r t : ℝ}
    (ins : InsertZero u v w i j k l) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (sum : x+y+z = 1)
    (s : Stage a (y • d) (z • d) i k l p) (b : Stage (x • d) (z • d) a j l i q)
    (c : Stage (y • d) a (x • d) k i j r) (e : Stage (z • d) (x • d) (y • d) l j k t)
    (cost : p+q+r+t ≤ 7.973) :
    |F a+F d-(F u+F v+F w)| ≤ δ*7.973 := by
  have hf : F 0 = 0 := by simpa using hom 0 0 le_rfl le_rfl
  have aux : 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 0 ≤ l ∧ i+j+k+l = u+v+w ∧
      F i+F j+F k+F l = F u+F v+F w := by
    rcases ins with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      simp [h.first,h.second,h.third,hf]
  obtain ⟨hi,hj,hk,hl,ev,ef⟩ := aux
  have eq : a+x • d+y • d+z • d = i+j+k+l := by
    rw [ev,← h.balance,add_assoc a,add_assoc a,← add_smul,← add_smul,sum,one_smul]
  have f := fourMerge hd hf df h.left (show 0 ≤ x • d from fun m => mul_nonneg hx (h.right m))
    (show 0 ≤ y • d from fun m => mul_nonneg hy (h.right m))
    (show 0 ≤ z • d from fun m => mul_nonneg hz (h.right m)) hi hj hk hl eq s b c e
  rw [ef,hom _ _ hx h.right,hom _ _ hy h.right,hom _ _ hz h.right,
    add_assoc (F a),add_assoc (F a),← add_mul,← add_mul,sum,one_mul] at f
  exact f.trans (mul_le_mul_of_nonneg_left cost hd)

theorem Plan.sound (hd : 0 ≤ δ) (hom : LinearRays F) (df : Defect F δ)
    (p : Plan a d u v w) (h : Frame a d u v w) :
    |F a+F d-(F u+F v+F w)| ≤ δ*7.973 := by
  induction p with
  | flip _ ih => rw [add_comm (F _) (F _)]; exact ih h.flip
  | rotate _ ih => rw [add_assoc (F _) (F _) (F _),add_comm (F _) (F _+F _)]; exact ih h.rotate
  | swap _ ih =>
    have f := ih h.swap
    exact (by convert f using 1; congr 2; ac_rfl)
  | contained e =>
    refine (Cycle.contained hd df h.left h.right h.first h.second h.third h.balance e).trans
      (mul_le_mul_of_nonneg_left ?_ hd)
    linarith only [h.one,h.two,h.rows]
  | subtract hp lo hi => exact subtraction hd hom df h hp lo hi
  | regroup pa pu qd qv rv rd cost =>
    exact (Cycle.regroup hd df h.left h.right h.first h.second h.third h.balance pa
      (h.one.trans pu) qd (by linarith only [qv,h.two,h.three]) (h.two.trans rv) rd).trans
        (mul_le_mul_of_nonneg_left cost hd)
  | short ht hx sum ar ur hr bs vs hs cl wl hl cost =>
    exact splitMerge hd hom df h.left h.right h.first h.second h.third h.balance ht hx sum
      ar (h.one.trans ur) hr bs (h.two.trans vs) hs cl (h.three.trans wl) hl cost
  | long ins hx hy hz sum s b c e cost => exact padded hd hom df h ins hx hy hz sum s b c e cost

theorem ofCover (cover : ∀ a d u v w, Near a d u v w → Plan a d u v w) :
    ConeBound (fun x : Fin 4 → ℝ => 0 ≤ x) (7997/6000) := by
  apply ofLocal
  intro F δ hd hom df a d u v w h
  exact (cover _ _ _ _ _ h).sound hd hom df h.frame

end ConeStability.Diagonal.Cycle
