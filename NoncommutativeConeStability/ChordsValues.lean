import NoncommutativeConeStability.ChordsFaces
import NoncommutativeConeStability.ChordsClip

noncomputable section
namespace ConeStability.FiveRays.Bloch.Chords
set_option maxHeartbeats 1200000
open Classical

def val (h : ℝ) (i : Bool) (x : H) :=
  if Tip h i x then 2*c*T x else 2*c*T x - 2*‖x‖
def F (h : ℝ) (i : Bool) (x : H) :=
  if Face h i x then val h i x else if Face h (!i) x then -val h (!i) x else base i x

variable {h : ℝ} {i : Bool} {x y : H}

theorem swap (h : ℝ) (i : Bool) (hx : cone x) : F h (!i) x = -F h i x := by
  unfold F
  rw [Bool.not_not]
  by_cases f : Face h i x
  · rw [if_neg (f.disjoint),if_pos f,if_pos f]
  rw [if_neg f,if_neg f]
  split
  · simp
  · exact (base_flip hx i).symm

theorem tipValue (f : Tip h i x) : F h i x = 2*c*T x := by
  rw [F,if_pos f.toFace,val,if_pos f]

theorem faceValue (f : Face h i x) (n : ¬Tip h i x) :
    F h i x = 2*c*T x - 2*‖x‖ := by rw [F,if_pos f,val,if_neg n]

theorem otherValue (f : Face h (!i) x) (n : ¬Tip h (!i) x) (hx : cone x) :
    F h i x = 2*‖x‖ - 2*c*T x := by linarith only [swap h i hx,faceValue f n]

theorem generic (f : ¬Face h i x) (g : ¬Face h (!i) x) : F h i x = base i x := by
  rw [F,if_neg f,if_neg g]

theorem homogeneous (h : ℝ) (i : Bool) {a : ℝ} (ha : 0 ≤ a) (x : H) :
    F h i (a • x) = a*F h i x := by
  rcases ha.eq_or_lt with k|k
  · subst a
    have n (j) : ¬Face h j (0:H) := fun f => by simpa using f.pos
    rw [zero_smul,generic (n i) (n (!i)),zero_mul]
    simp [base,P,M,L,R]
  have ft (j) : Face h j (a • x) ↔ Face h j x :=
    ⟨fun f => by simpa only [inv_smul_smul₀ k.ne'] using f.mul (inv_pos.mpr k),
      fun f => f.mul k⟩
  have tt (j) : Tip h j (a • x) ↔ Tip h j x :=
    ⟨fun f => by simpa only [inv_smul_smul₀ k.ne'] using f.mul (inv_pos.mpr k),
      fun f => f.mul k⟩
  have vt (j) : val h j (a • x) = a*val h j x := by
    simp only [val,tt,map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg ha]
    split <;> ring
  simp only [F,ft,vt,base_scale ha,mul_ite,mul_neg]

theorem Face.norm (f : Face h i x) (hx : cone x) :
    (1+q-h)*T x ≤ 2*‖x‖ := by
  have k := (le_abs_self (Z x)).trans (height hx)
  unfold R at k
  linarith only [k,f.lo]

theorem Face.cost (d : Small h) (f : Face h i x) (hx : cone x) :
    0 ≤ 2*c*T x - 2*‖x‖ ∧ 2*c*T x - 2*‖x‖ ≤ 0.502*T x := by
  constructor
  · have k : ‖x‖ ≤ T x := (range hx).1
    nlinarith only [k,mul_le_mul_of_nonneg_right cb.1.le f.pos.le]
  · have k : 2*c-(1+q-h) ≤ 0.502 := by linarith [ce,d.top]
    linarith only [mul_le_mul_of_nonneg_right k f.pos.le,f.norm hx]

theorem ordinary (d : Small h) (hx : cone x) (n : ¬Tip h i x) :
    F h i x ≤ 0.502*T x := by
  by_cases f : Face h i x
  · rw [faceValue f n]; exact (f.cost d hx).2
  by_cases g : Face h (!i) x
  · by_cases k : Tip h (!i) x
    · linarith only [swap h i hx,tipValue k,mul_le_mul_of_nonneg_right cb.1.le g.pos.le,g.pos]
    linarith only [otherValue g k hx,(g.cost d hx).1,g.pos]
  rw [generic f g]
  linarith only [base_bound hx i,tn hx]

theorem ap : 0 < A := by linarith [ab.1]
theorem bp : 0 < b := by linarith [bb.1]

theorem Face.barrier (d : Small h) (f : Face h i x) (j : Bool) :
    0.502*T x ≤ M j x := by
  have k : |X j x| ≤ (s+h)*T x := by
    by_cases e : j = i
    · exact e.symm ▸ f.side
    have ee : j = !i := by cases j <;> cases i <;> simp_all
    rw [ee,f.axis,abs_zero]
    exact (abs_nonneg _).trans f.side
  have m : 0.502 ≤ 1-A*(s+h)+b*(q-h) := by
    nlinarith only [mul_le_mul ab.2.le (show s+h ≤ 0.697 by linarith [sb.2,d.top])
      (by linarith [sb.1,d.pos]) (by norm_num),
      mul_le_mul bb.1.le (show 0.717 ≤ q-h by linarith [qb.1,d.top]) (by norm_num) bp.le]
  unfold M
  linarith only [mul_le_mul_of_nonneg_right m f.pos.le,mul_le_mul_of_nonneg_left k ap.le,
    mul_le_mul_of_nonneg_left f.lo bp.le]

theorem barrier (d : Small h) (hx : cone x) (n : ¬Tip h i x) :
    F h i x ≤ M i x := by
  by_cases f : Face h i x
  · exact (ordinary d hx n).trans (f.barrier d i)
  by_cases g : Face h (!i) x
  · exact (ordinary d hx n).trans (g.barrier d i)
  rw [generic f g]
  exact base_upper i x

theorem Face.upper (d : Small h) (f : Face h i x) :
    T x+A*|X i x|+b*Z x ≤ (2*c+2*h)*T x := by
  have m : 1+A*(s+h)+b*(q+h) ≤ 2*c+2*h := by
    linarith only [contact,mul_le_mul_of_nonneg_right (show A+b ≤ 2 by linarith [ab.2,bb.2]) d.pos.le]
  linarith only [mul_le_mul_of_nonneg_right m f.pos.le,mul_le_mul_of_nonneg_left f.side ap.le,
    mul_le_mul_of_nonneg_left f.hi bp.le]

theorem Tip.sum (d : Small h) (f : Tip h i x) (hy : cone y) (n : ¬Tip h i y) :
    F h i x + F h i y ≤ T (x+y)+A*|X i (x+y)|+b*Z (x+y)+2*h*T x := by
  have m : 2*c-2*h ≤ 1+A*(s-h)+b*(q-h) := by
    linarith only [contact,mul_le_mul_of_nonneg_right (show A+b ≤ 2 by linarith [ab.2,bb.2]) d.pos.le]
  have k := barrier d hy n
  unfold M at k
  have j : |X i x| ≤ |X i (x+y)|+|X i y| := by
    simpa only [map_add,add_sub_cancel_right] using abs_sub (X i (x+y)) (X i y)
  rw [tipValue f,map_add T,map_add Z]
  linarith only [k,mul_le_mul_of_nonneg_left j ap.le,mul_le_mul_of_nonneg_right m f.pos.le,
    mul_le_mul_of_nonneg_left f.far ap.le,mul_le_mul_of_nonneg_left f.lo bp.le]

end ConeStability.FiveRays.Bloch.Chords
