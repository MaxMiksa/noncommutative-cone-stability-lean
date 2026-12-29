import NoncommutativeConeStability.ChordsData

noncomputable section
namespace ConeStability.FiveRays.Bloch.Chords
set_option maxHeartbeats 1200000

structure Small (h : ℝ) : Prop where
  pos : 0 < h
  top : h ≤ 0.001

structure Face (h : ℝ) (i : Bool) (x : H) : Prop where
  pos : 0 < T x
  axis : X (!i) x = 0
  side : |X i x| ≤ (s+h)*T x
  lo : (q-h)*T x ≤ Z x
  hi : Z x ≤ (q+h)*T x
  flat : i = true → Z x = q*T x
  away : i = false → Z x = q*T x → X i x ≠ 0

structure Tip (h : ℝ) (i : Bool) (x : H) : Prop extends Face h i x where
  pure : R x = T x
  far : (s-h)*T x ≤ |X i x|
  back : i = false → (Z x = q*T x ↔ X i x < 0)

variable {h : ℝ} {i : Bool} {x y : H}

theorem Face.disjoint (f : Face h i x) (g : Face h (!i) x) : False := by
  cases i
  · exact f.away rfl (g.flat rfl) g.axis
  · exact g.away rfl (f.flat rfl) f.axis

theorem Tip.nonzero (f : Tip h i x) (d : Small h) : X i x ≠ 0 :=
  abs_pos.mp ((mul_pos (by linarith [sb.1,d.top] : 0 < s-h) f.pos).trans_le f.far)

theorem Tip.join (d : Small h) (f : Tip h i x) (g : Tip h i y) : Face h i (x+y) := by
  constructor
  · rw [map_add]; exact add_pos f.pos g.pos
  · rw [map_add,f.axis,g.axis,add_zero]
  · rw [map_add,map_add,mul_add]
    exact (abs_add_le _ _).trans (add_le_add f.side g.side)
  · rw [map_add,map_add,mul_add]; exact add_le_add f.lo g.lo
  · rw [map_add,map_add,mul_add]; exact add_le_add f.hi g.hi
  · intro j; rw [map_add,map_add,mul_add,f.flat j,g.flat j]
  · intro j he hz
    rw [map_add,map_add,mul_add] at he
    rw [map_add] at hz
    rcases lt_or_gt_of_ne (f.nonzero d) with k|k
    · have e := (f.back j).mpr k
      have l := (g.back j).mp (by linarith)
      linarith
    · have e := (g.back j).mpr (by linarith)
      have l := (f.back j).mp (by linarith)
      linarith

theorem Face.mul (f : Face h i x) {a : ℝ} (ha : 0 < a) : Face h i (a • x) := by
  constructor <;> simp only [map_smul,smul_eq_mul,abs_mul,abs_of_pos ha]
  · exact mul_pos ha f.pos
  · rw [f.axis,mul_zero]
  · rw [mul_left_comm (s+h)]; exact mul_le_mul_of_nonneg_left f.side ha.le
  · rw [mul_left_comm (q-h)]; exact mul_le_mul_of_nonneg_left f.lo ha.le
  · rw [mul_left_comm (q+h)]; exact mul_le_mul_of_nonneg_left f.hi ha.le
  · intro j; rw [f.flat j,mul_left_comm]
  · intro j he
    rw [mul_left_comm q] at he
    exact mul_ne_zero ha.ne' (f.away j (mul_left_cancel₀ ha.ne' he))

theorem Tip.mul (f : Tip h i x) {a : ℝ} (ha : 0 < a) : Tip h i (a • x) := by
  refine ⟨f.toFace.mul ha,?_,?_,?_⟩
  · simp only [R,norm_smul,Real.norm_of_nonneg ha.le,map_smul,smul_eq_mul]
    have e := f.pure
    unfold R at e
    linarith only [congrArg (fun t => a*t) e]
  · simp only [map_smul,smul_eq_mul,abs_mul,abs_of_pos ha]
    rw [mul_left_comm (s-h)]
    exact mul_le_mul_of_nonneg_left f.far ha.le
  · intro j
    simp only [map_smul,smul_eq_mul]
    rw [mul_left_comm q,mul_right_inj' ha.ne']
    have k : a*X i x < 0 ↔ X i x < 0 := by
      constructor
      · intro hlt
        by_contra! he
        exact not_lt_of_ge (mul_nonneg ha.le he) hlt
      · exact mul_neg_of_pos_of_neg ha
    rw [k]
    exact f.back j

theorem dep (hx : cone x) (hy : cone y) (hp : R (x+y) = T (x+y)) :
    T (x+y) • x = T x • (x+y) := by
  have hr (w) (hw : cone w) : B w w ≤ T w ^2 := by
    rw [radius hw]
    exact pow_le_pow_left₀ (rn hw) (rt hw) 2
  have eq : B (x+y) (x+y) = T (x+y)^2 := (radius (cone_add hx hy)).trans (congrArg (· ^ 2) hp)
  have dot (w) (hw : cone w) : B w (x+y) ≤ T w*T (x+y) := by
    have k := cauchy w (x+y)
    rw [eq] at k
    nlinarith only [k,mul_le_mul_of_nonneg_right (hr w hw) (sq_nonneg (T (x+y))),
      mul_nonneg (tn hw) (tn (cone_add hx hy))]
  have k := dot x hx
  have l := dot y hy
  have e : B x (x+y) = T x*T (x+y) := by
    have h1 : B x (x+y)+B y (x+y) = (T x+T y)*T (x+y) := by
      rw [← map_add T,← pow_two,← eq,map_add B]
      rfl
    linarith
  apply sub_eq_zero.mp
  apply faithful
  · rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring
  · have nn := nonnegative (T (x+y) • x - T x • (x+y))
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at nn ⊢
    rw [symmetric (x+y) x,e,eq] at nn ⊢
    linarith only [nn,mul_le_mul_of_nonneg_left (hr x hx) (sq_nonneg (T (x+y)))]

theorem Tip.part (f : Tip h i (x+y)) (hx : cone x) (hy : cone y) (hn : x ≠ 0) :
    Tip h i x := by
  have k := (f.mul (tp hx hn))
  rw [← dep hx hy f.pure] at k
  simpa only [inv_smul_smul₀ f.pos.ne'] using k.mul (inv_pos.mpr f.pos)

end ConeStability.FiveRays.Bloch.Chords
