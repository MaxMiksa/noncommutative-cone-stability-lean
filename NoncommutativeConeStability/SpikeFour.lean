import NoncommutativeConeStability.Incidence
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

noncomputable section
namespace ConeStability.Spike
open Incidence
private abbrev Point := Fin 4 → ℝ

private def height (p : ℝ) (x : Point) : ℝ :=
  if x 2 = 0 ∧ x 3 = 0 then min (x 0) (x 1)
  else if 0 < x 2 ∧ 0 < x 3 then
    if x 1 = 0 then x 0 else 0
  else if 0 < x 1 ∧ x 1 ≤ p * x 0 then -x 0 else 0

private theorem scaleHeight (p t : ℝ) (x : Point) (ht : 0 ≤ t) :
    height p (t • x) = t * height p x := by
  rcases ht.eq_or_lt with e | h
  · subst t
    simp [height]
  simp only [height, Pi.smul_apply, smul_eq_mul, mul_eq_zero, h.ne', false_or,
    mul_pos_iff_of_pos_left h, show p * (t * x 0) = t * (p * x 0) by ring,
    mul_le_mul_left h, mul_ite, mul_zero, mul_neg, mul_min_of_nonneg _ _ ht]

private theorem rangeHeight (p : ℝ) {x : Point} (hx : 0 ≤ x) :
    -x 0 ≤ height p x ∧ height p x ≤ x 0 := by
  have a : 0 ≤ x 0 := hx 0
  have b : 0 ≤ x 1 := hx 1
  unfold height
  split_ifs <;> constructor <;> linarith [min_le_left (x 0) (x 1), le_min a b]

private theorem lowerHeight (p : ℝ) {x w : Point} (hx : 0 ≤ x) (hw : x ≤ w)
    (h : w 2 = 0 ∧ w 3 = 0 ∨ w 1 = 0) : 0 ≤ height p x := by
  have a : 0 ≤ x 0 := hx 0
  have b : 0 ≤ x 1 := hx 1
  have c : 0 ≤ x 2 := hx 2
  have d : 0 ≤ x 3 := hx 3
  unfold height
  split_ifs with e f g k
  · exact le_min a b
  · exact a
  · exact le_rfl
  · rcases h with h|h
    · exact (e ⟨by linarith [hw 2,h.1],by linarith [hw 3,h.2]⟩).elim
    · linarith [hw 1,k.1]
  · exact le_rfl

private theorem upperHeight (p : ℝ) {x w : Point} (hx : 0 ≤ x) (hw : x ≤ w)
    (h : ¬ (0 < w 2 ∧ 0 < w 3)) : height p x ≤ x 1 := by
  have a : 0 ≤ x 0 := hx 0
  have b : 0 ≤ x 1 := hx 1
  unfold height
  split_ifs with e f
  · exact min_le_right .. 
  · exact (h ⟨f.1.trans_le (hw 2),f.2.trans_le (hw 3)⟩).elim
  all_goals linarith

private theorem defectHeight {p : ℝ} (hp : 0 < p) (x y : Point)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |height p (x+y) - height p x - height p y| ≤ (1+p)*‖x+y‖ := by
  have u : x ≤ x+y := fun i => le_add_of_nonneg_right (hy i)
  have v : y ≤ x+y := fun i => le_add_of_nonneg_left (hx i)
  have a := rangeHeight p hx
  have b := rangeHeight p hy
  have hw : 0 ≤ x+y := fun i => add_nonneg (hx i) (hy i)
  have c := rangeHeight p hw
  have d := coord (x+y) 0
  have r := mul_nonneg hp.le (norm_nonneg (x+y))
  have lo (h : 0 < height p (x+y)) : 0 ≤ height p x ∧ 0 ≤ height p y := by
    suffices q : (x+y) 2 = 0 ∧ (x+y) 3 = 0 ∨ (x+y) 1 = 0 from
      ⟨lowerHeight p hx u q,lowerHeight p hy v q⟩
    unfold height at h
    split_ifs at h with e f g
    · exact .inl e
    · exact .inr g
    all_goals linarith [show 0 ≤ (x+y) 0 from hw 0]
  have hi (h : height p (x+y) < 0) : height p x + height p y ≤ p*‖x+y‖ := by
    unfold height at h
    split_ifs at h with e f g k
    · exact (not_le_of_gt h (le_min (hw 0) (hw 1))).elim
    · exact (not_le_of_gt h (hw 0)).elim
    · linarith
    · exact (add_le_add (upperHeight p hx u f) (upperHeight p hy v f)).trans
        (k.2.trans (mul_le_mul_of_nonneg_left d hp.le))
    · linarith
  simp only [Pi.add_apply] at c d
  apply abs_le.mpr
  constructor
  · rcases lt_or_ge (height p (x+y)) 0 with h|h
    · linarith [hi h]
    · linarith
  · rcases lt_or_ge 0 (height p (x+y)) with h|h
    · linarith [lo h]
    · linarith


theorem fourCone {K : ℝ} (hk : ConeBound (fun x : Fin 4 → ℝ => 0 ≤ x) K) : 1 ≤ K := by
  have test (p : ℝ) (hp : 0 < p) (hq : p < 1) : 1 ≤ K*(1+p) := by
    obtain ⟨l,hl⟩ := hk (height p) (1+p) (by linarith)
      (fun t x ht _ => scaleHeight p t x ht) (defectHeight hp)
    let u : Point := ![1,1,0,0]
    let v : Point := ![1,0,1/2,1/2]
    let y : Point := ![1,p,1-p,0]
    let z : Point := ![1,p,0,1-p]
    have rel : p • u + (1-p) • v = (1/2 : ℝ) • y + (1/2 : ℝ) • z := by
      funext i
      fin_cases i <;> norm_num [u,v,y,z] <;> ring
    have eq := congrArg l rel
    simp only [map_add,map_smul,smul_eq_mul] at eq
    have bound (x : Point) (a : x 0 = 1) (b : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
        |height p x - l x| ≤ K*(1+p) := by
      have n : ‖x‖ = 1 := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
          (a ▸ coord x 0)
        rw [Real.norm_of_nonneg (b i).1]
        exact (b i).2
      simpa only [n,mul_one] using hl x (fun i => (b i).1)
    have r := (abs_le.mp (bound u rfl (by intro i; fin_cases i <;> norm_num [u]))).2
    have s := (abs_le.mp (bound v rfl (by intro i; fin_cases i <;> norm_num [v]))).2
    have t := (abs_le.mp (bound y rfl (by
      intro i; fin_cases i <;> norm_num [y] <;> constructor <;> linarith))).1
    have w := (abs_le.mp (bound z rfl (by
      intro i; fin_cases i <;> norm_num [z] <;> constructor <;> linarith))).1
    have hu : height p u = 1 := by norm_num [height,show u 2 = 0 by rfl, show u 3 = 0 by rfl,u]
    have hv : height p v = 1 := by norm_num [height,show v 2 = 1/2 by rfl, show v 3 = 1/2 by rfl,v]
    have hy : height p y = -1 := by norm_num [height,show y 2 = 1-p by rfl, show y 3 = 0 by rfl,y,hp,(sub_pos.mpr hq).ne']
    have hz : height p z = -1 := by norm_num [height,show z 2 = 0 by rfl, show z 3 = 1-p by rfl,z,hp,(sub_pos.mpr hq).ne']
    rw [hu] at r
    rw [hv] at s
    rw [hy] at t
    rw [hz] at w
    linarith only [eq,t,w,mul_le_mul_of_nonneg_left r hp.le,
      mul_le_mul_of_nonneg_left s (sub_pos.mpr hq).le]
  by_contra! h
  have a := test (1/2) (by norm_num) (by norm_num)
  have b := test ((1-K)/2) (by linarith) (by linarith)
  nlinarith [sq_nonneg (1-K)]

end ConeStability.Spike
