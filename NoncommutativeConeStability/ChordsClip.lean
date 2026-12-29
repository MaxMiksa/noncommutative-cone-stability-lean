import NoncommutativeConeStability.ChordsData

noncomputable section
namespace ConeStability.FiveRays.Bloch.Chords
set_option maxHeartbeats 1200000

def L (i : Bool) (x : H) := A*|X i x| + b*Z x - R x
def M (i : Bool) (x : H) := T x - A*|X i x| + b*Z x
def P (l u a : ℝ) := min u (max l a)
def base (i : Bool) (x : H) :=
  P (-M (!i) x) (M i x) (P (L i x) (-L (!i) x) 0)

theorem intervals {x} (hx : cone x) (i : Bool) :
    L i x ≤ -L (!i) x ∧ -M (!i) x ≤ M i x := by
  have h := support hx i (A/2) (A/2) b (by linarith [unit])
  have k := support hx i (A/2) (A/2) (-b) (by linarith [unit])
  unfold L M
  constructor <;> linarith [rt hx]

theorem rough {x} (hx : cone x) (i : Bool) :
    L i x ≤ 0.3*T x ∧ -M i x ≤ 0.3*T x := by
  have he : (A*10/13)^2+0^2+(b*10/13)^2 ≤ 1 := by
    nlinarith [ab.1,ab.2,bb.1,bb.2]
  have h := support hx i (A*10/13) 0 (b*10/13) he
  have k := support hx i (A*10/13) 0 (-b*10/13) (by linarith only [he])
  unfold L M
  constructor <;> linarith [rt hx]

theorem P_neg {l u : ℝ} (h : l ≤ u) (a : ℝ) : -P l u a = P (-u) (-l) (-a) := by
  unfold P
  rcases le_total a l with k|k
  · rw [max_eq_left k,min_eq_right h,max_eq_right (neg_le_neg (k.trans h)),min_eq_left (neg_le_neg k)]
  rw [max_eq_right k]
  rcases le_total a u with j|j
  · rw [min_eq_right j,max_eq_right (neg_le_neg j),min_eq_right (neg_le_neg k)]
  rw [min_eq_left j,max_eq_left (neg_le_neg j),min_eq_right (neg_le_neg h)]

theorem base_flip {x} (hx : cone x) (i : Bool) : -base i x = base (!i) x := by
  unfold base
  rw [P_neg (intervals hx i).2,P_neg (intervals hx i).1]
  simp

theorem base_upper (i : Bool) (x : H) : base i x ≤ M i x := min_le_left _ _
theorem base_alt (i : Bool) (x : H) :
    base i x ≤ 0 ∨ base i x ≤ L i x ∨ base i x ≤ -M (!i) x := by
  have h : base i x ≤ max (-M (!i) x) (max (L i x) 0) :=
    (min_le_right _ _).trans (max_le_max le_rfl (min_le_right _ _))
  rcases le_max_iff.mp h with h|h
  · exact .inr (.inr h)
  rcases le_max_iff.mp h with h|h
  · exact .inr (.inl h)
  exact .inl h

theorem base_lower {x} (hx : cone x) (i : Bool) :
    L i x ≤ base i x ∨ M i x = base i x := by
  by_cases h : L i x ≤ M i x
  · exact .inl (le_min h (le_max_of_le_right (le_min (intervals hx i).1 (le_max_left _ _))))
  · exact .inr (min_eq_left ((le_of_not_ge h).trans
      (le_max_of_le_right (le_min (intervals hx i).1 (le_max_left _ _))))).symm

theorem base_bound {x} (hx : cone x) (i : Bool) : base i x ≤ 0.3*T x := by
  rcases base_alt i x with h|h|h
  · linarith [tn hx]
  · exact h.trans (rough hx i).1
  · exact h.trans (rough hx (!i)).2

theorem p_scale {a : ℝ} (ha : 0 ≤ a) (l u t : ℝ) :
    P (a*l) (a*u) (a*t) = a*P l u t := by
  unfold P
  rw [mul_min_of_nonneg _ _ ha,mul_max_of_nonneg _ _ ha]

theorem base_scale {a : ℝ} (ha : 0 ≤ a) (i : Bool) (x : H) :
    base i (a • x) = a*base i x := by
  have hl (j) : L j (a • x) = a*L j x := by
    simp only [L,R,map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg ha,abs_mul,
      abs_of_nonneg ha]
    ring
  have hm (j) : M j (a • x) = a*M j x := by
    simp only [M,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg ha]
    ring
  unfold base
  rw [hl,hl,hm,hm,← mul_neg,← mul_neg,← p_scale ha,← p_scale ha,mul_zero]

end ConeStability.FiveRays.Bloch.Chords
