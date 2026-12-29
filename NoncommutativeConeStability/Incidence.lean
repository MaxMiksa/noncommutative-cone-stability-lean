import NoncommutativeConeStability.Base
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ConeStability.Incidence
open Finset

variable {α I : Type} [Fintype α] [Fintype I]

/-- A coordinate lists precisely the blocks containing it. -/
def Meets (D : α → Finset I) (r : ℕ) : Prop :=
  ∀ S : Finset I, S.card ≤ r → ∃ a, S ⊆ D a

omit [Fintype α] [Fintype I] in
theorem Meets.down {D : α → Finset I} {r n : ℕ} (h : Meets D r) (hn : n ≤ r) :
    Meets D n := fun S hS => h S (hS.trans hn)

def level (D : α → Finset I) (n : ℕ) (x : α → ℝ) : ℝ :=
  sSup {t : ℝ | ∃ S : Finset I, S.card ≤ n ∧ ∀ a, S ⊆ D a → t ≤ x a}

variable {D : α → Finset I} {n m : ℕ} {x y : α → ℝ}

theorem coord (x : α → ℝ) (a : α) : x a ≤ ‖x‖ :=
  (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x a)

theorem normMono (hx : 0 ≤ x) (h : x ≤ y) : ‖x‖ ≤ ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr
  intro a
  rw [Real.norm_of_nonneg (hx a)]
  exact (h a).trans (coord y a)

omit [Fintype I] in
theorem below (h : Meets D n) {t : ℝ} (S : Finset I) (hs : S.card ≤ n)
    (ht : ∀ a, S ⊆ D a → t ≤ x a) : t ≤ level D n x := by
  refine le_csSup ⟨‖x‖, ?_⟩ ⟨S,hs,ht⟩
  rintro _ ⟨T,hT,u⟩
  obtain ⟨a,ha⟩ := h T hT
  exact (u a ha).trans (coord x a)

theorem attained (h : Meets D n) (x : α → ℝ) :
    ∃ S : Finset I, S.card ≤ n ∧ ∀ a, S ⊆ D a → level D n x ≤ x a := by
  classical
  let T := {S : Finset I // S.card ≤ n}
  haveI : Nonempty T := ⟨⟨∅,by simp⟩⟩
  have low (S : T) : ∃ a, S.val ⊆ D a ∧ ∀ b, S.val ⊆ D b → x a ≤ x b := by
    obtain ⟨b,hb⟩ := h S.val S.property
    obtain ⟨a,ha,hm⟩ := exists_min_image (univ.filter fun i => S.val ⊆ D i) x
      ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    exact ⟨a,(mem_filter.mp ha).2,fun i hi => hm i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
  let f := fun S => Classical.choose (low S)
  have hf := fun S => Classical.choose_spec (low S)
  obtain ⟨S,_,hs⟩ := exists_max_image univ (fun U => x (f U)) univ_nonempty
  refine ⟨S.val,S.property,fun a ha => le_trans ?_ ((hf S).2 a ha)⟩
  apply csSup_le
  · exact ⟨x (f S),S.val,S.property,(hf S).2⟩
  rintro _ ⟨U,hU,hu⟩
  let V : T := ⟨U,hU⟩
  exact (hu (f V) (hf V).1).trans (hs V (mem_univ _))

theorem basic (h : Meets D n) (hx : 0 ≤ x) :
    0 ≤ level D n x ∧ level D n x ≤ ‖x‖ := by
  obtain ⟨S,hs,u⟩ := attained h x
  obtain ⟨a,ha⟩ := h S hs
  exact ⟨below h ∅ (by simp) (fun i _ => hx i),(u a ha).trans (coord x a)⟩

theorem levelMono (h : Meets D m) (hn : n ≤ m) (hxy : x ≤ y) :
    level D n x ≤ level D m y := by
  obtain ⟨S,hs,u⟩ := attained (h.down hn) x
  exact below h S (hs.trans hn) fun a ha => (u a ha).trans (hxy a)

theorem levelAdd (h : Meets D (n+n)) (x y : α → ℝ) :
    level D n x + level D n y ≤ level D (n+n) (x+y) := by
  classical
  have hn := h.down (Nat.le_add_right n n)
  obtain ⟨S,hs,u⟩ := attained hn x
  obtain ⟨T,ht,v⟩ := attained hn y
  apply below h (S ∪ T) ((card_union_le ..).trans (Nat.add_le_add hs ht))
  intro a ha
  exact add_le_add (u a (union_subset_iff.mp ha).1) (v a (union_subset_iff.mp ha).2)

theorem levelLip (h : Meets D n) (x y : α → ℝ) :
    level D n (x+y) ≤ level D n x + ‖y‖ := by
  obtain ⟨S,hs,u⟩ := attained h (x+y)
  apply sub_le_iff_le_add.mp
  apply below h S hs
  intro a ha
  exact sub_le_iff_le_add.mpr ((u a ha).trans (add_le_add le_rfl (coord y a)))

theorem levelSmul (h : Meets D n) (x : α → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    level D n (t • x) = t * level D n x := by
  rcases ht.eq_or_lt with rfl|ht
  · simp only [zero_smul,zero_mul]
    have h0 := basic h (show (0 : α → ℝ) ≤ 0 from le_rfl)
    exact le_antisymm (by simpa using h0.2) h0.1
  apply le_antisymm
  · obtain ⟨S,hs,u⟩ := attained h (t • x)
    apply (div_le_iff₀' ht).mp
    exact below h S hs fun a ha => (div_le_iff₀' ht).mpr (u a ha)
  · obtain ⟨S,hs,u⟩ := attained h x
    exact below h S hs fun a ha => mul_le_mul_of_nonneg_left (u a ha) ht.le

def peak (D : α → Finset I) (b : ℝ) (x : α → ℝ) :=
  max (b * ‖x‖) (2 * level D 1 x)

theorem peakSmul (h : Meets D 1) (b : ℝ) (x : α → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    peak D b (t • x) = t * peak D b x := by
  unfold peak
  rw [norm_smul,Real.norm_of_nonneg ht,levelSmul h x ht,mul_max_of_nonneg _ _ ht,
    mul_left_comm b t,mul_left_comm (2 : ℝ) t]

theorem peakDown (h : Meets D 2) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    peak D b x + peak D b y ≤ peak D b (x+y) + ‖x+y‖ := by
  have h1 := h.down (show 1 ≤ 2 by decide)
  have nx := normMono (y := x+y) hx (fun a => le_add_of_nonneg_right (hy a) : x ≤ x+y)
  have ny := normMono (y := x+y) hy (fun a => le_add_of_nonneg_left (hx a) : y ≤ x+y)
  have ux := levelMono (y := x+y) h1 le_rfl (fun a => le_add_of_nonneg_right (hy a) : x ≤ x+y)
  have uy := levelMono (y := x+y) h1 le_rfl (fun a => le_add_of_nonneg_left (hx a) : y ≤ x+y)
  have u := (levelAdd (n := 1) h x y).trans (basic h (x := x+y) (fun a => add_nonneg (hx a) (hy a))).2
  have bx := mul_le_mul_of_nonneg_left nx hb
  have by' := mul_le_mul_of_nonneg_left ny hb
  have bw := mul_le_mul_of_nonneg_right hb' (norm_nonneg (x+y))
  unfold peak
  have w := le_max_left (b * ‖x+y‖) (2 * level D 1 (x+y))
  have v := le_max_right (b * ‖x+y‖) (2 * level D 1 (x+y))
  rcases max_choice (b * ‖x‖) (2 * level D 1 x) with e|e <;>
    rcases max_choice (b * ‖y‖) (2 * level D 1 y) with f|f <;> rw [e,f] <;> linarith

theorem pairDefect (h : Meets D 2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |peak D (2/3) (x+y) - peak D (2/3) x - peak D (2/3) y| ≤ 1 * ‖x+y‖ := by
  have h1 := h.down (show 1 ≤ 2 by decide)
  have v := levelLip h1 y x
  rw [add_comm y x] at v
  have u := levelLip h1 x y
  have w := (basic h1 (x := x+y) (fun a => add_nonneg (hx a) (hy a))).2
  apply abs_le.mpr
  constructor
  · linarith [peakDown h (b := 2/3) (by norm_num) (by norm_num) hx hy]
  unfold peak
  have a := le_max_left (2/3 * ‖x‖) (2 * level D 1 x)
  have b := le_max_right (2/3 * ‖x‖) (2 * level D 1 x)
  have c := le_max_left (2/3 * ‖y‖) (2 * level D 1 y)
  have d := le_max_right (2/3 * ‖y‖) (2 * level D 1 y)
  rcases max_choice (2/3 * ‖x+y‖) (2 * level D 1 (x+y)) with e|e <;>
    rw [e] <;> linarith [norm_nonneg x,norm_nonneg y,norm_nonneg (x+y)]

end ConeStability.Incidence
