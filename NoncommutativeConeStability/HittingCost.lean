import NoncommutativeConeStability.Hitting

noncomputable section
namespace ConeStability.Hitting
open Finset Incidence

variable {α I J : Type} [Fintype α] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [Nonempty I]

def support (D : α → Finset I) (i : I) := univ.filter fun a => i ∈ D a

def charge (B : α → Finset J) (w : α → ℝ) (x : α → ℝ) : Option J → ℝ
  | none => ∑ a, w a * x a
  | some j => ∑ a ∈ support B j, x a

def cost (B : α → Finset J) (w : α → ℝ) (δ : ℝ) (x : α → ℝ) :=
  δ * univ.inf' univ_nonempty (charge B w x)

variable {D : α → Finset I} {B : α → Finset J} {w : α → ℝ} {δ : ℝ}

theorem costLe (hd : 0 ≤ δ) (x : α → ℝ) (j : Option J) :
    cost B w δ x ≤ δ * charge B w x j :=
  mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ j)) hd

theorem costEq (B : α → Finset J) (w : α → ℝ) (δ : ℝ) (x : α → ℝ) :
    ∃ j, cost B w δ x = δ * charge B w x j := by
  obtain ⟨j,_,e⟩ := exists_mem_eq_inf' univ_nonempty (charge B w x)
  exact ⟨j,congrArg (δ * ·) e⟩

theorem costSmul (B : α → Finset J) (w : α → ℝ) (hd : 0 ≤ δ)
    (x : α → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    cost B w δ (t • x) = t * cost B w δ x := by
  have scale (j : Option J) : δ * charge B w (t • x) j = t * (δ * charge B w x j) := by
    rw [mul_left_comm t δ]
    cases j <;> simp only [charge,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm t]
  obtain ⟨j,e⟩ := costEq B w δ x
  obtain ⟨k,f⟩ := costEq B w δ (t • x)
  apply le_antisymm
  · rw [e,← scale]
    exact costLe hd _ _
  · rw [f,scale]
    exact mul_le_mul_of_nonneg_left (costLe hd _ _) ht

theorem costAdd (B : α → Finset J) (w : α → ℝ) (hd : 0 ≤ δ) (x y : α → ℝ) :
    cost B w δ x + cost B w δ y ≤ cost B w δ (x+y) := by
  obtain ⟨j,e⟩ := costEq B w δ (x+y)
  rw [e]
  refine (add_le_add (costLe hd x j) (costLe hd y j) :
    cost B w δ x + cost B w δ y ≤ _).trans ?_
  rw [← mul_add]
  cases j <;> simp [charge,mul_add,sum_add_distrib]

theorem costUpper (B : α → Finset J) (hd : 0 ≤ δ) (hw : ∀ a, 0 ≤ w a)
    (budget : δ * ∑ a, w a ≤ 1) (x : α → ℝ) : cost B w δ x ≤ ‖x‖ := by
  apply (costLe hd x none).trans
  calc
    _ ≤ δ * ∑ a, w a * ‖x‖ := mul_le_mul_of_nonneg_left
      (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (coord x a) (hw a)) hd
    _ ≤ ‖x‖ := by
      rw [← sum_mul,← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) budget

omit [DecidableEq I] in
theorem onLine (h : Meets D 1) (x : α → ℝ) :
    ∃ i, ∀ a, i ∈ D a → level D 1 x ≤ x a := by
  obtain ⟨S,hs,u⟩ := attained h x
  rcases hs.eq_or_lt with e|e
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    exact ⟨i,fun a ha => u a (singleton_subset_iff.mpr ha)⟩
  rw [card_eq_zero.mp (by omega : S.card = 0)] at u
  exact ⟨Classical.arbitrary I,fun a _ => u a (empty_subset _)⟩

theorem costLower (h : Meets D 1) (hd : 0 ≤ δ) (hw : ∀ a, 0 ≤ w a)
    (cover : ∀ i, 1 ≤ ∑ a ∈ support D i, w a)
    (hit : ∀ i j, ∃ a, i ∈ D a ∧ j ∈ B a)
    (x : α → ℝ) (hx : 0 ≤ x) : (2+δ-2) * level D 1 x ≤ cost B w δ x := by
  obtain ⟨i,u⟩ := onLine h x
  obtain ⟨j,e⟩ := costEq B w δ x
  rw [e,show 2+δ-2 = δ by ring]
  apply mul_le_mul_of_nonneg_left _ hd
  cases j with
  | none =>
    calc
      _ ≤ (∑ a ∈ support D i, w a) * level D 1 x :=
        le_mul_of_one_le_left (basic h hx).1 (cover i)
      _ ≤ ∑ a ∈ support D i, w a * x a := by
        rw [sum_mul]
        exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (u a (mem_filter.mp ha).2) (hw a)
      _ ≤ ∑ a, w a * x a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun a _ _ => mul_nonneg (hw a) (hx a)
  | some j =>
    obtain ⟨a,ha,hb⟩ := hit i j
    exact (u a ha).trans (single_le_sum (f := x) (fun b _ => hx b)
      (show a ∈ support B j from mem_filter.mpr ⟨mem_univ _,hb⟩))

omit [DecidableEq I] in
theorem low (h : Meets D 1) (hd : 0 ≤ δ) (w : α → ℝ)
    (hit : ∀ i j, ∃ a, i ∈ D a ∧ j ∈ B a) (j : J) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : (2+δ)*t ≤ 1)
    (hs : 2*t + δ*((support B j).card * t) ≤ 1) :
    envelope D (2+δ) (cost B w δ) (other B (1-t) j) ≤ 1 := by
  have val (a : α) (ha : j ∈ B a) : other B (1-t) j a = t := by
    simp [other,block,ha]
  obtain ⟨i,u⟩ := onLine h (other B (1-t) j)
  obtain ⟨a,ha,hb⟩ := hit i j
  have m := (u a ha).trans (val a hb).le
  have e : charge B w (other B (1-t) j) (some j) = (support B j).card * t := by
    simp only [charge]
    rw [sum_congr (s₂ := support B j) (g := fun _ => t) rfl
      (fun b hmem => val b (mem_filter.mp hmem).2),sum_const,nsmul_eq_mul]
  have p := costLe (B := B) (w := w) hd (other B (1-t) j) (some j)
  rw [e] at p
  apply max_le (otherUnit B (sub_nonneg.mpr ht') (sub_le_self _ ht) j).2
  exact max_le ((mul_le_mul_of_nonneg_left m (by linarith : 0 ≤ 2+δ)).trans hc)
    ((min_le_right ..).trans (by linarith))

end ConeStability.Hitting
