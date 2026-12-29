import NoncommutativeConeStability.MatchingDeletion

noncomputable section
namespace ConeStability.Ramanujan.MatchingDeletion

variable {V : Type} [DecidableEq V]

/-- Induced degree, retaining the multiplicity of every edge. -/
def degree (S : Finset V) (v : V) : List (V × V) → ℕ
  | [] => 0
  | e :: L => (if (e.1 = v ∨ e.2 = v) ∧ e.1 ∈ S ∧ e.2 ∈ S then 1 else 0) +
      degree S v L

def total (v : V) (L : List (V × V)) :=
  (L.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length

theorem total_cons (v : V) (e : V × V) (L : List (V × V)) :
    total v (e :: L) = (if e.1 = v ∨ e.2 = v then 1 else 0) + total v L := by
  by_cases h : e.1 = v ∨ e.2 = v <;> simp [total, List.filter_cons, h, Nat.add_comm]

theorem degree_le (S : Finset V) (v : V) (L : List (V × V)) :
    degree S v L ≤ total v L := by
  induction L with
  | nil => exact le_rfl
  | cons e L ih =>
    rw [degree, total_cons]
    apply Nat.add_le_add _ ih
    split_ifs <;> first | omega | tauto

theorem degree_lt (S : Finset V) (v : V) (L : List (V × V))
    (e : V × V) (he : e ∈ L) (hv : e.1 = v ∨ e.2 = v)
    (hout : ¬(e.1 ∈ S ∧ e.2 ∈ S)) : degree S v L < total v L := by
  induction L with
  | nil => simp at he
  | cons a L ih =>
    rw [degree, total_cons]
    rcases List.mem_cons.mp he with rfl | ht
    · rw [if_neg (fun h => hout h.2), if_pos hv]
      have := degree_le S v L
      omega
    · have := ih ht
      split_ifs <;> first | omega | tauto

/-- A bound at each surviving neighbor bounds the entire deletion sum. -/
theorem cost_bound (S : Finset V) (v : V) (L : List (V × V)) (F : Finset V → ℝ)
    (r : ℝ) (h : ∀ e ∈ L, e.1 ≠ e.2)
    (bound : ∀ e ∈ L, ∀ w ∈ S.erase v, (e.1 = w ∨ e.2 = w) →
      ¬(e.1 ∈ S.erase v ∧ e.2 ∈ S.erase v) →
      r * F ((S.erase v).erase w) < F (S.erase v)) :
    r * cost v F L S ≤ (degree S v L : ℝ) * F (S.erase v) := by
  induction L with
  | nil => simp [cost, degree]
  | cons e L ih =>
    have he : e ∈ e :: L := List.mem_cons_self
    have hn := h e he
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem e ha))
      (fun a ha => bound a (List.mem_cons_of_mem e ha))
    rw [cost, Pi.add_apply, mul_add, degree, Nat.cast_add, add_mul]
    refine add_le_add ?_ tail
    by_cases hi : e.1 = v ∨ e.2 = v
    · rw [if_pos hi, pairCut_apply]
      by_cases ha : e.1 ∈ S ∧ e.2 ∈ S
      · rw [if_pos ⟨ha.1, ha.2, hn⟩, if_pos ⟨hi, ha⟩, Nat.cast_one, one_mul]
        rcases hi with h₁ | h₂
        · subst v
          exact (bound e he e.2 (Finset.mem_erase.mpr ⟨hn.symm, ha.2⟩)
            (Or.inr rfl) (by simp)).le
        · subst v
          rw [Finset.erase_right_comm]
          exact (bound e he e.1 (Finset.mem_erase.mpr ⟨hn, ha.1⟩)
            (Or.inl rfl) (by simp)).le
      · rw [if_neg (fun t => ha ⟨t.1, t.2.1⟩), if_neg (fun t => ha t.2)]
        simp
    · simp [hi]

theorem mu_empty (x : ℝ) (L : List (V × V)) : mu x L ∅ = 1 := by
  induction L with
  | nil => simp [mu]
  | cons e L ih => simp [mu, step, pairCut_apply, ih]

/-- The ratio is kept in cross-multiplied form. Only vertices of reduced
degree need the stronger estimate, since a deleted edge lowers the degree
at its surviving endpoint. -/
theorem positive_ratio {d : ℕ} (hd : 3 ≤ d) (L : List (V × V))
    (h : ∀ e ∈ L, e.1 ≠ e.2) (deg : ∀ v, total v L ≤ d)
    (x r : ℝ) (hr : 0 < r) (hs : r ^ 2 = (d : ℝ) - 1) (hx : 2 * r < x)
    (S : Finset V) :
    0 < mu x L S ∧
      ∀ v ∈ S, degree S v L < d → r * mu x L (S.erase v) < mu x L S := by
  refine S.strongInductionOn ?_
  intro S ih
  have estimate (v : V) (hv : v ∈ S) :
      (2 * r ^ 2 - (degree S v L : ℝ)) * mu x L (S.erase v) < r * mu x L S := by
    obtain ⟨hp, hn⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
    have hc := cost_bound S v L (mu x L) r h (fun e he w hw hi ho =>
      hn w hw (lt_of_lt_of_le (degree_lt _ w L e he hi ho) (deg w)))
    have recEq := congrFun (recurrence x v L) S
    rw [defect, if_pos hv] at recEq
    rw [← recEq] at hc
    have ht := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hx hp) hr
    linarith only [hc, ht]
  constructor
  · rcases S.eq_empty_or_nonempty with hempty | ⟨v, hv⟩
    · rw [hempty, mu_empty]
      exact zero_lt_one
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hvd : (degree S v L : ℝ) ≤ d := by
      exact_mod_cast (degree_le S v L).trans (deg v)
    have hcoef : 0 < 2 * r ^ 2 - (degree S v L : ℝ) := by linarith only [hs, hd', hvd]
    have hp := (ih (S.erase v) (Finset.erase_ssubset hv)).1
    exact pos_of_mul_pos_right ((mul_pos hcoef hp).trans (estimate v hv)) hr.le
  · intro v hv hdv
    have hk : (degree S v L : ℝ) + 1 ≤ d := by exact_mod_cast hdv
    have hc : r ^ 2 ≤ 2 * r ^ 2 - (degree S v L : ℝ) := by linarith only [hs, hk]
    have hp := (ih (S.erase v) (Finset.erase_ssubset hv)).1
    apply lt_of_mul_lt_mul_left _ hr.le
    rw [← mul_assoc, ← sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc hp.le) (estimate v hv)

end ConeStability.Ramanujan.MatchingDeletion
