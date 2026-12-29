import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace ConeStability.Ramanujan.MatchingDeletion

variable {V : Type} [DecidableEq V]

/-- Deleting an absent vertex contributes zero, not the original value. -/
def cut (v : V) (F : Finset V → ℝ) (S : Finset V) : ℝ :=
  if v ∈ S then F (S.erase v) else 0

theorem cut_comm (i j : V) (F : Finset V → ℝ) :
    cut i (cut j F) = cut j (cut i F) := by
  by_cases hij : i = j
  · rw [hij]
  funext S
  simp only [cut, Finset.mem_erase, hij, Ne.symm hij, ne_eq, not_false_eq_true,
    true_and, Finset.erase_right_comm]
  split_ifs <;> rfl

def pairCut (e : V × V) (F : Finset V → ℝ) := cut e.1 (cut e.2 F)

theorem pairCut_apply (e : V × V) (F : Finset V → ℝ) (S : Finset V) :
    pairCut e F S =
      if e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 then F ((S.erase e.1).erase e.2) else 0 := by
  simp only [pairCut, cut, Finset.mem_erase, ne_comm (a := e.2) (b := e.1)]
  split_ifs <;> first | rfl | tauto

theorem pairCut_comm (e a : V × V) (F : Finset V → ℝ) :
    pairCut e (pairCut a F) = pairCut a (pairCut e F) := by
  unfold pairCut
  rw [cut_comm e.2 a.1, cut_comm e.1 a.1, cut_comm e.2 a.2, cut_comm e.1 a.2]

def step (e : V × V) (F : Finset V → ℝ) := F - pairCut e F

def mu (x : ℝ) : List (V × V) → Finset V → ℝ
  | [] => fun S => x ^ S.card
  | e :: L => step e (mu x L)

def cost (v : V) (F : Finset V → ℝ) : List (V × V) → Finset V → ℝ
  | [] => 0
  | e :: L => (if e.1 = v ∨ e.2 = v then pairCut e F else 0) + cost v F L

theorem pairCut_step (a e : V × V) (F : Finset V → ℝ) :
    pairCut a (step e F) = step e (pairCut a F) := by
  unfold step
  rw [pairCut_comm e a]
  funext S
  simp only [Pi.sub_apply, pairCut_apply]
  split_ifs <;> simp

theorem cost_step (v : V) (L : List (V × V)) (e : V × V) (F : Finset V → ℝ) :
    cost v (step e F) L = step e (cost v F L) := by
  have zero : step e 0 = 0 := by
    funext S
    simp [step, pairCut_apply]
  have add (G H : Finset V → ℝ) : step e (G + H) = step e G + step e H := by
    funext S
    simp only [step, Pi.sub_apply, Pi.add_apply, pairCut_apply]
    split_ifs <;> ring
  induction L with
  | nil => exact zero.symm
  | cons a L ih =>
    simp only [cost, ih, add, pairCut_step]
    split <;> simp only [zero]

def defect (x : ℝ) (v : V) (F : Finset V → ℝ) (S : Finset V) :=
  if v ∈ S then x * F (S.erase v) - F S else 0

theorem defect_step (x : ℝ) (v : V) (F : Finset V → ℝ) (e : V × V) :
    defect x v (step e F) =
      (if e.1 = v ∨ e.2 = v then pairCut e (step e F) else 0) +
      step e (defect x v F) := by
  funext S
  simp only [Pi.add_apply, step, Pi.sub_apply, defect, pairCut_apply, Finset.mem_erase,
    Pi.zero_apply, ite_apply]
  rw [Finset.erase_right_comm (a := v) (b := e.1), Finset.erase_right_comm (a := v) (b := e.2)]
  by_cases hv : v ∈ S
  · by_cases h₁ : e.1 = v
    · subst v
      simp [hv]
      split_ifs <;> ring
    by_cases h₂ : e.2 = v
    · subst v
      simp [hv]
      split_ifs <;> ring
    simp [hv, h₁, h₂, Ne.symm h₁, Ne.symm h₂]
    split_ifs <;> ring
  · by_cases h₁ : e.1 = v
    · subst v
      simp [hv]
    by_cases h₂ : e.2 = v
    · subst v
      simp [hv]
    simp [hv, h₁, h₂]

theorem recurrence (x : ℝ) (v : V) (L : List (V × V)) :
    defect x v (mu x L) = cost v (mu x L) L := by
  induction L with
  | nil =>
    funext S
    by_cases hv : v ∈ S
    · simp only [cost, defect, hv, if_true, mu, Pi.zero_apply]
      rw [← pow_succ', Finset.card_erase_add_one hv, sub_self]
    · simp [cost, defect, hv]
  | cons e L ih => rw [mu, defect_step, ih, cost, cost_step]

end ConeStability.Ramanujan.MatchingDeletion
