import NoncommutativeConeStability.Expectation
import NoncommutativeConeStability.Matching
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
namespace ConeStability.Ramanujan

open Polynomial Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One independent sign per edge occurrence. -/
def signedAdj : (L : List (V × V)) → (Fin L.length → Bool) → Matrix V V ℝ
  | [], _ => 0
  | e :: L, σ => (if σ (0 : Fin (L.length + 1)) then edge e.1 e.2 else -edge e.1 e.2) +
      signedAdj L (fun i => σ i.succ)

private lemma splitSigns {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    ∑ σ, f σ = (∑ σ : Fin n → Bool, f (Fin.cons true σ)) +
      ∑ σ : Fin n → Bool, f (Fin.cons false σ) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Bool)) f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem uniform_average (L : List (V × V)) (A : Matrix V V ℝ) (x : ℝ) :
    ∑ σ, (A + signedAdj L σ).charpoly.eval x =
      2 ^ L.length * (average L A).eval x := by
  induction L generalizing A with
  | nil => simp [average, signedAdj]
  | cons e L ih =>
    refine (splitSigns (n := L.length) (fun σ => (A + signedAdj (e :: L) σ).charpoly.eval x)).trans ?_
    simp only [signedAdj, Fin.cons_zero, Fin.cons_succ, if_true, Bool.false_eq_true,
      if_false, ← add_assoc, ← sub_eq_add_neg, ih, List.length_cons, average, eval_add,
      eval_mul, eval_C, pow_succ]
    ring

/-- The uniform signed expectation agrees with the matching polynomial
defined by deletion of the two endpoints of a chosen edge. -/
theorem godsilGutman (L : List (V × V)) (hl : ∀ e ∈ L, e.1 ≠ e.2) (x : ℝ) :
    (∑ σ, (signedAdj L σ).charpoly.eval x) / 2 ^ L.length =
      MatchingDeletion.mu x L Finset.univ := by
  have h := average_matching L hl (algebraMap ℝ ℂ x)
  rw [eval₂_at_apply] at h
  change ↑((average L 0).eval x) =
    MatchingDeletion.poly L Finset.univ (fun _ => (x : ℂ)) at h
  rw [MatchingDeletion.eval_poly] at h
  have u := uniform_average L 0 x
  simp only [zero_add] at u
  rw [u, mul_div_cancel_left₀ _ (by positivity)]
  exact Complex.ofReal_injective h

end ConeStability.Ramanujan
