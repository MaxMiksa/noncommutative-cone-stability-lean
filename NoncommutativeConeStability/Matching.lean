import NoncommutativeConeStability.Signing
import NoncommutativeConeStability.MatchingRatio

noncomputable section
namespace ConeStability.Ramanujan

variable {V : Type} [DecidableEq V]

namespace MatchingDeletion

/-- The same edge operators acting on a square-free monomial supported on S. -/
def poly (L : List (V × V)) (S : Finset V) : (V → ℂ) → ℂ :=
  L.foldr (fun e => transform e.1 e.2 1) (fun z => ∏ i ∈ S, z i)

theorem diff_comm (i j : V) (f : (V → ℂ) → ℂ) :
    diff i (diff j f) = diff j (diff i f) := by
  funext z
  simp only [diff]
  rw [add_right_comm z (Pi.single i 1) (Pi.single j 1)]
  ring

theorem diff_transform (v i j : V) (f : (V → ℂ) → ℂ) :
    diff v (transform i j 1 f) = transform i j 1 (diff v f) := by
  funext z
  unfold transform
  rw [diff_comm j v, diff_comm i v]
  simp only [diff, Complex.ofReal_one, one_mul]
  ring

theorem diff_monomial (v : V) (S : Finset V) :
    diff v (fun z => ∏ i ∈ S, z i) =
      if v ∈ S then (fun z : V → ℂ => ∏ i ∈ S.erase v, z i) else 0 := by
  funext z
  have eq (T : Finset V) (ht : v ∉ T) :
      (∏ i ∈ T, (z + Pi.single v 1 : V → ℂ) i) = ∏ i ∈ T, z i := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hne : i ≠ v := fun he => ht (he ▸ hi)
    simp [Pi.single_eq_of_ne hne]
  simp only [diff]
  by_cases hv : v ∈ S
  · rw [if_pos hv, ← Finset.mul_prod_erase S (z + Pi.single v 1) hv,
      ← Finset.mul_prod_erase S z hv, eq (S.erase v) (by simp)]
    simp only [Pi.add_apply, Pi.single_eq_same]
    ring
  · rw [if_neg hv, eq _ hv, sub_self]
    rfl

theorem diff_poly (v : V) (L : List (V × V)) (S : Finset V) :
    diff v (poly L S) = if v ∈ S then poly L (S.erase v) else 0 := by
  induction L with
  | nil => exact diff_monomial v S
  | cons e L ih =>
    change diff v (transform e.1 e.2 1 (poly L S)) =
      if v ∈ S then transform e.1 e.2 1 (poly L (S.erase v)) else 0
    rw [diff_transform, ih]
    split
    · rfl
    · funext z
      simp [transform, diff]

theorem eval_poly (x : ℝ) (L : List (V × V)) (S : Finset V) :
    poly L S (fun _ => (x : ℂ)) = (mu x L S : ℂ) := by
  induction L generalizing S with
  | nil => simp [poly, mu]
  | cons e L ih =>
    change transform e.1 e.2 1 (poly L S) (fun _ => (x : ℂ)) = _
    rw [transform, diff_poly, mu, step, Pi.sub_apply, pairCut_apply, ih]
    by_cases hj : e.2 ∈ S
    · rw [if_pos hj, diff_poly, Finset.erase_right_comm (a := e.2) (b := e.1)]
      simp only [Finset.mem_erase, hj, true_and, Complex.ofReal_one, one_mul,
        Complex.ofReal_sub, ite_apply, Pi.zero_apply, ih]
      split_ifs <;> first | rfl | simp_all
    · simp [hj, diff]

end MatchingDeletion

open MatchingDeletion

/-- Heilmann–Lieb positivity for a loopless edge list with multiplicities. -/
theorem matching_positive {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 3 ≤ d) (L : List (V × V))
    (h : ∀ e ∈ L, e.1 ≠ e.2)
    (deg : ∀ v, (L.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length ≤ d)
    (x : ℝ) (hx : 2 * Real.sqrt ((d : ℝ) - 1) < x) :
    0 < (matching L (fun _ => (x : ℂ))).re := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) - 1 := by linarith
  change 0 < (poly L Finset.univ (fun _ => (x : ℂ))).re
  rw [eval_poly, Complex.ofReal_re]
  exact (positive_ratio hd L h deg x _ (Real.sqrt_pos.mpr hp)
    (Real.sq_sqrt hp.le) hx Finset.univ).1

end ConeStability.Ramanujan
