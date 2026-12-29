import NoncommutativeConeStability.LiftGraph

/-! The nontrivial real adjacency spectrum of a regular bipartite graph. -/

open Finset

namespace ConeStability.Ramanujan
open Center Expanders Effects

variable {V E : Type} [Fintype V] [Fintype E]

/-- The weak adjacency equation, summing both directions of each edge label. -/
def RealEigenvector (G : Graph V E) (μ : ℝ) (z : V → ℝ) : Prop :=
  z ≠ 0 ∧ ∀ w : V → ℝ,
    (∑ e, (z (G.src e) * w (G.dst e) + z (G.dst e) * w (G.src e))) =
      μ * ∑ v, z v * w v

variable {G : Graph V E} {μ : ℝ} {z : V → ℝ}

/-- Testing against the eigenvector itself gives the adjacency quadratic form. -/
theorem RealEigenvector.form (h : RealEigenvector G μ z) :
    2 * (∑ e, z (G.src e) * z (G.dst e)) = μ * ∑ v, ‖z v‖ ^ 2 := by
  have hz := h.2 z
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [pow_two]
  rw [← hz, two_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [mul_comm (z (G.dst e))]

variable [DecidableEq V] {d : ℕ}

/-- Testing against the constant vector removes the trivial positive mode. -/
theorem RealEigenvector.sum_eq_zero (h : RealEigenvector G μ z)
    (reg : Regular G d) (hne : μ ≠ (d : ℝ)) : ∑ v, z v = 0 := by
  have eq := h.2 (fun _ => 1)
  simp only [mul_one, sum_add_distrib, degreeSum G reg z] at eq
  exact (mul_eq_zero.mp (show (μ - d) * (∑ v, z v) = 0 by
    rw [sub_mul, eq, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- Testing against the sign vector removes the trivial negative mode. -/
theorem RealEigenvector.side_eq_zero (h : RealEigenvector G μ z)
    (p : Coloring G) (reg : Regular G d) (hne : μ ≠ -(d : ℝ)) :
    ∑ v, p.side v * z v = 0 := by
  have eq : μ * (∑ v, p.side v * z v) = -(d : ℝ) * (∑ v, p.side v * z v) := by
    calc
      _ = μ * ∑ v, z v * p.side v := by simp only [mul_comm (p.side _)]
      _ = _ := (h.2 p.side).symm
      _ = _ := by
        rw [neg_mul, ← degreeSum G reg (fun v => p.side v * z v),
          ← sum_add_distrib, ← sum_neg_distrib]
        apply sum_congr rfl
        intro e _
        rw [p.opposite]
        ring
  exact (mul_eq_zero.mp (show (μ - -(d : ℝ)) * (∑ v, p.side v * z v) = 0 by
    rw [sub_mul, eq, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- Every real adjacency eigenvalue other than the two trivial values
lies in the closed Ramanujan interval. -/
theorem eigenvalue_bound (p : Coloring G) (reg : Regular G d) (bound : TwoSided G p d)
    (h : RealEigenvector G μ z) (hp : μ ≠ (d : ℝ)) (hn : μ ≠ -(d : ℝ)) :
    |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  have mass : 0 < ∑ v, ‖z v‖ ^ 2 := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h.1
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨v, mem_univ _, pow_pos (norm_pos_iff.mpr hv) 2⟩
  have est := bound z (h.sum_eq_zero reg hp) (h.side_eq_zero p reg hn)
  rw [h.form, abs_mul, abs_of_pos mass] at est
  exact le_of_mul_le_mul_right est mass

end ConeStability.Ramanujan
