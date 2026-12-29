import NoncommutativeConeStability.Signing
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace ConeStability.Ramanujan

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem edge_symm (i j : V) : (edge i j).IsHermitian := by
  simp [IsHermitian, edge, add_comm]

theorem edge_dot (i j : V) (z : V → ℝ) :
    dotProduct z (edge i j *ᵥ z) = 2 * z i * z j := by
  rw [edge, add_mulVec, dotProduct_add, mulVec_stdBasisMatrix, mulVec_stdBasisMatrix]
  change dotProduct z (Pi.single i (1 * z j)) + dotProduct z (Pi.single j (1 * z i)) = _
  rw [dotProduct_single, dotProduct_single]
  ring

private lemma eval_shift_det (A : Matrix V V ℝ) (x : ℝ) :
    A.charpoly.eval x = (x • (1 : Matrix V V ℝ) - A).det := by
  rw [charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [charmatrix_apply_eq]
  · simp [charmatrix_apply_ne _ _ _ h, h]

/-- A negative eigenvalue of the shifted matrix would give a root above the bound. -/
theorem positive_above (A : Matrix V V ℝ) (h : A.IsHermitian) {r : ℝ}
    (bound : ∀ x, r < x → 0 < A.charpoly.eval x) (z : V → ℝ) :
    dotProduct z (A *ᵥ z) ≤ r * ∑ v, ‖z v‖^2 := by
  have hs : (r • (1 : Matrix V V ℝ) - A).IsHermitian := by
    exact IsHermitian.sub (by simp [IsHermitian]) h
  have hp : (r • (1 : Matrix V V ℝ) - A).PosSemidef := by
    apply hs.posSemidef_of_eigenvalues_nonneg
    intro i
    by_contra! hn
    have hx := bound (r - hs.eigenvalues i) (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right r hn))
    rw [eval_shift_det] at hx
    apply spectrum.mem_iff.mp (hs.eigenvalues_mem_spectrum_real i)
    rw [Algebra.algebraMap_eq_smul_one]
    have e : hs.eigenvalues i • (1 : Matrix V V ℝ) - (r • 1 - A) =
        -((r - hs.eigenvalues i) • (1 : Matrix V V ℝ) - A) := by
      rw [sub_smul]
      abel
    rw [e]
    exact (isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hx.ne')).neg
  have hz := hp.2 z
  rw [star_trivial, sub_mulVec, smul_mulVec_assoc, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hz
  simpa only [dotProduct, Real.norm_eq_abs, sq_abs, sq, abs_mul_abs_self] using hz

end ConeStability.Ramanujan
