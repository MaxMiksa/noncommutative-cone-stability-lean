import NoncommutativeConeStability.Signing
import Mathlib.Tactic.Ring

noncomputable section
namespace ConeStability.Ramanujan

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
section

private def base (A : Matrix V V ℝ) (z : V → ℂ) : Matrix V V ℂ :=
  diagonal z - A.map (algebraMap ℝ ℂ)

private def unitRow (M : Matrix V V ℂ) (i j : V) : Matrix V V ℂ :=
  M.updateRow i (Pi.single j 1)

private lemma base_shift (A : Matrix V V ℝ) (z : V → ℂ) (i : V) (x : ℂ) :
    base A (z + Pi.single i x) = base A z + stdBasisMatrix i i x := by
  ext r c
  by_cases hr : r = i
  · subst r
    by_cases hc : i = c
    · subst c
      simp [base, stdBasisMatrix]
      ring
    · simp [base, stdBasisMatrix, diagonal_apply, hc]
  · simp [base, diagonal_apply, stdBasisMatrix, hr, Ne.symm hr]

private lemma unitRow_add (M : Matrix V V ℂ) {i j : V} (h : i ≠ j)
    (k l : V) (x : ℂ) :
    unitRow (M + stdBasisMatrix i k x) j l =
      unitRow M j l + stdBasisMatrix i k x := by
  ext r c
  by_cases hr : r = j
  · subst r
    simp [unitRow, stdBasisMatrix, h]
  · simp [unitRow, updateRow_ne hr]

private lemma base_edge (A : Matrix V V ℝ) (z : V → ℂ) (i j : V) (x : ℝ) :
    base (A + x • edge i j) z =
      base A z + stdBasisMatrix i j (-(x : ℂ)) + stdBasisMatrix j i (-(x : ℂ)) := by
  ext r c
  simp only [base, edge, sub_apply, Matrix.map_apply, add_apply, Matrix.smul_apply,
    smul_eq_mul, stdBasisMatrix, of_apply, show ∀ a : ℝ, algebraMap ℝ ℂ a = (a : ℂ) from fun _ => rfl]
  split_ifs <;> simp <;> ring

end

private lemma det_entry (M : Matrix V V ℂ) (i j : V) (x : ℂ) :
    (M + stdBasisMatrix i j x).det = M.det + x * (unitRow M i j).det := by
  have e : M + stdBasisMatrix i j x =
      M.updateRow i (M i + x • (Pi.single j 1 : V → ℂ)) := by
    ext r c
    by_cases hr : r = i
    · subst r
      by_cases hc : c = j
      · subst c
        simp [stdBasisMatrix]
      · simp [stdBasisMatrix, hc, Ne.symm hc]
    · simp [stdBasisMatrix, updateRow_ne hr, Ne.symm hr]
  rw [e, det_updateRow_add, updateRow_eq_self, det_updateRow_smul]
  rfl

private lemma pencil_diff (A : Matrix V V ℝ) (z : V → ℂ) (i : V) :
    diff i (pencil A) z = (unitRow (base A z) i i).det := by
  change (base A (z + Pi.single i 1)).det - (base A z).det = _
  rw [base_shift, det_entry, one_mul, add_sub_cancel_left]

theorem pencil_affine (A : Matrix V V ℝ) : Affine (pencil A) := by
  intro i z t
  rw [pencil_diff]
  exact (congrArg Matrix.det (base_shift A z i t)).trans (det_entry _ _ _ _)

private lemma pencil_mixed_diff (A : Matrix V V ℝ) (z : V → ℂ) {i j : V} (h : i ≠ j) :
    diff i (diff j (pencil A)) z = (unitRow (unitRow (base A z) j j) i i).det := by
  rw [diff, pencil_diff, pencil_diff, base_shift, unitRow_add _ h, det_entry,
    one_mul, add_sub_cancel_left]

private lemma det_cross (M : Matrix V V ℂ) {i j : V} (h : i ≠ j) :
    (unitRow (unitRow M j i) i j).det = -(unitRow (unitRow M j j) i i).det := by
  have e : unitRow (unitRow M j i) i j =
      (unitRow (unitRow M j j) i i).submatrix (Equiv.swap i j) id := by
    ext r c
    by_cases hi : r = i
    · subst r
      simp [unitRow, h.symm]
    by_cases hj : r = j
    · subst r
      simp [unitRow, h.symm]
    simp [unitRow, Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
  rw [e, det_permute, Equiv.Perm.sign_swap h]
  simp

/-- The two edge entries contribute a negative principal minor. -/
private lemma pencil_edge (A : Matrix V V ℝ) (z : V → ℂ) {i j : V} (h : i ≠ j) (x : ℝ) :
    pencil (A + x • edge i j) z = pencil A z -
      (x : ℂ) * ((unitRow (base A z) i j).det + (unitRow (base A z) j i).det) -
      (x : ℂ)^2 * diff i (diff j (pencil A)) z := by
  rw [pencil_mixed_diff A z h]
  change (base (A + x • edge i j) z).det = (base A z).det - _ - _
  rw [base_edge, det_entry, det_entry, unitRow_add _ h, det_entry, det_cross _ h]
  ring

/-- Average the two signs by expanding about their mean edge weight. -/
theorem pencil_mix (A : Matrix V V ℝ) (i j : V) (hne : i ≠ j) (t : ℝ) :
    (fun z => (t : ℂ) * pencil (A + edge i j) z +
      (1 - (t : ℂ)) * pencil (A - edge i j) z) =
    transform i j (1 - (2*t-1)^2) (pencil (A + (2*t-1) • edge i j)) := by
  funext z
  let B := A + (2*t-1) • edge i j
  have hp : A + edge i j = B + (1 - (2*t-1)) • edge i j := by
    unfold B
    rw [add_assoc, ← add_smul, add_sub_cancel, one_smul]
  have hm : A - edge i j = B + (-1 - (2*t-1)) • edge i j := by
    unfold B
    rw [add_assoc, ← add_smul, add_sub_cancel, neg_one_smul, sub_eq_add_neg]
  change (t : ℂ) * pencil (A + edge i j) z + (1 - (t : ℂ)) * pencil (A - edge i j) z =
    transform i j (1 - (2*t-1)^2) (pencil B) z
  rw [hp, hm, pencil_edge B z hne, pencil_edge B z hne, transform]
  push_cast
  ring

end ConeStability.Ramanujan
