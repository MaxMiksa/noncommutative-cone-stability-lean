import NoncommutativeConeStability.TracialSpace
import NoncommutativeConeStability.Trees

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
namespace ConeStability.Skew
open Center Center.Spectral Center.Tracial

variable {n : ℕ}

def upper (z : Space n) : Space n :=
  (⟨(Tracial.split z).u, (laws n).self (Tracial.split z).pos⟩ : selfAdjoint (M n))

def lower (z : Space n) : Space n :=
  (⟨(Tracial.split z).v, (laws n).self (Tracial.split z).neg⟩ : selfAdjoint (M n))

def posMass (z : Space n) := tr ((Tracial.split z).u * (Tracial.split z).u)
def negMass (z : Space n) := tr ((Tracial.split z).v * (Tracial.split z).v)

theorem upperNorm (z : Space n) : ‖incl (upper z)‖ ^ 2 = posMass z := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  rfl

theorem lowerNorm (z : Space n) : ‖incl (lower z)‖ ^ 2 = negMass z := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  rfl

theorem rootDiff (z : Space n) : incl (upper z) - incl (lower z) = root z := by
  rw [← map_sub, root]
  rfl

theorem splitMass (z : Space n) : ‖z‖ = posMass z + negMass z := by
  rw [norm_eq, mass, ← splitValue, ← rootSq]
  let a := Tracial.split z
  change tr (a.root * a.root) = tr (a.u * a.u) + tr (a.v * a.v)
  simp only [Parts.root, sub_mul, mul_sub, a.disjoint, Discrete.orth a,
    sub_zero, zero_sub, sub_neg_eq_add, map_add]

/-- The sign of the difference tests the difference of squares.
The negative squares are charged separately, not by contractivity of truncation. -/
theorem upperDistance (x y : Space n) :
    ‖incl (upper x) - incl (upper y)‖ ^ 2 ≤ ‖x - y‖ + negMass x + negMass y := by
  let a := Tracial.split x
  let b := Tracial.split y
  rw [← real_inner_self_eq_norm_sq, ← map_sub, inner_eq, map_sub, norm_eq,
    map_sub, ← splitValue x, ← splitValue y]
  change tr ((a.u - b.u) * (a.u - b.u)) ≤
    mass (a.value - b.value) + tr (a.v * a.v) + tr (b.v * b.v)
  refine (Center.positiveRoot (signData (laws n) a.pos b.pos)).trans ?_
  change mass (a.u * a.u - b.u * b.u) ≤ _
  have eq : a.u * a.u - b.u * b.u =
      (a.value - b.value + a.v * a.v) + -(b.v * b.v) := by
    unfold Parts.value
    abel
  rw [eq]
  refine (triangle _ _).trans (add_le_add ((triangle _ _).trans ?_) ?_)
  · rw [massPos ((laws n).squareOf a.neg)]
  · rw [massNeg, massPos ((laws n).squareOf b.neg)]

open scoped Matrix.L2OpNorm
open Trees

/-- Pair the two positive squares with the corresponding order slacks. -/
theorem intervalSupport (z : Space n) (w : selfAdjoint (Mat n)) {c h : ℝ}
    (hw : -(h • (1 : selfAdjoint (Mat n))) ≤ w ∧ w ≤ c • (1 : selfAdjoint (Mat n))) :
    tr (mat z * w.val) ≤ c * posMass z + h * negMass z := by
  have hi : (c • (1 : M n) - w.val).PosSemidef :=
    (positiveMatrix (c • (1 : selfAdjoint (Mat n)) - w)).mp (sub_nonneg.mpr hw.2)
  have lo : (w.val - -(h • (1 : M n))).PosSemidef :=
    (positiveMatrix (w - -(h • (1 : selfAdjoint (Mat n))))).mp (sub_nonneg.mpr hw.1)
  let a := Tracial.split z
  have hp := product ((laws n).squareOf a.pos) hi
  have hn := product ((laws n).squareOf a.neg) lo
  rw [mul_sub, mul_smul_comm, mul_one, map_sub, trScale] at hp
  rw [mul_sub, mul_neg, mul_smul_comm, mul_one, map_sub, map_neg, trScale] at hn
  rw [← splitValue]
  change tr (a.value * w.val) ≤ c * tr (a.u * a.u) + h * tr (a.v * a.v)
  rw [Spectral.Parts.value, sub_mul, map_sub]
  linarith

end ConeStability.Skew
