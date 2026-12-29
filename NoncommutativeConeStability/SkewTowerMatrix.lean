import NoncommutativeConeStability.SkewTower

noncomputable section
open Filter Topology
open scoped Matrix.L2OpNorm ComplexOrder Matrix RealInnerProductSpace

namespace ConeStability.SkewTower
open Center Center.Tracial Skew Trees

variable {n : ℕ}

def negativeSquare (z : Space n) : Space n :=
  (⟨(Tracial.split z).v * (Tracial.split z).v,
    (laws n).self ((laws n).squareOf (Tracial.split z).neg)⟩ : selfAdjoint (M n))

theorem positiveSquare (z : Space n) :
    mat (z + negativeSquare z) = (Tracial.split z).u * (Tracial.split z).u := by
  rw [map_add, ← splitValue z]
  change (Tracial.split z).value + (Tracial.split z).v * (Tracial.split z).v = _
  rw [Spectral.Parts.value, sub_add_cancel]

/-- The constant matrix tower realizes all the pointwise hypotheses,
including the two additional truncation limits. -/
def matrixJordan (V : Type) [Fintype V] (n : ℕ) : Jordan (Tracial.layer V n) where
  upper z := incl (upper z)
  lower z := incl (lower z)
  root := rootDiff
  mass z := by
    rw [upperNorm, lowerNorm]
    exact (splitMass z).symm
  cone z := (mat z).PosSemidef
  neg := negativeSquare
  negPos z := (laws n).squareOf (Tracial.split z).neg
  posPos z := by
    change (mat (z + negativeSquare z)).PosSemidef
    rw [positiveSquare]
    exact (laws n).squareOf (Tracial.split z).pos
  negNorm z := by
    rw [lowerNorm, norm_eq, massPos (show (mat (negativeSquare z)).PosSemidef from
      (laws n).squareOf (Tracial.split z).neg)]
    exact le_rfl
  posNorm z := by
    change ‖z + negativeSquare z‖ ≤ ‖incl (upper z)‖^2
    rw [upperNorm, norm_eq, positiveSquare, massPos ((laws n).squareOf (Tracial.split z).pos)]
    exact le_rfl
  upperLimit := by
    intro x y
    rw [← real_inner_self_eq_norm_sq, ← map_sub, inner_eq, map_sub]
    exact tendsto_const_nhds
  lowerLimit := by
    intro x
    rw [lowerNorm]
    exact tendsto_const_nhds

theorem matrixReturn (n : ℕ) :
    OrderReturn (fun z : Space n => (mat z).PosSemidef) (dualEquiv n) := by
  intro a b hab w hw
  have hs := product hab ((positiveMatrix w).mp hw)
  rw [map_sub, sub_mul, map_sub] at hs
  rw [dualEquiv_apply, dualEquiv_apply]
  exact sub_nonneg.mp hs

theorem matrixCompatible (n : ℕ) (V : Type) [Fintype V] :
    Compatible (Tracial.base n V) := fun _ _ => ⟨matrixJordan V n, matrixReturn n⟩

theorem matrixInterval (n : ℕ) : Ports.IntervalCenter (Mat n) :=
  intervalOfTower (fun V _ => Tracial.base n V) (fun V _ => Tracial.regularity n V)
    (fun V _ => matrixCompatible n V)

end ConeStability.SkewTower
