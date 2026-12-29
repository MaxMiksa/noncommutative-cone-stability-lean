import NoncommutativeConeStability.Matched
import NoncommutativeConeStability.Chords
import NoncommutativeConeStability.Retract
import NoncommutativeConeStability.IncidenceResults
import NoncommutativeConeStability.Extended

noncomputable section
namespace ConeStability.Frontiers
open scoped Matrix.L2OpNorm ComplexOrder ENNReal
open FiveRays.Bloch

theorem radicals :
    1 < (3+Real.sqrt 2)/4 ∧ (3+Real.sqrt 2)/4 < (5+Real.sqrt 15)/8 := by
  have a : 1.414 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  constructor <;> linarith [Chords.strict]

theorem allMatrices {n : ℕ} (hn : 2 ≤ n) : (5+Real.sqrt 15)/8 ≤ matrixK n :=
  best_lower (Nat.cast_nonneg _) (Incidence.matrixFinite n) (fun _ => Chords.matrix_lower_all hn)

theorem orderTwo :
    diagonalK 2 < 1 ∧ 1 < (3+Real.sqrt 2)/4 ∧
    (3+Real.sqrt 2)/4 < (5+Real.sqrt 15)/8 ∧
    (5+Real.sqrt 15)/8 ≤ matrixK 2 ∧ matrixK 2 ≤ 133499/100497 ∧
    (133499:ℝ)/100497 < 20017/15051 ∧ (20017:ℝ)/15051 < 20009/15027 :=
  ⟨by rw [exactDiagonal]; norm_num,radicals.1,radicals.2,allMatrices le_rfl,
   Two.Matched.matrixKUpper,by norm_num,by norm_num⟩

theorem orderThree :
    diagonalK 3 ≤ 1 ∧ 1 < (5+Real.sqrt 15)/8 ∧
    (5+Real.sqrt 15)/8 ≤ matrixK 3 :=
  ⟨best_le zero_le_one Diagonal.upperThree,radicals.1.trans radicals.2,allMatrices (by decide)⟩

variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem noncommutative (nc : ∃ x y : A, x*y ≠ y*x) {K : ℝ}
    (h : ConeBound (Positive (A := A)) K) : (5+Real.sqrt 15)/8 ≤ K :=
  Chords.matrix_lower (Retract.noncommutative nc h)

theorem finiteLower (nc : ∃ x y : A, x*y ≠ y*x)
    (finite : ∃ t, 0 ≤ t ∧ ConeBound (Positive (A := A)) t) :
    (5+Real.sqrt 15)/8 ≤ plusK A := by
  obtain ⟨_,ht,h⟩ := finite
  exact best_lower ht h (fun _ => noncommutative nc)

theorem universalLower (nc : ∃ x y : A, x*y ≠ y*x) :
    ENNReal.ofReal ((5+Real.sqrt 15)/8) ≤ coefficient (ConeBound (Positive (A := A))) := by
  rw [coefficient]
  split
  · exact ENNReal.ofReal_le_ofReal (finiteLower nc ‹_›)
  · exact le_top

theorem commutative_of_small {K : ℝ} (h : ConeBound (Positive (A := A)) K)
    (hk : K < (5+Real.sqrt 15)/8) (x y : A) : x*y = y*x := by
  by_contra e
  exact not_le.mpr hk (noncommutative ⟨x,y,e⟩ h)

end ConeStability.Frontiers
