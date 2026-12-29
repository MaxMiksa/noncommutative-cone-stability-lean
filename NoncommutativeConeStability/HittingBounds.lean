import NoncommutativeConeStability.HittingRegular
import NoncommutativeConeStability.IncidenceResults

noncomputable section
namespace ConeStability.Hitting
open Finset Incidence

private def tetrahedron : Fin 6 → Finset (Fin 4)
  | 0 => {0,1}
  | 1 => {2,3}
  | 2 => {0,2}
  | 3 => {1,3}
  | 4 => {0,3}
  | 5 => {1,2}

private def opposite : Fin 6 → Finset (Fin 3)
  | 0 | 1 => {0}
  | 2 | 3 => {1}
  | 4 | 5 => {2}

private def fano := cyclic 7 {0,1,3}

theorem sixBound {d : ℕ} (hd : 6 ≤ d) : 739099/681125 ≤ diagonalK d := by
  refine le_trans ?_ (diagonalMonotone hd)
  apply best_lower (Nat.cast_nonneg _) (diagonalFinite 6)
  intro K hk
  have u := regular (D := tetrahedron) (B := opposite) (r := 3) (s := 2) (a := 2) (b := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (207/500) (1/3) (500/1414) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num at u
  linarith only [u]

theorem sevenBound {d : ℕ} (hd : 7 ≤ d) : 1801297/1605875 ≤ diagonalK d := by
  refine le_trans ?_ (diagonalMonotone hd)
  apply best_lower (Nat.cast_nonneg _) (diagonalFinite 7)
  intro K hk
  have u := regular (D := fano) (B := fano) (r := 3) (s := 3) (a := 3) (b := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (207/500) (1/3) (500/1621) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num at u
  linarith only [u]

theorem aboveOne {d : ℕ} (hd : 6 ≤ d) : 1 < diagonalK d :=
  lt_of_lt_of_le (by norm_num) (sixBound hd)

theorem aboveDecimal {d : ℕ} (hd : 7 ≤ d) : 1.109123 < diagonalK d :=
  lt_of_lt_of_le (by norm_num) (sevenBound hd)

theorem aboveRadical {d : ℕ} (hd : 7 ≤ d) : (5 + Real.sqrt 15)/8 < diagonalK d := by
  apply lt_trans _ (aboveDecimal hd)
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]

end ConeStability.Hitting
