import NoncommutativeConeStability.HittingIntegral
import NoncommutativeConeStability.IncidenceResults

noncomputable section
namespace ConeStability.Hitting
open Incidence

private def fourLines : Fin 4 → Finset (Fin 3)
  | 0 => {0,1}
  | 1 => {2}
  | 2 => {0,2}
  | 3 => {1,2}

private def fourHits : Fin 4 → Finset (Fin 2)
  | 0 => {0}
  | 1 => {0}
  | 2 => {1}
  | 3 => {1}

private def fourCover : Fin 4 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0

private def fourPositive : Fin 3 → ℕ
  | 0 => 250
  | 1 => 250
  | 2 => 500

private def fourNegative : Fin 2 → ℕ
  | 0 => 656
  | 1 => 269

theorem fourBound {d : ℕ} (hd : 4 ≤ d) : 1489/1925 ≤ diagonalK d := by
  refine le_trans ?_ (diagonalMonotone hd)
  apply best_lower (Nat.cast_nonneg _) (diagonalFinite 4)
  intro K hk
  have u := integral (D := fourLines) (B := fourHits) (s := 2)
    (by decide) (by decide) (by decide) fourCover fourPositive fourNegative
    2 1000 925 707 457 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (207/500) (250/707) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num at u
  linarith only [u]

private def fiveLines : Fin 5 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1,2}
  | 2 => {1,2}
  | 3 => {0,1}
  | 4 => {0,2}

private def fiveHits : Fin 5 → Finset (Fin 3)
  | 0 => {0,1}
  | 1 => {0}
  | 2 => {1}
  | 3 => {2}
  | 4 => {2}

private def fiveCover : Fin 5 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 0

private def fivePositive : Fin 3 → ℕ
  | 0 => 397
  | 1 => 301
  | 2 => 302

private def fiveNegative : Fin 3 → ℕ
  | 0 => 320
  | 1 => 320
  | 2 => 172

theorem fiveBound {d : ℕ} (hd : 5 ≤ d) : 267/302 ≤ diagonalK d := by
  refine le_trans ?_ (diagonalMonotone hd)
  apply best_lower (Nat.cast_nonneg _) (diagonalFinite 5)
  intro K hk
  have u := integral (D := fiveLines) (B := fiveHits) (s := 2)
    (by decide) (by decide) (by decide) fiveCover fivePositive fiveNegative
    2 1000 812 707 457 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (207/500) (250/707) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num at u
  linarith only [u]

private def nineLines : Fin 9 → Finset (Fin 7)
  | 0 => {0,1,2}
  | 1 => {0,3}
  | 2 => {0,4,6}
  | 3 => {0,5}
  | 4 => {1,5,6}
  | 5 => {1,3,4}
  | 6 => {2,4,5}
  | 7 => {2,3,6}
  | 8 => {3,5}

private def nineHits : Fin 9 → Finset (Fin 3)
  | 0 => {2}
  | 1 => {0}
  | 2 => {2}
  | 3 => {1}
  | 4 => {0}
  | 5 => {1}
  | 6 => {0}
  | 7 => {1}
  | 8 => {2}

private def nineCover : Fin 9 → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 2
  | 8 => 0

private def ninePositive : Fin 7 → ℕ
  | 0 => 74
  | 1 => 37
  | 2 => 37
  | 3 => 74
  | 4 => 37
  | 5 => 74
  | 6 => 37

private def nineNegative : Fin 3 → ℕ
  | 0 => 64
  | 1 => 64
  | 2 => 64

theorem nineBound {d : ℕ} (hd : 9 ≤ d) : 348/281 ≤ diagonalK d := by
  refine le_trans ?_ (diagonalMonotone hd)
  apply best_lower (Nat.cast_nonneg _) (diagonalFinite 9)
  intro K hk
  have u := integral (D := nineLines) (B := nineHits) (s := 3)
    (by decide) (by decide) (by decide) nineCover ninePositive nineNegative
    10 370 192 16 11 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (2/5) (5/16) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num at u
  linarith only [u]

end ConeStability.Hitting
