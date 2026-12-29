import NoncommutativeConeStability.SpikeFour
import NoncommutativeConeStability.SpikeFive
import NoncommutativeConeStability.IncidenceResults

namespace ConeStability.Spike
open Incidence

theorem fourBound {d : ℕ} (hd : 4 ≤ d) : 1 ≤ diagonalK d := by
  refine le_trans ?_ (diagonalMonotone hd)
  exact best_lower (Nat.cast_nonneg _) (diagonalFinite 4) (fun _ h => fourCone h)

theorem fiveBound {G : Space → ℝ} (b : Background G) {d : ℕ} (hd : 5 ≤ d) :
    800437/799904 ≤ diagonalK d := by
  refine le_trans ?_ (diagonalMonotone hd)
  exact best_lower (Nat.cast_nonneg _) (diagonalFinite 5) (fun _ h => fiveCone b h)

end ConeStability.Spike
