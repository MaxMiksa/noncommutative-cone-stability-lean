import NoncommutativeConeStability.CycleBounds
import NoncommutativeConeStability.CycleFaces

namespace ConeStability.Diagonal

theorem fourIntervalOfCover (cover : Cycle.WindowCover) :
    1 ≤ diagonalK 4 ∧ diagonalK 4 ≤ 7997/6000 :=
  ⟨fourInterval.1, best_le (by norm_num) (Cycle.ofWindowCover cover)⟩

theorem lowOrderIntervals :
    (1 ≤ diagonalK 4 ∧ diagonalK 4 ≤ 4/3) ∧
    (1 ≤ diagonalK 5 ∧ diagonalK 5 ≤ 173/105) :=
  ⟨fourInterval, fiveInterval⟩

end ConeStability.Diagonal
