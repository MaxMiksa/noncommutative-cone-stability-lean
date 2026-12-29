import NoncommutativeConeStability.CycleFive
import NoncommutativeConeStability.SpikeBounds

namespace ConeStability.Diagonal

theorem fourInterval : 1 ≤ diagonalK 4 ∧ diagonalK 4 ≤ 4/3 :=
  ⟨Spike.fourBound le_rfl, best_le (by norm_num) upperFour⟩

theorem fiveInterval : 1 ≤ diagonalK 5 ∧ diagonalK 5 ≤ 173/105 :=
  ⟨Spike.fourBound (by decide), best_le (by norm_num) upperFive⟩

end ConeStability.Diagonal
