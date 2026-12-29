import NoncommutativeConeStability.PanelCell0
import NoncommutativeConeStability.PanelCell1
import NoncommutativeConeStability.PanelCell2
import NoncommutativeConeStability.PanelCell3
import NoncommutativeConeStability.PanelCell4
import NoncommutativeConeStability.PanelCell5
import NoncommutativeConeStability.PanelCell6
import NoncommutativeConeStability.PanelCell7
import NoncommutativeConeStability.PanelCell8
import NoncommutativeConeStability.PanelCorners
import NoncommutativeConeStability.CycleBounds

namespace ConeStability.Spike.Data

theorem roots (n : Fin 9) : panels.Covered (cloud (base n)) := by
  fin_cases n
  · exact cover0
  · exact cover1
  · exact cover2
  · exact cover3
  · exact cover4
  · exact cover5
  · exact cover6
  · exact cover7
  · exact cover8

theorem certifiedBackground : Background panels.value := Panels.background (certified roots)

end ConeStability.Spike.Data

namespace ConeStability.Diagonal

theorem lowerFive {d : ℕ} (hd : 5 ≤ d) : 800437/799904 ≤ diagonalK d :=
  Spike.fiveBound Spike.Data.certifiedBackground hd

theorem sharpFive : 1 < (800437:ℝ)/799904 ∧
    800437/799904 ≤ diagonalK 5 ∧ diagonalK 5 ≤ 173/105 :=
  ⟨by norm_num,lowerFive le_rfl,fiveInterval.2⟩

theorem criticalOrder : ∃ d : ℕ, (d = 4 ∨ d = 5) ∧ 1 < diagonalK d ∧
    ∀ k, k < d → diagonalK k ≤ 1 := by
  have h3 : diagonalK 3 ≤ 1 := best_le zero_le_one upperThree
  by_cases h : 1 < diagonalK 4
  · exact ⟨4,Or.inl rfl,h,fun _ hk => (Incidence.diagonalMonotone (by omega : _ ≤ 3)).trans h3⟩
  exact ⟨5,Or.inr rfl,sharpFive.1.trans_le sharpFive.2.1,
    fun _ hk => (Incidence.diagonalMonotone (by omega : _ ≤ 4)).trans (le_of_not_gt h)⟩

end ConeStability.Diagonal
