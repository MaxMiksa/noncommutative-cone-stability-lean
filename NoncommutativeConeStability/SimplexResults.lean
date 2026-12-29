import NoncommutativeConeStability.SimplexBasis
import NoncommutativeConeStability.SimplexLevels

noncomputable section
namespace ConeStability.SimplexFamily
open Incidence

variable {d : ℕ}

theorem Certified.lower {h : ℕ} {q B a : ℝ} (cert : Certified h q B a)
    (hd : 2^(h+1) ≤ d) : a < level q B ∧ level q B ≤ matrixK d := by
  obtain ⟨D,rfl,_,_,lo,e⟩ := cert
  rw [← e]
  exact ⟨lo,matrixLower D hd⟩

theorem strictFour (hd : 4 ≤ d) : 1.161030 < matrixK d := by
  obtain ⟨a,b⟩ := certificateFour.lower (d := d) hd
  exact a.trans_le b

theorem strictEight (hd : 8 ≤ d) : 1.181006 < matrixK d := by
  obtain ⟨a,b⟩ := certificateEight.lower (d := d) hd
  exact a.trans_le b

theorem strictSixteen (hd : 16 ≤ d) : 1.192975 < matrixK d := by
  obtain ⟨a,b⟩ := certificateSixteen.lower (d := d) hd
  exact a.trans_le b

theorem strictThirtyTwo (hd : 32 ≤ d) : 1.200944 < matrixK d := by
  obtain ⟨a,b⟩ := certificateThirtyTwo.lower (d := d) hd
  exact a.trans_le b

theorem strictSixtyFour (hd : 64 ≤ d) : 1.206631 < matrixK d := by
  obtain ⟨a,b⟩ := certificateSixtyFour.lower (d := d) hd
  exact a.trans_le b

theorem strictOneTwentyEight (hd : 128 ≤ d) : 1.207106 < matrixK d := by
  obtain ⟨a,b⟩ := certificateOneTwentyEight.lower (d := d) hd
  exact a.trans_le b

theorem endpoint (hd : 128 ≤ d) : (1+Real.sqrt 2)/2 ≤ matrixK d := by
  simpa [level] using (certificateOneTwentyEight.lower (d := d) hd).2

/-- Exact lower bounds at the first order supporting each pencil. -/
theorem sixExactBounds :
    level 0.487 0.451 ≤ matrixK 4 ∧
    level 0.366 0.341 ≤ matrixK 8 ∧
    level 0.270 0.250 ≤ matrixK 16 ∧
    level 0.179 0.164 ≤ matrixK 32 ∧
    level 0.050 0.045 ≤ matrixK 64 ∧
    level 0 0 ≤ matrixK 128 :=
  ⟨(certificateFour.lower (d := 4) le_rfl).2,
    (certificateEight.lower (d := 8) le_rfl).2,
    (certificateSixteen.lower (d := 16) le_rfl).2,
    (certificateThirtyTwo.lower (d := 32) le_rfl).2,
    (certificateSixtyFour.lower (d := 64) le_rfl).2,
    (certificateOneTwentyEight.lower (d := 128) le_rfl).2⟩

theorem sixLowerBounds :
    1.161030 < matrixK 4 ∧
    1.181006 < matrixK 8 ∧
    1.192975 < matrixK 16 ∧
    1.200944 < matrixK 32 ∧
    1.206631 < matrixK 64 ∧
    1.207106 < matrixK 128 :=
  ⟨strictFour le_rfl,
    strictEight le_rfl,
    strictSixteen le_rfl,
    strictThirtyTwo le_rfl,
    strictSixtyFour le_rfl,
    strictOneTwentyEight le_rfl⟩

end ConeStability.SimplexFamily
