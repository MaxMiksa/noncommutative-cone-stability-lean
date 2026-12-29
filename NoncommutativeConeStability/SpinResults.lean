import NoncommutativeConeStability.SpinWitness
import NoncommutativeConeStability.TriangleDefect
import NoncommutativeConeStability.Pairing
import NoncommutativeConeStability.Frontiers
import NoncommutativeConeStability.HittingBounds

noncomputable section
namespace ConeStability.Spin
open scoped RealInnerProductSpace

open FiveRays.Bloch (psd)
open scoped Matrix.L2OpNorm ComplexOrder Matrix
open Trees Incidence
variable {d : ℕ}

theorem witness_defect (hd : 4 ≤ d) {Y Z : Mat d} (hy : psd Y) (hz : psd Z) :
    |witness hd (Y+Z)-witness hd Y-witness hd Z| ≤ ‖Y+Z‖ := by
  have image (A : Mat d) (h : psd A) : psd (submatrix hd A) :=
    Matrix.PosSemidef.conjTranspose_mul_mul_same h (columns hd)
  simp only [witness,map_add]
  apply (defect (R_pos _ (image _ hy)) (R_pos _ (image _ hz))).trans
  rw [← map_add,← map_add]
  exact (R_size _ (image _ (Matrix.PosSemidef.add hy hz))).trans (Wedge.corner_norm hd _)

theorem lower (hd : 4 ≤ d) {K : ℝ} (h : ConeBound (@psd d) K) : c ≤ K := by
  obtain ⟨a,fit⟩ := h (witness hd) 1 zero_le_one
    (fun _ Y ha _ => witness_hom hd ha Y)
    (fun _ _ hy hz => by rw [one_mul]; exact witness_defect hd hy hz)
  apply distance hd (fun _ => 0) a
  intro Y hy
  simpa using fit Y hy

theorem matrixLower (hd : 4 ≤ d) :
    (1+A*s+B*q)/2 ≤ matrixK d :=
  best_lower (Nat.cast_nonneg _) (matrixFinite d) (fun _ => lower hd)

theorem strict (hd : 4 ≤ d) : 1.16071 < matrixK d := c_range.1.trans_le (matrixLower hd)

theorem orderTwo :
    (5+Real.sqrt 15)/8 ≤ matrixK 2 ∧ matrixK 2 ≤ 801083/603249 ∧
    (801083:ℝ)/603249 < 133499/100497 :=
  ⟨Frontiers.allMatrices le_rfl,Two.Pairing.matrixKUpper,by norm_num⟩

theorem comparison :
    1 < diagonalK 6 ∧ (5+Real.sqrt 15)/8 < 1.109123 ∧
    1.109123 < diagonalK 7 ∧ 1.16071 < matrixK 4 := by
  refine ⟨Hitting.aboveOne le_rfl,?_,Hitting.aboveDecimal le_rfl,strict le_rfl⟩
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)]

end ConeStability.Spin
