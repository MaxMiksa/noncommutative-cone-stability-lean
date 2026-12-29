import NoncommutativeConeStability.Capacity
import NoncommutativeConeStability.Results

noncomputable section
namespace ConeStability.Improved
open Expanders

theorem factor_bounds : 2 < factor ∧ factor < 2.30940109 := by
  have e : 1.732050807 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  rw [factor,lt_div_iff₀ (by positivity : 0 < Real.sqrt 3),
    div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)]
  constructor <;> linarith

theorem load_one {r : ℝ} (h : 2 < r) : 1 ≤ load r := by
  rw [load,le_div_iff₀ (positiveGap h),one_mul]
  have : 0 < r := by linarith
  unfold gap
  linarith [factor_bounds.1, show 0 ≤ 2*Real.sqrt (r-1)/r by positivity]

theorem eight : load 8 < 6.82122 := by
  have h : Real.sqrt 7 < 2.64575132 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  rw [load,div_lt_iff₀ (positiveGap (by norm_num : (2:ℝ)<8))]
  norm_num [gap]
  linarith [factor_bounds.2]

theorem sixteen : load 16 < 4.47666 := by
  have h : Real.sqrt 15 < 3.87298335 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)]
  rw [load,div_lt_iff₀ (positiveGap (by norm_num : (2:ℝ)<16))]
  norm_num [gap]
  linarith [factor_bounds.2]

theorem thirtyTwo : load 32 < 3.54199 := by
  have h : Real.sqrt 31 < 5.56776437 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 31)]
  rw [load,div_lt_iff₀ (positiveGap (by norm_num : (2:ℝ)<32))]
  norm_num [gap]
  linarith [factor_bounds.2]

theorem realBudget : 5*load 32 < 17.710 := by linarith [thirtyTwo]
theorem coneBudget : 1+15/2*load 16 < 34.575 := by linarith [sixteen]
theorem signedBudget : 9*(1+load 8)+1 < 71.391 := by linarith [eight]
theorem stateBudget : 29/2*(1+load 16)+5 < 84.412 := by linarith [sixteen]

variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
omit [PartialOrder A] [StarOrderedRing A] in
theorem realBound (M : MSS 5)
    (T : ∀ i, TraceBase (selfAdjoint A) (Fin (M.order i))) (s : ∀ i, regularity (T i)) :
    RealBound (selfAdjoint A) (5*load 32) ∧ realK A < 17.710 := by
  have g := Improved.selfAdjointCompression (X := selfAdjoint A) (by
    simpa only [show (2:ℝ)^5 = 32 by norm_num] using Improved.flowSupply (by decide) M T s)
  have p : 0 < load 32 := load_pos (by norm_num)
  exact ⟨g,(best_le (by positivity) g).trans_lt realBudget⟩

theorem positiveBound (M : MSS 4)
    (T : ∀ i, TraceBase (selfAdjoint A) (Fin (M.order i))) (s : ∀ i, regularity (T i)) :
    ConeBound (Positive (A := A)) (1+15/2*load 16) ∧ plusK A < 34.575 := by
  have g := Improved.coneCompression (A := A) (by
    simpa only [show (2:ℝ)^4 = 16 by norm_num] using Improved.flowSupply (by decide) M T s)
  have p : 0 < load 16 := load_pos (by norm_num)
  exact ⟨g,(best_le (by positivity) g).trans_lt coneBudget⟩

end ConeStability.Improved
