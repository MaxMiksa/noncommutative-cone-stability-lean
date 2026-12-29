import NoncommutativeConeStability.Capacity

noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports
open Center Expanders Improved
variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem upperFactor : factor < 2.309401076759 := by
  have h : 1.7320508075688 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  rw [factor,div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)]
  linarith

theorem signedBudget : 1+10*load 12 < 52.637976 := by
  have h : Real.sqrt 11 < 3.316624790356 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
  have p : load 12 < 5.1637975975 := by
    rw [load,div_lt_iff₀ (positiveGap (by norm_num : (2:ℝ)<12))]
    norm_num [gap]
    linarith [upperFactor]
  linarith

theorem coneBudget : 247/40*load 16 < 27.643314 := by
  have h : Real.sqrt 15 < 3.872983346208 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)]
  have p : load 16 < 4.476649882 := by
    rw [load,div_lt_iff₀ (positiveGap (by norm_num : (2:ℝ)<16))]
    norm_num [gap]
    linarith [upperFactor]
  linarith

theorem realBudget : 1+4*load 24 < 16.387098740 := by
  have h : Real.sqrt 23 < 4.795831523313 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 23)]
  have p : load 24 < 3.8467746848 := by
    rw [load,div_lt_iff₀ (positiveGap (by norm_num : (2:ℝ)<24))]
    norm_num [gap]
    linarith [upperFactor]
  linarith

theorem stateBudget : 5+64*load 36/3 < 78.387610 := by
  have h : Real.sqrt 35 < 5.9160797831 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 35)]
  have p : load 36 < 3.440044178 := by
    rw [load,div_lt_iff₀ (positiveGap (by norm_num : (2:ℝ)<36))]
    norm_num [gap]
    linarith [upperFactor]
  linarith

theorem lowerLoad : 21/5 < load 16 := by
  have h : 3.87 < Real.sqrt 15 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15), Real.sqrt_nonneg 15]
  have k : Real.sqrt 3 < 1.74 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have p : 2.29 < factor := by
    rw [factor,lt_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
    linarith
  rw [load,lt_div_iff₀ (positiveGap (by norm_num : (2:ℝ)<16))]
  norm_num [gap]
  linarith

end ConeStability.Ports
