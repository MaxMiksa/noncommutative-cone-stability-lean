import NoncommutativeConeStability.SimplexTable

noncomputable section
namespace ConeStability.SimplexFamily

theorem Certified.strict_level {h : ℕ} {q B a : ℝ} (cert : Certified h q B a) :
    a < level q B := by
  obtain ⟨D,_,_,_,lo,e⟩ := cert
  exact lo.trans_eq e

private theorem level_lt {q B a : ℝ} (hq : q^2 ≤ 1) (hb : B^2 ≤ 1)
    (hp : 0 < 2*a-1-B*q)
    (hs : 2*(1-B^2)*(1-q^2) < (2*a-1-B*q)^2) : level q B < a := by
  have e : (Real.sqrt (2*(1-B^2))*Real.sqrt (1-q^2))^2 = 2*(1-B^2)*(1-q^2) := by
    rw [mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
  unfold level
  nlinarith only [hp,hs,e]

/-- The witness levels increase; this does not compare the optimal matrix constants. -/
theorem increasingLevels :
    level 0.487 0.451 < level 0.366 0.341 ∧
    level 0.366 0.341 < level 0.270 0.250 ∧
    level 0.270 0.250 < level 0.179 0.164 ∧
    level 0.179 0.164 < level 0.050 0.045 ∧
    level 0.050 0.045 < level 0 0 := by
  refine ⟨lt_trans ?_ certificateEight.strict_level,
    lt_trans ?_ certificateSixteen.strict_level,
    lt_trans ?_ certificateThirtyTwo.strict_level,
    lt_trans ?_ certificateSixtyFour.strict_level,
    lt_trans ?_ certificateOneTwentyEight.strict_level⟩
  all_goals apply level_lt <;> norm_num

/-- Cauchy–Schwarz gives a ceiling for this construction, not for the cone constant. -/
theorem level_bound {q B : ℝ} (hq : q^2 ≤ 1) (hb : B^2 ≤ 1) :
    level q B ≤ (1+Real.sqrt (2-q^2))/2 := by
  let A := Real.sqrt (2*(1-B^2))
  let s := Real.sqrt (1-q^2)
  have e : A^2 = 2*(1-B^2) := Real.sq_sqrt (by linarith)
  have v : s^2 = 1-q^2 := Real.sq_sqrt (by linarith)
  have id : 2*(A*s+B*q)^2 + (A*q-2*B*s)^2 = 2*(2-q^2) := by
    calc
      _ = (A^2+2*B^2)*(2*s^2+q^2) := by ring
      _ = _ := by rw [e,v]; ring
  have h : A*s+B*q ≤ Real.sqrt (2-q^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by linarith)]
    linarith only [id,sq_nonneg (A*q-2*B*s)]
  change (1+A*s+B*q)/2 ≤ _
  linarith only [h]

theorem level_ceiling {q B : ℝ} (hq : q^2 ≤ 1) (hb : B^2 ≤ 1) :
    level q B ≤ (1+Real.sqrt 2)/2 :=
  (level_bound hq hb).trans (by
    linarith only [Real.sqrt_le_sqrt (sub_le_self (2:ℝ) (sq_nonneg q))])

end ConeStability.SimplexFamily
