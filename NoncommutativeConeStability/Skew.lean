import NoncommutativeConeStability.SkewGap
import NoncommutativeConeStability.SkewRoot
import NoncommutativeConeStability.SkewSeparation
import NoncommutativeConeStability.TracialDual

noncomputable section
open Finset
open scoped Matrix.L2OpNorm ComplexOrder

namespace ConeStability.Skew
open Center Center.Tracial Expanders Improved Trees

private theorem translateSupport {V E X Y : Type} [Fintype V] [Fintype E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : Graph V E) (e : Y ≃ₗᵢ[ℝ] (X →L[ℝ] ℝ)) (x : V → X) (hx : ∑ v, x v = 0)
    (cost : Y → ℝ) (support : ∀ v z, e z (x v) ≤ cost z)
    {b : ℝ} (bound : ∀ y : V → Y, ∃ d, ∑ v, cost (y v - d) ≤ b * Center.variation G y)
    (φ : V → X →L[ℝ] ℝ) :
    ∑ v, φ v (x v) ≤ b * Center.variation G φ := by
  let y := e.symm ∘ φ
  obtain ⟨d, hd⟩ := bound y
  have hvar : Center.variation G y = Center.variation G φ :=
    variationIsometry G e.symm.isometry φ
  rw [← hvar]
  have hz : ∑ v, e d (x v) = 0 := by rw [← map_sum, hx, map_zero]
  rw [← sub_zero (∑ v, φ v (x v)), ← hz, ← sum_sub_distrib]
  refine le_trans ?_ hd
  apply sum_le_sum
  intro v _
  simpa only [map_sub, y, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.sub_apply] using support v (y v - d)

section Matrix
variable {n : ℕ}

variable {V E : Type} [Fintype V] [Fintype E]

theorem signedGap (G : Graph V E) (hg : Gap G ℝ (16 * gap 16))
    (z : V → Space n) (hz : ∑ v, root (z v) = 0) :
    16 * gap 16 * ((∑ v, posMass (z v)) + ∑ v, negMass (z v)) ≤
      factor * Center.variation G z := by
  have hs := hilbertGap G hg (Hilbert n) (fun v => root (z v)) hz
  simp only [rootNorm, splitMass, sum_add_distrib] at hs
  refine hs.trans ?_
  rw [Center.variation, mul_sum]
  exact sum_le_sum fun _ _ => sharp _ _

theorem positiveGapBound [Nonempty V] [DecidableEq V] (G : Graph V E)
    (reg : Regular G 16) (hg : Gap G ℝ (16 * gap 16))
    (z : V → Space n) (hz : ∑ v, root (z v) = 0) :
    16 * gap 16 * ((∑ v, posMass (z v)) - ∑ v, negMass (z v)) ≤
      Center.variation G z + 16 * ∑ v, negMass (z v) := by
  have hk : 0 ≤ 16 * gap 16 := by linarith [gapLower]
  have hu := commonMeanGap G hk (hilbertGap G hg (Hilbert n))
    (fun v => incl (upper (z v))) (fun v => incl (lower (z v)))
    (by simp only [rootDiff, hz])
  simp only [upperNorm, lowerNorm] at hu
  refine hu.trans ((sum_le_sum fun e _ => upperDistance (z (G.src e)) (z (G.dst e))).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, add_assoc, degreeSum G reg (fun v => negMass (z v))]
  norm_num [Center.variation]

/-- A common translation bounds the asymmetric cost of a whole potential. -/
theorem costBound [Nonempty V] [DecidableEq V] (G : Graph V E)
    (reg : Regular G 16) (hg : Gap G ℝ (16 * gap 16))
    {c h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) (hle : h ≤ c) (y : V → Space n) :
    ∃ d : Space n, ∑ v, (c * posMass (y v - d) + h * negMass (y v - d)) ≤
      ((6*c+h)/7)*load 16/16 * Center.variation G y := by
  obtain ⟨d, hd⟩ := balanced y
  let z := fun v => y v - d
  have hb : 0 ≤ ∑ v, negMass (z v) := by
    apply sum_nonneg
    intro v _
    rw [← lowerNorm]
    exact sq_nonneg _
  have hvar : Center.variation G z = Center.variation G y := by
    simp only [Center.variation, z, sub_sub_sub_cancel_right]
  refine ⟨d, ?_⟩
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hvar]
  exact partitionBound hc hh hle hb (signedGap G hg z hd) (positiveGapBound G reg hg z hd)

theorem dualBound [Nonempty V] [DecidableEq V] (G : Graph V E)
    (reg : Regular G 16) (hg : Gap G ℝ (16 * gap 16))
    {c h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) (hle : h ≤ c)
    (x : V → selfAdjoint (Mat n)) (hx : ∑ v, x v = 0)
    (ord : ∀ v, -(h • (1 : selfAdjoint (Mat n))) ≤ x v ∧
      x v ≤ c • (1 : selfAdjoint (Mat n)))
    (φ : V → selfAdjoint (Mat n) →L[ℝ] ℝ) :
    ∑ v, φ v (x v) ≤ ((6*c+h)/7)*load 16/16 * Center.variation G φ := by
  exact translateSupport G (dualEquiv n) x hx (fun z => c * posMass z + h * negMass z)
    (fun v z => intervalSupport z (x v) (ord v)) (costBound G reg hg hc hh hle) φ

end Matrix

theorem flow {n : ℕ} {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (o : V) (reg : Regular G 16) (hg : Gap G ℝ (16 * gap 16))
    {c h η : ℝ} (hc : 0 < c) (hh : 0 ≤ h) (hle : h ≤ c) (hη : 0 < η)
    (x : V → selfAdjoint (Mat n)) (hx : ∑ v, x v = 0)
    (ord : ∀ v, -(h • (1 : selfAdjoint (Mat n))) ≤ x v ∧
      x v ≤ c • (1 : selfAdjoint (Mat n))) :
    ∃ J : E → selfAdjoint (Mat n), divergence G J = x ∧
      ∀ e, ‖J e‖ ≤ ((6*c+h)/7)*load 16/16 + η := by
  letI : Nonempty V := ⟨o⟩
  have hk : 0 < 16 * gap 16 := by linarith [gapLower]
  have hl : 0 < load 16 := load_pos (by norm_num)
  have hb : 0 < ((6*c+h)/7)*load 16/16 := by positivity
  exact flowOfSupport G o (gapConnected G hk hg o) hb hη x hx
    (dualBound G reg hg hc hh hle x hx ord)

end ConeStability.Skew
