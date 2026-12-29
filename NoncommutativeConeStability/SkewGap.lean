import NoncommutativeConeStability.Capacity

noncomputable section
open Finset
open scoped RealInnerProductSpace

namespace ConeStability.Skew
open Center Expanders Improved

/-- Subtract the common mean. The correction to the positive energy is
bounded by the full negative energy, since both variances are nonnegative. -/
theorem commonMeanGap {V E H : Type} [Fintype V] [Fintype E] [Nonempty V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : Graph V E) {k : ℝ} (hk : 0 ≤ k) (hg : Gap G H k)
    (u w : V → H) (hs : ∑ v, (u v - w v) = 0) :
    k * ((∑ v, ‖u v‖ ^ 2) - ∑ v, ‖w v‖ ^ 2) ≤
      ∑ e, ‖u (G.src e) - u (G.dst e)‖ ^ 2 := by
  rw [sum_sub_distrib, sub_eq_zero] at hs
  let m := (Fintype.card V : ℝ)⁻¹ • ∑ v, u v
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz : ∑ v, (u v - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    unfold m
    rw [smul_inv_smul₀ hn, sub_self]
  have eq : (∑ v, ‖u v - m‖ ^ 2) - (∑ v, ‖w v - m‖ ^ 2) =
      (∑ v, ‖u v‖ ^ 2) - ∑ v, ‖w v‖ ^ 2 := by
    simp only [norm_sub_sq_real, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      ← sum_inner, hs]
    ring
  have h := hg (fun v => u v - m) hz
  simp only [sub_sub_sub_cancel_right] at h
  rw [← eq]
  exact (mul_le_mul_of_nonneg_left
    (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)) hk).trans h

theorem gapLower : 8.24 ≤ 16 * gap 16 := by
  have hs : Real.sqrt 15 ≤ 3.88 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  unfold gap
  norm_num
  linarith

theorem factorLower : 2.3 ≤ factor := by
  unfold factor
  rw [le_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- For small negative mass the positive-root estimate alone pays for
seven sixths of the positive mass. -/
theorem smallNegative {P B D : ℝ} (hb : 0 ≤ B) (hs : 6 * B ≤ P)
    (hp : 16 * gap 16 * (P - B) ≤ D + 16 * B) :
    16 * gap 16 * (7 / 6 * P) ≤ factor * D := by
  have hg := gapLower
  have h₁ := mul_nonneg (sub_nonneg.mpr hg) hb
  have h₂ := mul_nonneg (show 0 ≤ 16 * gap 16 by linarith) (sub_nonneg.mpr hs)
  have hd : 0 ≤ D := by linarith
  linarith [mul_le_mul_of_nonneg_right factorLower hd]

/-- Combine the signed and positive estimates at the negative-mass threshold. -/
theorem partitionBound {c h P B D : ℝ} (hc : 0 < c) (hh : 0 ≤ h) (hle : h ≤ c)
    (hb : 0 ≤ B) (hs : 16 * gap 16 * (P + B) ≤ factor * D)
    (hp : 16 * gap 16 * (P - B) ≤ D + 16 * B) :
    c * P + h * B ≤ ((6*c+h)/7)*load 16/16 * D := by
  let q := (6*c+h)/7
  have hq : 0 ≤ q := by unfold q; positivity
  have hk : 0 < 16 * gap 16 := by linarith [gapLower]
  have eq : ((6*c+h)/7)*load 16/16 * D = q * (factor * D / (16 * gap 16)) := by
    unfold load q
    ring
  rw [eq]
  rcases le_total P (6 * B) with hB | hB
  · have hu : P + B ≤ factor * D / (16 * gap 16) :=
      (le_div_iff₀ hk).mpr (by rw [mul_comm]; exact hs)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hq)
    unfold q
    linarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hB)]
  · have ha := smallNegative hb hB hp
    have hu : 7 / 6 * P ≤ factor * D / (16 * gap 16) :=
      (le_div_iff₀ hk).mpr (by rw [mul_comm]; exact ha)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hq)
    unfold q
    linarith [mul_le_mul_of_nonneg_left hB hh]

end ConeStability.Skew
