import NoncommutativeConeStability.Signing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ConeStability.Ramanujan

open Filter Topology

/-- If the constant term equals a nonnegative multiple of the mixed coefficient,
the normalized bilinear polynomial has a zero among the allowed displacements. -/
private theorem barrierZero (a : ℝ) (ha : 0 ≤ a) (b c : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x y : ℂ, -δ < x.im ∧ 0 ≤ y.im ∧ (a : ℂ) + x * b + y * (c + x) = 0 := by
  by_cases hc : 0 < c.im
  · have hn : c ≠ 0 := by
      intro he
      simp [he] at hc
    refine ⟨0, -((a : ℂ) / c), by simpa using neg_lt_zero.mpr hδ, ?_, ?_⟩
    · simp only [Complex.neg_im, Complex.div_im, Complex.ofReal_im, Complex.ofReal_re,
        zero_mul, zero_div, zero_sub, neg_neg]
      exact div_nonneg (mul_nonneg ha hc.le) (Complex.normSq_nonneg _)
    · simp [div_mul_cancel₀ _ hn]
  -- Take a large real displacement in the second coordinate, parametrized by
  -- its reciprocal. The first displacement tends to -c, even when c vanishes.
  let d := fun t : ℝ => 1 + (t : ℂ) * b
  let u := fun t : ℝ => -(c + (t : ℂ) * a) / d t
  have hd : ContinuousAt d 0 :=
    continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  have hd0 : d 0 ≠ 0 := by simp [d]
  have hu : ContinuousAt u 0 :=
    (continuousAt_const.add
      (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).neg.div hd hd0
  have hu0 : -δ < (u 0).im := by
    simpa [u, d] using neg_lt_neg (lt_of_le_of_lt (not_lt.mp hc) hδ)
  have good : ∀ᶠ t in 𝓝 (0 : ℝ), -δ < (u t).im :=
    (Complex.continuous_im.continuousAt.comp hu).eventually (lt_mem_nhds hu0)
  have both := (good.and (hd.eventually_ne hd0)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  obtain ⟨t, ⟨ht, hdt⟩, ht0⟩ := (both.and self_mem_nhdsWithin).exists
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show t ≠ 0 from ht0)
  refine ⟨u t, (t : ℂ)⁻¹, ht, by simp [Complex.inv_im], ?_⟩
  apply mul_left_cancel₀ ht'
  calc
    _ = (c + (t : ℂ) * a) + u t * d t := by
      dsimp [d]
      field_simp
      ring
    _ = _ := by
      rw [show u t * d t = -(c + (t : ℂ) * a) from div_mul_cancel₀ _ hdt]
      ring

variable {V : Type} [DecidableEq V]

private theorem barrierExpansion {f : (V → ℂ) → ℂ} (h : Affine f)
    (i j : V) (z : V → ℂ) (x y : ℂ) :
    f (z + Pi.single i x + Pi.single j y) =
      f z + x * diff i f z + y * (diff j f z + x * diff i (diff j f) z) := by
  rw [h j, h i]
  have step : diff j f (z + Pi.single i x) =
      diff j f z + x * diff i (diff j f) z := by
    unfold diff
    rw [add_right_comm z (Pi.single i x), h i, h i,
      add_right_comm z (Pi.single i 1)]
    unfold diff
    ring
  rw [step]

/-- A nonnegative matching transform in two distinct variables preserves
nonvanishing on the product of open upper half-planes. -/
theorem preserve {f : (V → ℂ) → ℂ} (h : Affine f) (hs : Stable f)
    (i j : V) (hne : i ≠ j) (a : ℝ) (ha : 0 ≤ a) :
    Stable (fun z => f z - (a : ℂ) * diff i (diff j f) z) := by
  intro z hz he
  let D := diff i (diff j f) z
  have hf : f z = (a : ℂ) * D := sub_eq_zero.mp he
  have hD : D ≠ 0 := by
    intro hd
    exact hs z hz (by rw [hf, hd, mul_zero])
  obtain ⟨x, y, hx, hy, e⟩ :=
    barrierZero a ha (diff i f z / D) (diff j f z / D) _ (hz i)
  apply hs (z + Pi.single i x + Pi.single j y)
  · intro k
    by_cases hi : k = i
    · subst k
      simpa [Pi.single_eq_of_ne hne, add_comm] using (neg_lt_iff_pos_add.mp hx)
    by_cases hj : k = j
    · subst k
      simpa [Pi.single_eq_of_ne hi] using add_pos_of_pos_of_nonneg (hz j) hy
    simpa [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj] using hz k
  · rw [barrierExpansion h, hf]
    change (a : ℂ) * D + x * diff i f z + y * (diff j f z + x * D) = 0
    field_simp at e
    exact e

end ConeStability.Ramanujan
