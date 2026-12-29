import NoncommutativeConeStability.SkewGap

noncomputable section
open Finset Filter Topology
namespace ConeStability.SkewTower
open Center Center.Spectral Expanders Improved Skew

private theorem meanGap {V E : Type} {H : Type*} [Fintype V] [Fintype E] [Nonempty V]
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

private theorem cutBound {R : Type} [Ring R] [StarRing R] {L : Laws R} (a b : Parts L) :
    sqDist L a.u b.u ≤ L.N (a.value - b.value) + L.τ (a.v*a.v) + L.τ (b.v*b.v) := by
  refine (Center.positiveRoot (signData L a.pos b.pos)).trans ?_
  have eq : a.u*a.u - b.u*b.u = (a.value - b.value + a.v*a.v) + -(b.v*b.v) := by
    unfold Parts.value
    abel
  rw [eq]
  refine (L.triangle _ _).trans (add_le_add ((L.triangle _ _).trans ?_) ?_)
  · rw [L.normPos (L.squareOf a.neg)]
  · rw [L.even, L.normPos (L.squareOf b.neg)]

variable {V E : Type} [Fintype V] [Fintype E]
variable {X H D : Type*} [NormedAddCommGroup X] [NormedAddCommGroup H]
    [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Pointwise Jordan data. Only convergence of the positive-root distances
and negative masses is added to the signed truncation laws. -/
structure Jordan (T : Layer V X H D) where
  upper : D → H
  lower : D → H
  root : ∀ z, upper z - lower z = T.root z
  mass : ∀ z, ‖upper z‖^2 + ‖lower z‖^2 = ‖T.inc z‖
  cone : X → Prop
  neg : D → X
  negPos : ∀ z, cone (neg z)
  posPos : ∀ z, cone (T.inc z + neg z)
  negNorm : ∀ z, ‖neg z‖ ≤ ‖lower z‖^2
  posNorm : ∀ z, ‖T.inc z + neg z‖ ≤ ‖upper z‖^2
  upperLimit : letI := T.ring; letI := T.star; ∀ x y, Tendsto (fun n => sqDist T.laws (T.cut x n).u (T.cut y n).u)
    atTop (𝓝 (‖upper x - upper y‖^2))
  lowerLimit : letI := T.ring; letI := T.star; ∀ x, Tendsto (fun n => T.laws.τ ((T.cut x n).v * (T.cut x n).v))
    atTop (𝓝 (‖lower x‖^2))

variable {T : Layer V X H D}

def Jordan.cost (J : Jordan T) (c h : ℝ) (z : D) :=
  c * ‖J.upper z‖^2 + h * ‖J.lower z‖^2

theorem Jordan.distance (J : Jordan T) (x y : D) :
    ‖J.upper x - J.upper y‖^2 ≤ ‖T.inc (x-y)‖ + ‖J.lower x‖^2 + ‖J.lower y‖^2 := by
  letI := T.ring
  letI := T.star
  exact le_of_tendsto_of_tendsto (J.upperLimit x y)
    (((T.normLimit x y).add (J.lowerLimit x)).add (J.lowerLimit y))
    (Eventually.of_forall fun n => cutBound (T.cut x n) (T.cut y n))

variable [Nonempty V] [DecidableEq V] [InnerProductSpace ℝ H]

theorem layerCost (G : Graph V E) (reg : Regular G 16) (hg : Gap G ℝ (16 * gap 16))
    (J : Jordan T) (s : smooth T) {c h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) (hle : h ≤ c)
    (y : V → D) :
    ∃ d : D, ∑ v, J.cost c h (y v - d) ≤
      ((6*c+h)/7)*load 16/16 * Center.variation G (T.inc ∘ y) := by
  obtain ⟨d, hd⟩ := meanZero T.toPower y
  let z := fun v => y v - d
  change ∑ v, T.root (z v) = 0 at hd
  let P := fun v => ‖J.upper (z v)‖^2
  let B := fun v => ‖J.lower (z v)‖^2
  have gapH := hilbertGap G hg H
  have hs : 16 * gap 16 * ((∑ v, P v) + ∑ v, B v) ≤
      factor * Center.variation G (T.inc ∘ y) := by
    have h := gapH (fun v => T.root (z v)) hd
    simp only [T.square, ← J.mass, sum_add_distrib] at h
    refine h.trans ?_
    rw [Center.variation, mul_sum]
    apply sum_le_sum
    intro e _
    simpa only [Function.comp_apply, z, sub_sub_sub_cancel_right, map_sub] using
      limitRoot T s (z (G.src e)) (z (G.dst e))
  have hp : 16 * gap 16 * ((∑ v, P v) - ∑ v, B v) ≤
      Center.variation G (T.inc ∘ y) + 16 * ∑ v, B v := by
    have h := meanGap (H := H) G (by linarith [gapLower] : 0 ≤ 16 * gap 16) gapH
      (fun v => J.upper (z v)) (fun v => J.lower (z v)) (by simp only [J.root, hd])
    refine h.trans ((sum_le_sum fun e _ => J.distance (z (G.src e)) (z (G.dst e))).trans ?_)
    rw [sum_add_distrib, sum_add_distrib, add_assoc, degreeSum G reg (fun v => ‖J.lower (z v)‖^2)]
    norm_num [Center.variation, B, z, map_sub]
  refine ⟨d, ?_⟩
  simp only [Jordan.cost, sum_add_distrib, ← mul_sum]
  exact partitionBound hc hh hle (sum_nonneg fun _ _ => sq_nonneg _) hs hp

end ConeStability.SkewTower
