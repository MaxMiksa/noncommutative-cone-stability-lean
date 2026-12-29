import NoncommutativeConeStability.IntervalBound
import NoncommutativeConeStability.SkewTowerLayer
import NoncommutativeConeStability.SkewTowerTransfer

noncomputable section
open Finset
namespace ConeStability.SkewTower
open Center Center.Spectral Expanders Improved Ports

variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A]
variable {V E : Type} [Fintype V] [Fintype E]
variable {X H D : Type*} [NormedAddCommGroup X] [NormedAddCommGroup H]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The return map is required to preserve order only on positive
increments. It need not preserve any chosen Jordan decomposition. -/
def OrderReturn (C : X → Prop) (r : X → selfAdjoint A →L[ℝ] ℝ) : Prop :=
  ∀ a b, C (a - b) → ∀ w, Positive w → r b w ≤ r a w

private theorem upperStep {r : X → selfAdjoint A →L[ℝ] ℝ} {C : X → Prop}
    (ord : OrderReturn C r) (short : ∀ a b, dist (r a) (r b) ≤ dist a b)
    {a b : X} (hab : C (a-b)) {x U : selfAdjoint A} {c u : ℝ}
    (hc : 0 ≤ c) (bn : ‖U‖ ≤ u) (hx : Positive (c • U - x)) :
    r a x - r b x ≤ c * ‖a-b‖ * u := by
  have h := ord a b hab _ hx
  simp only [map_sub, map_smul, smul_eq_mul] at h
  have hd := short a b
  rw [dist_eq_norm, dist_eq_norm] at hd
  have ht : (r a - r b) U ≤ ‖a-b‖ * u :=
    (le_abs_self _).trans (((r a - r b).le_opNorm U).trans
      (mul_le_mul hd bn (norm_nonneg _) (norm_nonneg _)))
  rw [ContinuousLinearMap.sub_apply] at ht
  linarith only [h, mul_le_mul_of_nonneg_left ht hc]

variable {T : Layer V X H D}

theorem jordanSupport (J : Jordan T) {r : X → selfAdjoint A →L[ℝ] ℝ}
    (ord : OrderReturn J.cone r) (short : ∀ a b, dist (r a) (r b) ≤ dist a b)
    {x U : selfAdjoint A} {c h u : ℝ} (hc : 0 < c) (hh : 0 < h) (hu : 0 < u)
    (bn : ‖U‖ ≤ u) (hx : Positive (x + h • U) ∧ Positive (c • U - x))
    (y d : D) :
    r (T.inc y) x - r (T.inc d) x ≤ J.cost c h (y-d) * u := by
  let z := y-d
  let a := T.inc y + J.neg z
  have ep : a - T.inc d = T.inc z + J.neg z := by
    unfold a z
    rw [map_sub]
    abel
  have en : a - T.inc y = J.neg z := add_sub_cancel_left _ _
  have hp := upperStep ord short (a := a) (b := T.inc d)
    (ep.symm ▸ J.posPos z) hc.le bn hx.2
  have hn := upperStep ord short (a := a) (b := T.inc y)
    (en.symm ▸ J.negPos z) hh.le bn
    (show Positive (h • U - -x) by rw [sub_neg_eq_add, add_comm]; exact hx.1)
  rw [ep] at hp
  rw [en, map_neg, map_neg] at hn
  have lp := hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (J.posNorm z) hc.le) hu.le)
  have ln := hn.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (J.negNorm z) hh.le) hu.le)
  change _ ≤ J.cost c h z * u
  unfold Jordan.cost
  linarith only [lp, ln]

variable [Nonempty V] [DecidableEq V] [InnerProductSpace ℝ H]

theorem layerBound (G : Graph V E) (reg : Regular G 16) (hg : Gap G ℝ (16*gap 16))
    (J : Jordan T) (s : smooth T) (r : X → selfAdjoint A →L[ℝ] ℝ)
    (ord : OrderReturn J.cone r) (short : ∀ a b, dist (r a) (r b) ≤ dist a b)
    {c h u : ℝ} (hc : 0 < c) (hh : 0 < h) (le : h ≤ c) (hu : 0 < u)
    {U : selfAdjoint A} (bn : ‖U‖ ≤ u) (x : V → selfAdjoint A)
    (hx : ∑ v, x v = 0) (bounds : ∀ v, Positive (x v + h • U) ∧ Positive (c • U - x v))
    (p : V → X) :
    ∑ v, r (p v) (x v) ≤ price c h * u / 16 * Center.variation G p := by
  have hr : Continuous r :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using short)).continuous
  choose y hy using fun v => approximate T.dense (p v)
  refine extendBound G (fun v a => r a (x v))
    (fun v => hr.clm_apply continuous_const) p (fun n v => T.inc (y v n)) hy fun n => ?_
  let w := fun v => y v n
  obtain ⟨d, hd⟩ := layerCost G reg hg J s hc hh.le le w
  have hz : ∑ v, r (T.inc d) (x v) = 0 := by rw [← map_sum, hx, map_zero]
  change ∑ v, r (T.inc (w v)) (x v) ≤ price c h * u / 16 * Center.variation G (T.inc ∘ w)
  rw [← sub_zero (∑ v, r (T.inc (w v)) (x v)), ← hz, ← sum_sub_distrib]
  refine (sum_le_sum fun v _ => jordanSupport J ord short hc hh hu bn (bounds v) (w v) d).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hd hu.le).trans_eq (by unfold price; ring)

end ConeStability.SkewTower
