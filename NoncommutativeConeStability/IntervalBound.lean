import NoncommutativeConeStability.Packets
import NoncommutativeConeStability.Skew
import NoncommutativeConeStability.SkewCriterion
import NoncommutativeConeStability.SkewPrice
import NoncommutativeConeStability.AllOrders

noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports
open Center Expanders Effects Improved
variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {F : selfAdjoint A → ℝ} {δ c h R u : ℝ}

theorem cone (oracle : IntervalCenter A) :
    ConeBound (Positive (A := A)) (247/40*load 16) := by
  intro F δ hd hom add
  have hp := load_pos (by norm_num : (2:ℝ) < 16)
  apply coneCriterion (by positivity) F hom
  intro I _ x y hx hy eq norm half
  let b := ∑ i, ‖y i‖
  let c := 1-b
  let h := max b (7/40)
  let f := b/h
  have hb : 0 ≤ b := sum_nonneg (fun _ _ => norm_nonneg _)
  have hb' : b ≤ 1/2 := half
  have hc : 0 < c := by unfold c;linarith
  have hh : 0 < h := lt_max_of_lt_right (by norm_num)
  have hl : h ≤ c := max_le (by unfold c;linarith) (by unfold c;linarith)
  have hf : 0 ≤ f := div_nonneg hb hh.le
  have h1 : f ≤ 1 := (div_le_one hh).mpr (le_max_left _ _)
  have cx : ∑ i, ‖x i‖ = c := eq_sub_of_add_eq norm
  obtain ⟨sum,off⟩ := packetSum hc hh (show f = b/h from rfl)
  have upper (u : ℝ) (hu : 1 < u) : |(∑ i, F (x i)) - ∑ i, F (y i)| ≤
      247/40*load 16*δ*u :=
    (packet oracle add hom hd x y hx hy eq hc hh hl hf h1 cx rfl sum off hu).trans
      (packetPrice hb hb' rfl rfl rfl (by linarith) hd)
  have ct : Continuous (fun u : ℝ => 247/40*load 16*δ*u) := by fun_prop
  have lim := (ct.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto
  simp only [mul_one] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun u hu => upper u hu)

open Trees
open scoped Matrix.L2OpNorm ComplexOrder Matrix
local instance finiteAlgebra (n : ℕ) : CStarAlgebra (Mat n) := densityMatrixAlgebra n

theorem matrixInterval (n : ℕ) [NeZero n] : IntervalCenter (Mat n) := by
  intro V I _ _ _ _ G reg hg c h u hc hh le hu U _ bn x hx ord φ
  have pu := ((algebra_order_unit (A := Mat n)).ball U u |>.mp bn).2
  have b (v) : -((h*u) • (1 : selfAdjoint (Mat n))) ≤ x v ∧
      x v ≤ (c*u) • (1 : selfAdjoint (Mat n)) := by
    have a := pos_add (ord v).1 (scalePos hh.le pu)
    have d := pos_add (ord v).2 (scalePos hc.le pu)
    rw [show x v + h • U + h • (u • (1 : selfAdjoint (Mat n)) - U) =
      x v + (h*u) • (1 : selfAdjoint (Mat n)) by module] at a
    rw [show c • U - x v + c • (u • (1 : selfAdjoint (Mat n)) - U) =
      (c*u) • (1 : selfAdjoint (Mat n)) - x v by module] at d
    exact ⟨neg_le_iff_add_nonneg.mpr a,sub_nonneg.mp d⟩
  have z := Skew.dualBound G reg hg (mul_pos hc hu) (mul_pos hh hu).le
    (mul_le_mul_of_nonneg_right le hu.le) x hx b φ
  unfold price
  exact z.trans_eq (by ring)

end ConeStability.Ports
