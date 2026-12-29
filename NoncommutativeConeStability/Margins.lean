import NoncommutativeConeStability.State

namespace ConeStability
open Effects

theorem geometricMargins :
    let r : ℝ := 1/1000
    let t : ℝ := 2/5
    let l := 1-2*r^2
    let h := 1+4*r^2
    0.86 < 1/(1+t^2*h) ∧
    (1+4*t^2*r+t^4*h)/((1+t^2)*(1+t^2*l^2)) < (7/8)^2 ∧
    (1+t^2*h)*(1+h+4*r)/(4*l^2) < 0.583 ∧
    1-(7:ℝ)/8 = 0.125 ∧ 1.331536 < (20009:ℝ)/15027 ∧ (20009:ℝ)/15027 < 1.331537 := by
  norm_num

theorem ratioBounds :
    391208.835 < 12000000 / (5 * radius 32) ∧
    12000000 / (5 * radius 32) < 391208.845 ∧
    811449.72 < 48000000 / (1 + 30 / gap 16) ∧
    48000000 / (1 + 30 / gap 16) < 811449.73 := by
  have a : 5.56776436 < Real.sqrt 31 ∧ Real.sqrt 31 < 5.56776437 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 31),Real.sqrt_nonneg 31]
  have b : 3.872983346 < Real.sqrt 15 ∧ Real.sqrt 15 < 3.872983347 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15),Real.sqrt_nonneg 15]
  have e : 12000000 / (5 * radius 32) = 600000 * gap 32 := by
    unfold radius
    rw [← mul_div_assoc, div_div_eq_mul_div]
    ring
  have f : 48000000 / (1 + 30 / gap 16) = 48000000 * gap 16 / (gap 16 + 30) := by
    rw [show 1 + 30 / gap 16 = (gap 16 + 30)/gap 16 from by
      rw [add_div,div_self radiusSixteen.1.ne'],div_div_eq_mul_div]
  rw [e,f]
  have hp : 0 < gap 16 + 30 := by linarith [radiusSixteen.1]
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  norm_num [gap]
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem degreeComparison :
    15*scale 16+1 < 19*scale 32+1 ∧ 17*scale 16 < 21*scale 32 := by
  have lo : 6.13 < radius 32 := by
    rw [radius,lt_div_iff₀ radiusThirtyTwo.1]
    have a : 5.567 < Real.sqrt 31 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 31),Real.sqrt_nonneg 31]
    norm_num [gap]
    linarith
  unfold scale
  constructor <;> linarith [radiusSixteen.2]

theorem weightedComparison {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C E : X → Prop} {e : X} {v : X → ℝ} {ε : ℝ}
    (a : ConeData C E) (o : OrderUnit C e) (h : Input E e v ε) (he : 0 ≤ ε)
    (supply : FlowSupply X 4 (radius 16)) :
    WeightedUpper E v ((21*scale 32+3)*ε) := by
  have hr : 1 ≤ radius 16 := by
    rw [radius,le_div_iff₀ radiusSixteen.1]
    unfold gap
    rw [one_mul]
    exact (sub_le_self _ (by positivity)).trans (by norm_num)
  intro ι _ x p hx hp hs
  apply (weighted_bound a o h hr supply ι x p hx hp hs).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ he
  rw [add_comm (radius 16)]
  exact add_le_add degreeComparison.2.le le_rfl

end ConeStability
