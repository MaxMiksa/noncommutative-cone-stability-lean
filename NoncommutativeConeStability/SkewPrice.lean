import NoncommutativeConeStability.PortCone

namespace ConeStability.Ports
open Improved

theorem packetSum {b c h f : ℝ} (hc : 0 < c) (hh : 0 < h) (ef : f = b/h) :
    (1-f)+f*c/(c+h)+b/(c+h)=1 ∧ (f*c/(c+h))*h = (b/(c+h))*c := by
  have hs := add_pos hc hh
  subst f
  constructor <;> field_simp <;> ring

/-- The tangent at zero dominates the coefficient in both regimes. -/
private theorem packetSlope {b c h f : ℝ} (ec : c = 1-b)
    (eh : h = max b (7/40)) (ef : f = b/h) :
    (7+f)*((6*c+h)/7) ≤ 247/40 - 47/49*b := by
  subst c f h
  rcases le_total b (7/40) with h | h
  · rw [max_eq_right h]
    linarith [sq_nonneg b]
  · have hb : 0 < b := by linarith
    rw [max_eq_left h, div_self hb.ne']
    linarith

private theorem packetCost {b c h f : ℝ} (hb : 0 ≤ b) (ec : c = 1-b)
    (eh : h = max b (7/40)) (ef : f = b/h) :
    (7+f)*price c h + 4*b ≤ 247/40*load 16 := by
  have hl : 0 ≤ load 16 := by linarith [lowerLoad]
  have ht := mul_le_mul_of_nonneg_right (packetSlope ec eh ef) hl
  unfold price
  linarith [mul_le_mul_of_nonneg_left lowerLoad.le hb]

theorem packetPrice {b c h f u δ : ℝ} (hb : 0 ≤ b) (half : b ≤ 1/2)
    (ec : c = 1-b) (eh : h = max b (7/40)) (ef : f = b/h)
    (hu : 0 < u) (hd : 0 ≤ δ) :
    let R := price c h * u
    (1-f)*(7*R*δ) + (f*c/(c+h))*((8*R+2*h*u)*δ) + (b/(c+h))*((8*R+2*c*u)*δ) ≤
      (247/40*load 16)*δ*u := by
  have hc : 0 < c := by linarith
  have hh : 0 < h := by rw [eh]; exact lt_max_of_lt_right (by norm_num)
  let p := f*c/(c+h)
  let q := b/(c+h)
  obtain ⟨hs, he⟩ := packetSum hc hh ef
  have hp : p + q = f := by unfold p q; linarith
  have ht : q*c ≤ b := by
    unfold q
    rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hc hh)]
    linarith [mul_nonneg hb hh.le]
  have hcost : (1-f)*7*price c h + (p+q)*(8*price c h) + 2*(p*h+q*c) ≤
      247/40*load 16 := by
    change p*h = q*c at he
    rw [hp, he]
    linarith only [ht, packetCost hb ec eh ef]
  dsimp only
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost hd) hu.le)
  unfold p q
  ring

end ConeStability.Ports
