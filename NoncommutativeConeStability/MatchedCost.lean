import NoncommutativeConeStability.AxisModel

noncomputable section
namespace ConeStability.Two.Matched
open AxisModel
open scoped RealInnerProductSpace

/-- For a short step, the square of twice the first transverse vector minus the second
controls the mixed term in the determinant. -/
theorem transverseCost (x y : V) (a b t : ℝ)
    (hx : ‖x‖^2 ≤ a) (hy : ‖y‖^2 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (eq : t^2 = ‖x-y‖^2 + 3*t*b/2) :
    ‖y - (1-t) • x‖^2 ≤ (t-b+(1-t)*a)*t := by
  have h : 0 ≤ ‖(2 : ℝ) • x - y‖^2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs] at h
  have k : 2*⟪x,y⟫ - (2-t)*‖x‖^2 ≤ (1-t)*a + b/2 := by
    linarith only [h, hy, mul_le_mul_of_nonneg_left hx ht,
      mul_le_mul_of_nonneg_right ht' (show 0 ≤ a by linarith [sq_nonneg ‖x‖])]
  rw [norm_sub_sq_real] at eq
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm x y,
    Real.norm_eq_abs, mul_pow, sq_abs]
  linarith only [eq, mul_le_mul_of_nonneg_left k ht]

/-- The boundary equation for the merged leaf bounds its excess H without division
by the diagonal gap. The split at b*t includes the case of a vanishing gap. -/
theorem excessCost (H b g f t : ℝ)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hg : 0 ≤ g) (hf : g ≤ f)
    (ht' : t ≤ 1/2) (h : 0 ≤ H) (hg' : g ≤ 1)
    (eq : (H+b)*(H+(1-t)*g) = b*f) :
    H^2 ≤ b*(f-g+t^2) := by
  rcases le_total H (b*t) with e|e
  · have hs := mul_self_le_mul_self h e
    linarith only [hs, mul_nonneg hb (sub_nonneg.mpr hf),
      mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb')) (sq_nonneg t)]
  · have k := mul_le_mul_of_nonneg_right e (mul_nonneg (show 0 ≤ 1-t by linarith) hg)
    linarith only [eq,k,mul_nonneg hb h,
      mul_nonneg (mul_nonneg hb (sq_nonneg t)) (sub_nonneg.mpr hg')]

/-- Two supporting lines for the square roots give a bound affine in each sample
separately. Here r is squared distance, c is the inner product, and g and f are
the ordered diagonal gaps. The last term is symmetric under exchange. -/
theorem affineCost (a b g f R H r c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hf : g ≤ f) (hf' : f ≤ 1)
    (hR : R^2 = r + 9*b^2/16) (hH : H^2 ≤ b*(f-g+r+3*b/4))
    (hr : r ≤ a+b-b^2-2*c) :
    1 + H + 2/3*((3+g)*(R+3*b/4)+a-b) ≤
      1.1482 + 17.06*(a+b) - (869/36)*c + 0.005*((1-g)+(1-f)-2*(1-g)*(1-f)) := by
  have h₁ : H ≤ 3.6*b + 5/72*(f-g+r+3*b/4) := by
    rcases hb.eq_or_lt with e|e
    · subst b
      have hz : H = 0 := by nlinarith [sq_nonneg H]
      linarith only [hz,hR,hf,sq_nonneg R]
    apply le_of_mul_le_mul_left _ e
    linarith only [hH,sq_nonneg (H-7.2*b)]
  have h₂ : 2/3*(3+g)*R ≤ 12*R^2 + (16-7*(f-g))/108 := by
    linarith only [sq_nonneg (36*R-(3+g)),mul_nonneg hg (show 0 ≤ 1-g by linarith),hf']
  linarith only [h₁,h₂,hR,hr,ha,hb,hf,sq_nonneg b,
    mul_nonneg hb (show 0 ≤ 1-g by linarith),mul_nonneg hg (sub_nonneg.mpr hf')]

end ConeStability.Two.Matched
