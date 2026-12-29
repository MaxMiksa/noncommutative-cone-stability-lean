import NoncommutativeConeStability.Axis

noncomputable section
namespace ConeStability.Two.Envelope

private theorem interpolate {l h x a b : ℝ} (lo : l ≤ x) (hi : x ≤ h)
    (left : a*l ≤ b) (right : a*h ≤ b) : a*x ≤ b := by
  rcases le_total 0 a with hp|hp
  · exact (mul_le_mul_of_nonneg_left hi hp).trans right
  · exact (mul_le_mul_of_nonpos_left lo hp).trans left

/-- With both budget coefficients fixed, the expression for fixed chord
and lift parameters is affine in the two diagonal deficits. This is the
upper edge of the resulting trapezoid. -/
private def edge (g j k : ℝ) : Prop :=
  ∀ R t z : ℝ, 0 ≤ t → t < 1 → z*(1-t) = t →
    (2+2*g/3)*R + (1+k)*(1-g/2)*t - k*z ≤
      (12-j)*R^2 + 0.146 + 0.022*(1-g)

private theorem endpoint (g j k T B X : ℝ)
    (hj : 0 < 12-j) (hT : 4*(12-j)*T = (2+2*g/3)^2)
    (hB : B = 0.146 + 0.022*(1-g) - T)
    (hX : X = (1+k)*(1-g/2))
    (hx : 0 < X) (cert : (X-k+B)^2 ≤ 4*X*B) : edge g j k := by
  intro R t z _ ht hz
  have first : (2+2*g/3)*R ≤ (12-j)*R^2 + T := by
    apply le_of_mul_le_mul_left _ hj
    linarith only [hT,sq_nonneg (2*(12-j)*R-(2+2*g/3))]
  have second : X*t-k*z ≤ B := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ht)
    apply le_of_mul_le_mul_left _ hx
    linarith only [cert,sq_nonneg (2*X*t-(X-k+B)),
      congrArg (fun v : ℝ => X*k*v) hz]
  rw [hX] at second
  linarith only [first,second,hB]

private theorem strip (l h j k g f R t z : ℝ)
    (lo : l ≤ g) (hi : g ≤ h) (hg : 0 ≤ g) (gf : g ≤ f) (hf : f ≤ 1)
    (hk : 1 ≤ k) (ht : 0 ≤ t) (ht' : t < 1) (hz : z*(1-t) = t)
    (base : (2+2*h/3)*R ≤ (12-j)*R^2 + 0.146)
    (hr : 0 ≤ R) (left : edge l j k) (right : edge h j k) :
    (2+2*g/3)*R + (1+k)*(f-g/2)*t - k*f*z ≤
      (12-j)*R^2 + 0.146 + 0.022*(f-g) := by
  have hz' : t ≤ z := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ht')
    rw [hz]
    linarith only [sq_nonneg t]
  have diag : (1+k)*(g-g/2)*t ≤ k*g*z := by
    linarith only [mul_le_mul_of_nonneg_left hz' (show 0 ≤ k*g from
      mul_nonneg (by linarith) hg),mul_le_mul_of_nonneg_right hk (mul_nonneg hg ht)]
  have top : (2*R/3-(1+k)*t/2+0.022)*g ≤
      (12-j)*R^2 + 0.168 - 2*R - (1+k)*t + k*z := by
    apply interpolate lo hi
    · linarith only [left R t z ht ht' hz]
    · linarith only [right R t z ht ht' hz]
  have mid : ((1+k)*t-k*z-0.022)*f ≤
      (12-j)*R^2+0.146-0.022*g-(2+2*g/3)*R+(1+k)*g*t/2 := by
    apply interpolate gf hf
    · linarith only [base,diag,mul_le_mul_of_nonneg_right hi hr]
    · linarith only [top]
  linarith only [mid]

/-- Parametrize the lift by its fraction of the available diagonal gap.
The auxiliary variable represents the odds of that fraction. -/
private theorem liftParam (g f H b k : ℝ)
    (hg : 0 ≤ g) (hb : 0 ≤ b) (hk : 1 ≤ k)
    (hH : 0 ≤ H) (cost : H*(H+g/2) ≤ b*(f-g/2-H)) :
    ∃ t z : ℝ, 0 ≤ t ∧ t < 1 ∧ z*(1-t) = t ∧
      H-k*b ≤ (1+k)*(f-g/2)*t-k*f*z := by
  rcases hH.eq_or_lt with he|hp
  · exact ⟨0,0,by norm_num,by norm_num,by norm_num,by
      linarith only [he,mul_nonneg (show 0 ≤ k by linarith) hb]⟩
  have pos : 0 < f-g/2-H := pos_of_mul_pos_right
    ((mul_pos hp (show 0 < H+g/2 by linarith)).trans_le cost) hb
  have p : 0 < f-g/2 := by linarith
  let t := H/(f-g/2)
  let z := H/(f-g/2-H)
  have et : (f-g/2)*t = H := mul_div_cancel₀ _ p.ne'
  have ez : z*(f-g/2-H) = H := div_mul_cancel₀ _ pos.ne'
  refine ⟨t,z,div_nonneg hH p.le,(div_lt_one p).mpr (by linarith),?_,?_⟩
  · apply mul_left_cancel₀ p.ne'
    linarith only [et,ez,congrArg (fun v : ℝ => z*v) et]
  · have v : f*z ≤ H+b := by
      apply le_of_mul_le_mul_right _ pos
      linarith only [cost,congrArg (fun v : ℝ => f*v) ez]
    linarith only [et,congrArg (fun v : ℝ => k*v) et,
      mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ k)]

/-- The closed form of the lift penalty. The strip proof below keeps its
rational parameter instead of estimating square roots numerically. -/
def liftPenalty (g f k : ℝ) : ℝ :=
  (max (Real.sqrt ((1+k)*(f-g/2))-Real.sqrt (k*f)) 0)^2

private theorem penaltySupport (g f k t z : ℝ)
    (hg : 0 ≤ g) (gf : g ≤ f) (hk : 1 ≤ k)
    (ht : 0 ≤ t) (ht' : t < 1) (hz : z*(1-t) = t) :
    (1+k)*(f-g/2)*t-k*f*z ≤ liftPenalty g f k := by
  let x := Real.sqrt ((1+k)*(f-g/2))
  let y := Real.sqrt (k*f)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have ex : x^2 = (1+k)*(f-g/2) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have ey : y^2 = k*f := Real.sq_sqrt (mul_nonneg (by linarith) (hg.trans gf))
  change _ ≤ (max (x-y) 0)^2
  rw [← ex,← ey]
  rcases le_total x y with h|h
  · have htz : t ≤ z := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr ht')
      rw [hz]
      linarith only [sq_nonneg t]
    have p : x^2 ≤ y^2 := by linarith only [mul_self_le_mul_self hx h]
    linarith only [mul_le_mul_of_nonneg_right p ht,
      mul_le_mul_of_nonneg_left htz (sq_nonneg y),sq_nonneg (max (x-y) 0)]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ht')
    linarith only [sq_nonneg (x*(1-t)-y),congrArg (fun u => y^2*u) hz]

theorem liftConjugate (g f H b k : ℝ)
    (hg : 0 ≤ g) (gf : g ≤ f) (hb : 0 ≤ b) (hk : 1 ≤ k)
    (hH : 0 ≤ H) (cost : H*(H+g/2) ≤ b*(f-g/2-H)) :
    H-k*b ≤ liftPenalty g f k := by
  obtain ⟨t,z,ht,ht',hz,h⟩ := liftParam g f H b k hg hb hk hH cost
  exact h.trans (penaltySupport g f k t z hg gf hk ht ht' hz)

/-- The independent quadratic and lift charges for a chosen allocation. -/
def charge (g f j : ℝ) :=
  (2+2*g/3)^2/(4*(12-j))+liftPenalty g f (1+j*(1-g))

theorem allocated (g f R H b w j : ℝ)
    (hg : 0 ≤ g) (gf : g ≤ f) (hf : f ≤ 1)
    (hb : 0 ≤ b) (hw : R^2 ≤ w) (bw : (1-g)*b ≤ w)
    (hH : 0 ≤ H) (cost : H*(H+g/2) ≤ b*(f-g/2-H)) (hj : 0 ≤ j) (hj' : j < 12) :
    (2+2*g/3)*R+H ≤ 12*w+b+charge g f j := by
  have p : 0 < 4*(12-j) := by linarith
  have q : (2+2*g/3)*R-(12-j)*R^2 ≤ (2+2*g/3)^2/(4*(12-j)) := by
    apply (le_div_iff₀ p).mpr
    linarith only [sq_nonneg (2*(12-j)*R-(2+2*g/3))]
  have hk : 1 ≤ 1+j*(1-g) :=
    le_add_of_nonneg_right (mul_nonneg hj (sub_nonneg.mpr (gf.trans hf)))
  unfold charge
  linarith only [q,liftConjugate g f H b _ hg gf hb hk hH cost,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hj'.le),
    mul_le_mul_of_nonneg_left bw hj]

/-- No single real allocation works throughout the strip. This obstructs
only the split charge, not the joint spectral inequality. -/
theorem noFixedAllocation (j : ℝ) (hj : 0 ≤ j) (hj' : j < 12) :
    0.168 < charge 0 1 j ∨ 0.146 < charge 0.95 0.95 j := by
  have p : 0 < 4*(12-j) := by linarith
  unfold charge
  rcases le_total j 0.5 with h|h
  · left
    have low := penaltySupport 0 1 (1+j*(1-0)) (1/4) (1/3)
      le_rfl (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    have tree : 1/12 ≤ (2+2*(0:ℝ)/3)^2/(4*(12-j)) := by
      apply (le_div_iff₀ p).mpr
      linarith
    linarith only [low,tree,h]
  · right
    apply lt_add_of_lt_of_nonneg _ (sq_nonneg _)
    apply (lt_div_iff₀ p).mpr
    linarith

private theorem interval (l h j k g f R H b w : ℝ)
    (lo : l ≤ g) (hi : g ≤ h) (hg : 0 ≤ g) (gf : g ≤ f) (hf : f ≤ 1)
    (hb : 0 ≤ b) (hr : 0 ≤ R) (hw : R^2 ≤ w) (bw : (1-g)*b ≤ w)
    (hH : 0 ≤ H) (cost : H*(H+g/2) ≤ b*(f-g/2-H))
    (hj : 0 ≤ j) (hk : 1 ≤ k) (eq : k = 1+j*(1-h))
    (c : (2+2*h/3)^2 ≤ 4*(12-j)*0.146) (left : edge l j k) (right : edge h j k)
    (strict : 0 < 12-j) :
    (2+2*g/3)*R + H ≤ 12*w+b+0.146+0.022*(f-g) := by
  obtain ⟨t,z,ht,ht',hz,hz'⟩ := liftParam g f H b k hg hb hk hH cost
  have base : (2+2*h/3)*R ≤ (12-j)*R^2+0.146 := by
    apply le_of_mul_le_mul_left _ strict
    linarith only [c,sq_nonneg (2*(12-j)*R-(2+2*h/3))]
  have small : (1-h)*b ≤ w := by linarith only [bw,mul_le_mul_of_nonneg_right hi hb]
  linarith only [strip l h j k g f R t z lo hi hg gf hf hk ht ht' hz base hr left right,
    hz',mul_le_mul_of_nonneg_left hw strict.le,mul_le_mul_of_nonneg_left small hj,
    congrArg (fun v : ℝ => v*b) eq]

private theorem certify (g j k : ℝ)
    (hj : 0 < 12-j)
    (hx : 0 < (1+k)*(1-g/2))
    (cert : let X := (1+k)*(1-g/2)
            let B := 0.146+0.022*(1-g)-(2+2*g/3)^2/(4*(12-j))
            (X-k+B)^2 ≤ 4*X*B) : edge g j k := by
  exact endpoint g j k ((2+2*g/3)^2/(4*(12-j))) _ _ hj
    (mul_div_cancel₀ _ (by positivity)) rfl rfl hx cert

set_option maxHeartbeats 1500000 in
/-- On each closed strip, reserve a fixed fraction of the quadratic budget
for the smaller diagonal deficit. The lower edge and both endpoints of the
upper edge certify the whole strip, without any rounding of the inputs. -/
theorem spectral (g f R H b w : ℝ)
    (hg : 0 ≤ g) (gf : g ≤ f) (hf : f ≤ 1)
    (hb : 0 ≤ b) (hr : 0 ≤ R) (hw : R^2 ≤ w) (bw : (1-g)*b ≤ w)
    (hH : 0 ≤ H) (cost : H*(H+g/2) ≤ b*(f-g/2-H)) (cut : g ≤ 0.96) :
    (2+2*g/3)*R + H ≤ 12*w+b+0.146+0.022*(f-g) := by
  rcases le_total g 0.03 with upper|lower3
  · apply interval 0 0.03 3 3.91 g f R H b w hg upper hg gf hf hb hr hw bw hH cost
    all_goals try apply certify
    all_goals norm_num
  rcases le_total g 0.14 with upper|lower14
  · apply interval 0.03 0.14 2.85 3.451 g f R H b w lower3 upper hg gf hf hb hr hw bw hH cost
    all_goals try apply certify
    all_goals norm_num
  rcases le_total g 0.4 with upper|lower40
  · apply interval 0.14 0.4 2.55 2.53 g f R H b w lower14 upper hg gf hf hb hr hw bw hH cost
    all_goals try apply certify
    all_goals norm_num
  rcases le_total g 0.68 with upper|lower68
  · apply interval 0.4 0.68 1.5 1.48 g f R H b w lower40 upper hg gf hf hb hr hw bw hH cost
    all_goals try apply certify
    all_goals norm_num
  · apply interval 0.68 0.96 0 1 g f R H b w lower68 cut hg gf hf hb hr hw bw hH cost
    all_goals try apply certify
    all_goals norm_num

end ConeStability.Two.Envelope
