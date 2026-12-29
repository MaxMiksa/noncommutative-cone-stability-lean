import NoncommutativeConeStability.MatchedPair

noncomputable section
namespace ConeStability.Two.Pairing
open AxisModel
open scoped RealInnerProductSpace

/-- The larger root is monotone in the linear coefficient, even for negative drift. -/
theorem step (r d b : ℝ) (hr : 0 ≤ r) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.sqrt (r + (d/2)^2) + d/2 ∧
      t^2 = r + t * min d (3*b/2) ∧ (t = 0 → r = 0 ∧ d ≤ 0 ∨ r = 0 ∧ b ≤ 0) := by
  let c := min d (3*b/2)
  let u := Real.sqrt (r + (c/2)^2)
  let t := u + c/2
  have hu : u^2 = r + (c/2)^2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ u := Real.sqrt_nonneg _
  have ht : 0 ≤ t := by unfold t; nlinarith only [hn,hr,hu]
  have eq : t^2 = r + t*c := by unfold t; linarith only [hu]
  refine ⟨t,ht,?_,eq,?_⟩
  · have h := mul_le_mul_of_nonneg_left (show c ≤ d from min_le_left _ _) ht
    have e := Real.sq_sqrt (show 0 ≤ r + (d/2)^2 by positivity)
    have bound : t-d/2 ≤ Real.sqrt (r + (d/2)^2) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [e,sub_sq,eq]
      rw [show 2*t*(d/2) = t*d by ring,add_sub_assoc]
      exact add_le_add (add_le_of_nonpos_right (sub_nonpos.mpr h)) le_rfl
    linarith only [bound]
  · intro hz
    rw [hz] at eq
    have he : r = 0 := by linarith only [eq]
    have hc : min d (3*b/2) ≤ 0 := by
      change c ≤ 0
      unfold t at hz
      linarith
    rcases min_le_iff.mp hc with h|h
    · exact Or.inl ⟨he,h⟩
    · exact Or.inr ⟨he,by linarith⟩

/-- Two different squares control the two possible branches of the drift. -/
theorem determinant (x y : V) (a b t : ℝ)
    (hx : ‖x‖^2 ≤ a) (hy : ‖y‖^2 ≤ b) (ht : 0 ≤ t) (hs : t ≤ 1/2)
    (eq : t^2 = ‖x-y‖^2 + t * min (25*b/24 + 3*⟪x,y⟫/2) (3*b/2)) :
    ‖y - (1-t) • x‖^2 ≤ (t-b+(1-t)*a)*t := by
  have aux (k : ℝ) : 0 ≤ k^2*‖x‖^2 - 2*k*⟪x,y⟫ + ‖y‖^2 := by
    have h := sq_nonneg ‖k • x - y‖
    rw [norm_sub_sq_real,norm_smul,real_inner_smul_left,Real.norm_eq_abs,mul_pow,sq_abs] at h
    linarith only [h]
  have h : b + 2*⟪x,y⟫ - (2-t)*‖x‖^2 - (1-t)*a ≤
      min (25*b/24 + 3*⟪x,y⟫/2) (3*b/2) := by
    have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-t by linarith)
    have h₂ := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖x‖)
    apply le_min
    · linarith only [aux 6,hy,h₁,h₂,sq_nonneg ‖x‖]
    · linarith only [aux 2,hy,h₁,h₂]
  rw [norm_sub_sq_real] at eq
  rw [norm_sub_sq_real,norm_smul,real_inner_smul_right,real_inner_comm x y,
    Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [eq,mul_le_mul_of_nonneg_left h ht]

theorem drift (x y : V) (a b : ℝ)
    (hx : a^2 + ‖x‖^2 ≤ a) (hy : b^2 + ‖y‖^2 ≤ b) :
    ‖x-y‖^2 + ((25*b/24 + 3*⟪x,y⟫/2)/2)^2 ≤ a+b-2*⟪x,y⟫ ∧
    |⟪x,y⟫| ≤ (a+b)/2 := by
  have h := sq_nonneg ‖x-y‖
  have k := sq_nonneg ‖x+y‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real] at k
  have hc : |⟪x,y⟫| ≤ (a+b)/2 := by
    rw [abs_le]
    constructor <;> linarith only [h,k,hx,hy,sq_nonneg a,sq_nonneg b]
  have hb : 0 ≤ b := by linarith only [hy,sq_nonneg b,sq_nonneg ‖y‖]
  have hd : |(25*b/24 + 3*⟪x,y⟫/2)/2| ≤ 3*a/8+43*b/48 := by
    rw [abs_le] at hc ⊢
    constructor <;> linarith only [hc,hb]
  have he := mul_self_le_mul_self (abs_nonneg _) hd
  rw [← sq, sq_abs] at he
  refine ⟨?_,hc⟩
  rw [norm_sub_sq_real]
  linarith only [he,hx,hy,sq_nonneg (43*a-18*b),sq_nonneg a,sq_nonneg b]

/-- Supporting quadratics are applied before averaging. The signed cross term
is retained; the remaining expression is affine in each leaf separately. -/
theorem affineCost (a b g f R H r c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hf : g ≤ f) (hf' : f ≤ 1)
    (hR : R^2 = r + ((25*b/24 + 3*c/2)/2)^2)
    (hH : H^2 ≤ b*(f-g+r+3*b/4))
    (hr : r + ((25*b/24 + 3*c/2)/2)^2 ≤ a+b-2*c) (hc : |c| ≤ (a+b)/2)
    (hn : 0 ≤ r) :
    1 + H + 2/3*((3+g)*(R+(25*b/24 + 3*c/2)/2)+a-b) ≤
      1.1512 + 15.65*(a+b) - 21.943*c - 0.033075*((1-g)+(1-f)) +
        0.053425*((1-g)+(1-f)-2*(1-g)*(1-f)) := by
  have h₁ : H ≤ 2.891*b + 0.0865*(f-g+r+3*b/4) := by
    have hp : 0 ≤ f-g+r+3*b/4 := by linarith only [hf,hn,hb]
    rcases hb.eq_or_lt with e|e
    · subst b
      have hz : H = 0 := by nlinarith only [hH,sq_nonneg H]
      linarith only [hz,hp]
    apply le_of_mul_le_mul_left _ e
    linarith only [hH,sq_nonneg (H-5.782*b),mul_nonneg e.le hp]
  have hg' : g ≤ 1 := hf.trans hf'
  have h₂ : 2/3*(3+g)*R ≤ 11.76*R^2 + 0.00945*(9+7*g) := by
    linarith only [sq_nonneg (3+g-35.28*R),mul_nonneg hg (sub_nonneg.mpr hg'),hg]
  have h₃ : (g-1/2)*c ≤ (a+b)/4 := by
    have k : |g-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    apply (le_abs_self _).trans
    rw [abs_mul]
    linarith only [mul_le_mul k hc (abs_nonneg c) (by norm_num)]
  linarith only [ha,hb,h₁,h₂,h₃,hR,hr,sq_nonneg ((25*b/24 + 3*c/2)/2),
    mul_nonneg hb (sub_nonneg.mpr hg'),mul_nonneg hg (sub_nonneg.mpr hf')]

end ConeStability.Two.Pairing
