import NoncommutativeConeStability.SimplexCone

noncomputable section
namespace ConeStability.SimplexFamily
open SimplexClifford
open scoped RealInnerProductSpace
variable (D : Scheme)

private theorem opposite_norm {i : Bool} {j k m : Vertex D.toParameters} {a b d : ℝ} {z : V D.toParameters}
    (hk : k ≠ m) (hz : z = b • p D (!i) k + d • p D (!i) m - a • p D i j) :
    ‖z‖ ^ 2 = D.q ^ 2 * (b + d - a) ^ 2 +
      D.s ^ 2 * (a ^ 2 + (1-D.t)/2 * (b+d)^2 + (1+D.t)/2 * (b-d)^2) := by
  have rev (r : Vertex D.toParameters) : ⟪p D (!i) r, p D i j⟫ = D.q ^ 2 := by
    rw [real_inner_comm, (p_cross D)]
  rw [hz, norm_sub_sq_real, norm_add_sq_real, inner_add_left]
  simp only [norm_smul, (p_norm D), Real.norm_eq_abs, mul_one, sq_abs,
    real_inner_smul_left, real_inner_smul_right, rev, (p_same D), if_neg hk, D.s_sq]
  ring

/-- The transverse norm controls both the incoming tip weight and the
remaining displacement. The second estimate is uniform in the six examples. -/
private theorem opposite_estimates {a b d h : ℝ}
    (ha : 0 < a) (hh : 0 ≤ h) (hp : h ≤ b + d - a)
    (he : h ^ 2 = D.q ^ 2 * (b + d - a) ^ 2 +
      D.s ^ 2 * (a ^ 2 + (1-D.t)/2 * (b+d)^2 + (1+D.t)/2 * (b-d)^2)) :
    a ≤ (1+D.t)/4 * (b + d) ∧ 0.4 * (b + d) ≤ h := by
  have ht : 0 < b + d := by linarith only [hp,hh,ha]
  have tail := mul_nonneg (sq_nonneg D.s)
    (mul_nonneg (show 0 ≤ 1+D.t by linarith [D.tr.1]) (sq_nonneg (b-d)))
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos (pow_pos D.s_pos 2) ht)
    rw [D.s_sq] at he tail ⊢
    linarith only [he, pow_le_pow_left₀ hh hp 2, tail]
  · apply le_of_not_gt
    intro hlt
    have e : 0.7 ≤ D.s^2 := by nlinarith [D.s_sq,D.qr.1,D.qr.2]
    have m : 0.35 ≤ D.s^2*(1-D.t) := by
      linarith only [mul_le_mul e (show 0.5 ≤ 1-D.t by linarith [D.tr.2])
        (by norm_num) (sq_nonneg D.s)]
    linarith only [he,pow_lt_pow_left₀ hlt hh (by decide : 2 ≠ 0),tail,
      mul_nonneg (sq_nonneg D.q) (sq_nonneg (b+d-a)),mul_nonneg (sq_nonneg D.s) (sq_nonneg a),
      mul_le_mul_of_nonneg_right m (sq_nonneg (b+d)),sq_nonneg (b+d)]

private theorem transverse_zero (i : Bool) (j r t : Vertex D.toParameters) (v w : ℝ) :
    ⟪dir D.toParameters i j, v • p D (!i) r + w • p D (!i) t⟫ = 0 := by
  simp only [p, inner_add_right, real_inner_smul_right, (dir_cross D.toParameters), (dir_axis D.toParameters), mul_zero, add_zero]

private theorem opposite_off_edges {i : Bool} {j k m : Vertex D.toParameters} {a b d : ℝ} {z : V D.toParameters}
    (ha : 0 < a) (ht : 0 < b + d) (hk : k ≠ m)
    (hz : z = b • p D (!i) k + d • p D (!i) m - a • p D i j)
    (u : Bool) (r t : Vertex D.toParameters) (v w : ℝ) :
    z ≠ v • p D u r + w • p D u t := by
  intro e
  rcases show u = i ∨ u = !i by cases i <;> cases u <;> simp with h | h
  · subst u
    have vanish (l : Vertex D.toParameters) : ⟪dir D.toParameters (!i) l, z⟫ = 0 := by
      rw [e]
      simpa only [Bool.not_not] using transverse_zero D (!i) l r t v w
    have cross (l : Vertex D.toParameters) : ⟪dir D.toParameters (!i) l, dir D.toParameters i j⟫ = 0 := by
      rw [real_inner_comm, (dir_cross D.toParameters)]
    have left := vanish k
    have right := vanish m
    simp only [hz, p, inner_sub_right, inner_add_right, real_inner_smul_right,
      (dir_same D.toParameters), (dir_axis D.toParameters), cross, if_true, if_neg hk, if_neg hk.symm] at left right
    linarith only [left,right,mul_pos (mul_pos ht D.s_pos) (show 0 < 1-D.t by linarith [D.tr.2])]
  · subst u
    have vanish : ⟪dir D.toParameters i j, z⟫ = 0 := by rw [e, (transverse_zero D)]
    rw [hz, inner_sub_right, (transverse_zero D)] at vanish
    simp only [p, inner_add_right, real_inner_smul_right, (dir_same D.toParameters), if_true,
      (dir_axis D.toParameters)] at vanish
    linarith only [vanish, mul_pos ha D.s_pos]

private theorem same_lower (i : Bool) (r t : Vertex D.toParameters) :
    -0.332 ≤ ⟪coef D i r, p D i t⟫ := by
  rw [(cp_same D)]
  split
  · have h := (c_range D)
    unfold c at h
    linarith only [h]
  · linarith only [(M_range D)]

theorem opposite {i : Bool} {j k m : Vertex D.toParameters} {a b d : ℝ} {y : X D}
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hk : k ≠ m) (hy : pos y)
    (e : a • ray D i j + y = b • ray D (!i) k + d • ray D (!i) m) :
    a ≤ (1+D.t)/4*(b+d) ∧ (∀ r, T D i r y ≤ size y) ∧ (∀ r, 0 ≤ T D (!i) r y) ∧
    (∀ (u : Bool) (r t : Vertex D.toParameters) (v w : ℝ), 0 ≤ v → 0 ≤ w →
      y ≠ v • ray D u r + w • ray D u t) := by
  have time : y.1 = b + d - a := by
    have h := congrArg Prod.fst e
    change a * 1 + y.1 = b * 1 + d * 1 at h
    linarith only [h]
  have space : y.2 = b • p D (!i) k + d • p D (!i) m - a • p D i j := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm y.2]
    exact congrArg Prod.snd e
  unfold pos at hy
  rw [time] at hy
  obtain ⟨bound, lower⟩ := opposite_estimates D ha (norm_nonneg _) hy (opposite_norm D hk space)
  have ht : 0 < b + d := by linarith only [hy, norm_nonneg y.2, ha]
  have small : a ≤ 3/8*(b+d) := by
    linarith only [bound,mul_le_mul_of_nonneg_right D.tr.2 ht.le]
  refine ⟨bound, ?_, ?_, ?_⟩
  · intro r
    have proj : ⟪coef D i r, y.2⟫ ≤ ‖y.2‖ := by
      rw [space, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, (cp_cross D), (cp_cross D), ← space]
      have e := mul_le_mul_of_nonneg_left (Bq D).2 ht.le
      linarith only [mul_le_mul_of_nonneg_left (same_lower D i r j) ha.le, small, lower, ht,e]
    unfold T size
    linarith only [proj]
  · intro r
    have cross : ⟪coef D (!i) r, p D i j⟫ = D.B*D.q := by
      simpa only [Bool.not_not] using cp_cross D (!i) r j
    unfold T
    rw [time, space, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, cross]
    have e := mul_le_mul_of_nonneg_left (Bq D).2 ha.le
    linarith only [mul_le_mul_of_nonneg_left (same_lower D (!i) r k) hb,
      mul_le_mul_of_nonneg_left (same_lower D (!i) r m) hd, small, ht,e]
  · intro u r t v w _ _ eq
    exact opposite_off_edges D ha ht hk space u r t v w (congrArg Prod.snd eq)
end ConeStability.SimplexFamily
