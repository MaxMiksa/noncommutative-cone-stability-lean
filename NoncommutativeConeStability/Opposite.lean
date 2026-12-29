import NoncommutativeConeStability.SpinGram
import NoncommutativeConeStability.SpinBounds

noncomputable section
namespace ConeStability.Spin
open scoped RealInnerProductSpace

private theorem opposite_norm {i : Bool} {j k m : Fin 3} {a b d : ℝ} {z : V}
    (hk : k ≠ m) (hz : z = b • p (!i) k + d • p (!i) m - a • p i j) :
    ‖z‖ ^ 2 = q ^ 2 * (b + d - a) ^ 2 +
      s ^ 2 * (a ^ 2 + (b + d) ^ 2 / 4 + 3 * (b - d) ^ 2 / 4) := by
  have rev (r : Fin 3) : ⟪p (!i) r, p i j⟫ = q ^ 2 := by
    rw [real_inner_comm, p_cross]
  rw [hz, norm_sub_sq_real, norm_add_sq_real, inner_add_left]
  simp only [norm_smul, p_norm, Real.norm_eq_abs, mul_one, sq_abs,
    real_inner_smul_left, real_inner_smul_right, rev, p_same, if_neg hk, s_sq]
  ring

private theorem opposite_estimates {a b d h : ℝ}
    (ha : 0 < a) (hh : 0 ≤ h) (hp : h ≤ b + d - a)
    (he : h ^ 2 = q ^ 2 * (b + d - a) ^ 2 +
      s ^ 2 * (a ^ 2 + (b + d) ^ 2 / 4 + 3 * (b - d) ^ 2 / 4)) :
    a ≤ 3/8 * (b + d) ∧ 0.4 * (b + d) ≤ h := by
  rw [s_sq, q] at he
  have ht : 0 < b + d := by linarith only [hp, hh, ha]
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith only [he, pow_le_pow_left₀ hh hp 2, sq_nonneg (b - d)]
  · by_contra! hlt
    linarith only [he, pow_lt_pow_left₀ hlt hh (by decide : 2 ≠ 0),
      sq_nonneg (b + d - a), sq_nonneg a, sq_nonneg (b - d), sq_nonneg (b + d)]

private theorem transverse_zero (i : Bool) (j r t : Fin 3) (v w : ℝ) :
    ⟪dir i j, v • p (!i) r + w • p (!i) t⟫ = 0 := by
  simp only [p, inner_add_right, real_inner_smul_right, dir_cross, dir_axis, mul_zero, add_zero]

private theorem opposite_off_edges {i : Bool} {j k m : Fin 3} {a b d : ℝ} {z : V}
    (ha : 0 < a) (ht : 0 < b + d) (hk : k ≠ m)
    (hz : z = b • p (!i) k + d • p (!i) m - a • p i j)
    (u : Bool) (r t : Fin 3) (v w : ℝ) :
    z ≠ v • p u r + w • p u t := by
  intro e
  rcases show u = i ∨ u = !i by cases i <;> cases u <;> simp with h | h
  · subst u
    have vanish (l : Fin 3) : ⟪dir (!i) l, z⟫ = 0 := by
      rw [e]
      simpa only [Bool.not_not] using transverse_zero (!i) l r t v w
    have cross (l : Fin 3) : ⟪dir (!i) l, dir i j⟫ = 0 := by
      rw [real_inner_comm, dir_cross]
    have left := vanish k
    have right := vanish m
    simp only [hz, p, inner_sub_right, inner_add_right, real_inner_smul_right,
      dir_same, dir_axis, cross, if_true, if_neg hk, if_neg hk.symm] at left right
    linarith only [left, right, mul_pos ht s_pos]
  · subst u
    have vanish : ⟪dir i j, z⟫ = 0 := by rw [e, transverse_zero]
    rw [hz, inner_sub_right, transverse_zero] at vanish
    simp only [p, inner_add_right, real_inner_smul_right, dir_same, if_true,
      dir_axis] at vanish
    linarith only [vanish, mul_pos ha s_pos]

private theorem same_lower (i : Bool) (r t : Fin 3) :
    -0.33 ≤ ⟪coef i r, p i t⟫ := by
  rw [cp_same]
  split
  · unfold B q
    linarith only [As_range]
  · linarith only [M_range]

theorem opposite {i : Bool} {j k m : Fin 3} {a b d : ℝ} {y : X}
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hk : k ≠ m) (hy : pos y)
    (e : a • ray i j + y = b • ray (!i) k + d • ray (!i) m) :
    a ≤ 3/8*(b+d) ∧ (∀ r, T i r y ≤ size y) ∧ (∀ r, 0 ≤ T (!i) r y) ∧
    (∀ (u : Bool) (r t : Fin 3) (v w : ℝ), 0 ≤ v → 0 ≤ w →
      y ≠ v • ray u r + w • ray u t) := by
  have time : y.1 = b + d - a := by
    have h := congrArg Prod.fst e
    change a * 1 + y.1 = b * 1 + d * 1 at h
    linarith only [h]
  have space : y.2 = b • p (!i) k + d • p (!i) m - a • p i j := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact congrArg Prod.snd e
  unfold pos at hy
  rw [time] at hy
  obtain ⟨bound, lower⟩ := opposite_estimates ha (norm_nonneg _) hy (opposite_norm hk space)
  have ht : 0 < b + d := by linarith only [bound, ha]
  refine ⟨bound, ?_, ?_, ?_⟩
  · intro r
    have proj : ⟪coef i r, y.2⟫ ≤ ‖y.2‖ := by
      rw [space, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, cp_cross, cp_cross, ← space]
      unfold B q
      linarith only [mul_le_mul_of_nonneg_left (same_lower i r j) ha.le, bound, lower, ht]
    unfold T size
    linarith only [proj]
  · intro r
    have cross : ⟪coef (!i) r, p i j⟫ = B*q := by
      simpa only [Bool.not_not] using cp_cross (!i) r j
    unfold T
    rw [time, space, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, cross]
    unfold B q
    linarith only [mul_le_mul_of_nonneg_left (same_lower (!i) r k) hb,
      mul_le_mul_of_nonneg_left (same_lower (!i) r m) hd, bound, ht]
  · intro u r t v w _ _ eq
    exact opposite_off_edges ha ht hk space u r t v w (congrArg Prod.snd eq)

end ConeStability.Spin
