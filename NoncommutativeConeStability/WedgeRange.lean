import NoncommutativeConeStability.WedgeFin

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {m r : ℕ}

def scale (m : ℕ) : ℂ := ((Real.sqrt m : ℝ) : ℂ)⁻¹

theorem scale_sq (m : ℕ) : scale m * scale m = (m : ℂ)⁻¹ := by
  rw [scale,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]

@[simp] theorem scale_star (m : ℕ) : star (scale m) = scale m := by
  simp [scale]

def direction (s : Signs m) (i : Fin m) : ℂ := scale m * sg s i

theorem direction_unit (hm : 0 < m) (s : Signs m) :
    star (direction s) ⬝ᵥ direction s = 1 := by
  have ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have e (i : Fin m) : star (direction s i) * direction s i = (m : ℂ)⁻¹ := by
    rw [direction,StarMul.star_mul,sg_star,scale_star,← scale_sq]
    calc
      _ = scale m * scale m * (sg s i * sg s i) := by ring
      _ = _ := by rw [sg_sq,mul_one]
  simp only [dotProduct,Pi.star_apply,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_inv_cancel₀ ne]

theorem hodge_formula (s : Signs m) :
    hodge s = 1 - vecMulVec (direction s) (star (direction s)) := by
  rw [hodge]
  congr 1
  ext i j
  simp only [line,of_apply,vecMulVec_apply,Pi.star_apply,direction,StarMul.star_mul,
    sg_star,scale_star,← scale_sq]
  ring

/-- Left multiplication by the normalized direction on the exterior basis.
Rows and columns are indexed by the two adjacent degrees. -/
def wedge (r : ℕ) (s : Signs m) : Matrix (Slice m r) (Slice m (r-1)) ℂ :=
  Matrix.of fun S T => scale m * up s S.val T.val

theorem wedge_apply (s : Signs m) (S : Slice m r) (T : Slice m (r-1)) :
    wedge r s S T = scale m * up s S.val T.val := rfl

theorem wedge_entries (s : Signs m) (S : Slice m r) (T : Slice m (r-1)) :
    wedge r s S T = ∑ i ∈ S.val, direction s i * parity i S.val *
      (1 : Full m) (S.val.erase i) T.val := by
  rw [wedge_apply,up,Matrix.sum_apply,mul_sum]
  conv_rhs =>
    arg 1
    rw [← Finset.univ_inter S.val]
  rw [← sum_ite_mem]
  apply sum_congr rfl
  intro i _
  rw [Matrix.smul_apply,smul_eq_mul,create_apply]
  split <;> simp [direction,mul_assoc]

theorem up_block (s : Signs m) (S T : Index m) (h : T.card ≠ S.card-1) :
    up s S T = 0 := by
  rw [up,Matrix.sum_apply]
  apply sum_eq_zero
  intro i _
  rw [Matrix.smul_apply,create_apply,one_apply]
  by_cases e : i ∈ S
  · have ne : S.erase i ≠ T := fun k => h (by rw [← k,card_erase_of_mem e])
    simp [ne]
  · simp [e]

theorem wedge_factor (s : Signs m) (r : ℕ) : wedge r s * (wedge r s)ᴴ = proj r s := by
  ext S T
  rw [proj_apply,kernel,mul_apply,mul_apply,← Fintype.sum_subtype_add_sum_subtype
    (fun U : Index m => U.card = r-1) (fun U => up s S.val U * (up s)ᴴ U T.val)]
  have h : ∑ U : {U : Index m // ¬ U.card = r-1},
      up s S.val U.val * (up s)ᴴ U.val T.val = 0 := by
    apply sum_eq_zero
    intro U _
    rw [up_block _ _ _ (by rw [S.property]; exact U.property),zero_mul]
  rw [h,add_zero,mul_sum]
  apply sum_congr rfl
  intro U _
  rw [conjTranspose_apply,conjTranspose_apply,wedge_apply,wedge_apply,StarMul.star_mul,
    scale_star,← scale_sq]
  ring

theorem proj_wedge (hm : 0 < m) (r : ℕ) (s : Signs m) :
    proj r s * wedge r s = wedge r s := by
  have ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  ext S T
  rw [mul_apply,wedge_apply]
  calc
    _ = scale m * ((m : ℂ)⁻¹ * ∑ U : Slice m r, kernel s s S.val U.val * up s U.val T.val) := by
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro U _
      rw [proj_apply,wedge_apply]
      ring
    _ = _ := by
      rw [restrict_sum s S (fun U => up s U T.val),← mul_apply,joint_action s _ (up_sq s),
        Matrix.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ ne]

theorem proj_range (hm : 0 < m) (r : ℕ) (s : Signs m) :
    LinearMap.range (proj r s).mulVecLin = LinearMap.range (wedge r s).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    refine ⟨(wedge r s)ᴴ *ᵥ x,?_⟩
    change wedge r s *ᵥ (wedge r s)ᴴ *ᵥ x = proj r s *ᵥ x
    rw [mulVec_mulVec,wedge_factor]
  · rintro _ ⟨x,rfl⟩
    refine ⟨wedge r s *ᵥ x,?_⟩
    change proj r s *ᵥ wedge r s *ᵥ x = wedge r s *ᵥ x
    rw [mulVec_mulVec,proj_wedge hm]

end ConeStability.Wedge
