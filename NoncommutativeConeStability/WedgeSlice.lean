import NoncommutativeConeStability.WedgeEntries
import NoncommutativeConeStability.WedgeJoint

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {m r : ℕ}

abbrev Block (m r : ℕ) := Matrix (Slice m r) (Slice m r) ℂ

/-- The degree r block of exterior multiplication followed on the right
by its adjoint, divided by the squared length of the sign vector. -/
def proj (r : ℕ) (s : Signs m) : Block m r :=
  Matrix.of fun S T => (m : ℂ)⁻¹ * kernel s s S.val T.val

theorem proj_apply (s : Signs m) (S T : Slice m r) :
    proj r s S T = (m : ℂ)⁻¹ * kernel s s S.val T.val := rfl

theorem proj_adj (r : ℕ) (s : Signs m) : (proj r s)ᴴ = proj r s := by
  have e : (kernel s s)ᴴ = kernel s s := by rw [kernel,conjTranspose_mul,conjTranspose_conjTranspose]
  ext S T
  rw [conjTranspose_apply,proj_apply,StarMul.star_mul,← conjTranspose_apply,e,proj_apply]
  simp [mul_comm]

theorem restrict_sum (s : Signs m) (S : Slice m r) (f : Index m → ℂ) :
    ∑ T : Slice m r, kernel s s S.val T.val * f T.val =
      ∑ T : Index m, kernel s s S.val T * f T := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun T : Index m => T.card = r)
    (fun T => kernel s s S.val T * f T)]
  have h : ∑ T : {T : Index m // ¬ T.card = r}, kernel s s S.val T.val * f T.val = 0 := by
    apply sum_eq_zero
    intro T _
    rw [kernel_block _ _ _ _ (by rw [S.property]; exact Ne.symm T.property),zero_mul]
  rw [h,add_zero]

theorem proj_mul (s t : Signs m) (S T : Slice m r) :
    (proj r s * proj r t) S T = ((m : ℂ)⁻¹)^2 * (kernel s s * kernel t t) S.val T.val := by
  rw [mul_apply,mul_apply,← restrict_sum s S (fun U => kernel t t U T.val),mul_sum]
  apply sum_congr rfl
  intro U _
  rw [proj_apply,proj_apply]
  ring

theorem proj_idem (hm : 0 < m) (r : ℕ) (s : Signs m) :
    proj r s * proj r s = proj r s := by
  have ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  ext S T
  rw [proj_mul,kernel_sq,Matrix.smul_apply,smul_eq_mul,proj_apply]
  field_simp
  ring

theorem proj_diag (s : Signs m) (S : Slice m r) :
    proj r s S S = (((r : ℝ)/m : ℝ) : ℂ) := by
  rw [proj_apply,kernel_diag,S.property]
  push_cast
  ring

theorem proj_total (m r : ℕ) :
    ∑ s : Signs m, proj r s =
      ((Fintype.card (Signs m) : ℝ)*((r : ℝ)/m)) • (1 : Block m r) := by
  ext S T
  simp only [Matrix.sum_apply,proj_apply,← mul_sum,kernel_total,S.property,
    Matrix.smul_apply,Complex.real_smul,one_apply,Subtype.val_inj]
  push_cast
  ring

theorem proj_meets (hm : 0 < m) (hr : r ≤ m) (L : Finset (Signs m)) (h : L.card ≤ r) :
    ∃ x : Slice m r → ℂ, x ≠ 0 ∧ ∀ s ∈ L, proj r s *ᵥ x = x := by
  obtain ⟨X,hx,hg,hL⟩ := joint L h hr
  obtain ⟨S,T,ne⟩ := nonzero_entry hx
  refine ⟨fun U => X U.val T,fun e => ne (congrFun e ⟨S,hg S T ne⟩),?_⟩
  intro s hs
  funext U
  simp only [mulVec,dotProduct,proj_apply,mul_assoc,← mul_sum]
  rw [restrict_sum s U (fun V => X V T),← mul_apply,joint_action s X (hL s hs),
    Matrix.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (by exact_mod_cast hm.ne' : (m : ℂ) ≠ 0)]

end ConeStability.Wedge
