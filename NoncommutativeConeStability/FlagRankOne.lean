import NoncommutativeConeStability.Flag

noncomputable section
namespace ConeStability.Flag
open Matrix Wedge Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {J : Type} [Fintype J] [DecidableEq J]

def rankOne (x : J → ℂ) : Matrix J J ℂ := Matrix.of fun i j => x i * star (x j)

omit [DecidableEq J] in
theorem action (x y : J → ℂ) :
    rankOne x *ᵥ y = (star x ⬝ᵥ y) • x := by
  funext i
  simp only [rankOne,mulVec,dotProduct,of_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,
    mul_assoc,← mul_sum]
  rw [mul_comm]

omit [DecidableEq J] [Fintype J] in
theorem herm (x : J → ℂ) : (rankOne x)ᴴ = rankOne x := by
  ext i j
  simp [rankOne,mul_comm]

omit [DecidableEq J] in
theorem prodRank (x y : J → ℂ) (i j : J) :
    (rankOne x * rankOne y) i j = x i * (star x ⬝ᵥ y) * star (y j) := by
  simp only [mul_apply,rankOne,of_apply,dotProduct,Pi.star_apply,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq J] in
theorem idempotent {x : J → ℂ} (h : star x ⬝ᵥ x = 1) : rankOne x * rankOne x = rankOne x := by
  ext i j
  rw [prodRank,h,mul_one]; rfl

omit [DecidableEq J] in
theorem projPos {x : J → ℂ} (h : star x ⬝ᵥ x = 1) : (rankOne x).PosSemidef := by
  simpa only [herm,idempotent h] using posSemidef_conjTranspose_mul_self (rankOne x)

theorem bessel {K : Type} [Fintype K] (x : K → J → ℂ)
    (unit : ∀ i, star (x i) ⬝ᵥ x i = 1) (orth : ∀ i j, i ≠ j → star (x i) ⬝ᵥ x j = 0)
    (w : Probe J) : ∑ i, evalAt w.val (rankOne (x i)) ≤ 1 := by
  classical
  let S := ∑ i, rankOne (x i)
  have adj : Sᴴ = S := by simp [S,Matrix.conjTranspose_sum,herm]
  have idem : S*S = S := by
    unfold S
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,sum_eq_single i,idempotent (unit i)]
    · intro j _ hj
      ext a b
      rw [prodRank,orth i j (Ne.symm hj),mul_zero,zero_mul]; rfl
    · simp
  have pos := posSemidef_conjTranspose_mul_self (1-S)
  rw [conjTranspose_sub,conjTranspose_one,adj,sub_mul,one_mul,mul_sub,mul_one,idem,
    sub_self,sub_zero] at pos
  have z : 0 ≤ evalAt w.val (1-S) :=
    div_nonneg (pos.re_dotProduct_nonneg w.val) (sq_nonneg _)
  rw [map_sub,evalFix w.property (one_mulVec _),sub_nonneg] at z
  rw [← map_sum]
  exact z

def len (x : J → ℂ) := ‖(EuclideanSpace.equiv J ℂ).symm x‖
def normal (x : J → ℂ) := ((len x : ℂ)⁻¹) • x

omit [DecidableEq J] in
theorem lenPos {x : J → ℂ} (hx : x ≠ 0) : 0 < len x :=
  norm_pos_iff.mpr fun e => hx (congrArg (EuclideanSpace.equiv J ℂ) e)

omit [DecidableEq J] in
theorem normed {x : J → ℂ} (hx : x ≠ 0) : star (normal x) ⬝ᵥ normal x = 1 := by
  have p := lenPos hx
  have e : star x ⬝ᵥ x = (len x : ℂ)^2 := by
    rw [dotProduct_comm]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((EuclideanSpace.equiv J ℂ).symm x)
  rw [normal,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,e]
  simp only [star_inv₀,Complex.star_def,Complex.conj_ofReal]
  field_simp
  ring

omit [DecidableEq J] in
theorem normalFix {x : J → ℂ} (hx : x ≠ 0) : rankOne (normal x) *ᵥ x = x := by
  have p := lenPos hx
  have e : x = (len x : ℂ) • normal x := by
    unfold normal
    rw [smul_inv_smul₀ (by exact_mod_cast p.ne')]
  calc
    _ = rankOne (normal x) *ᵥ ((len x : ℂ) • normal x) := congrArg _ e
    _ = x := by rw [mulVec_smul,action,normed hx,one_smul,← e]

omit [DecidableEq J] in
theorem evalRank (x : J → ℂ) (w : Probe J) :
    evalAt w.val (rankOne x) = Complex.normSq (star x ⬝ᵥ normal w.val) := by
  have e : star w.val ⬝ᵥ x = star (star x ⬝ᵥ w.val) := by
    rw [star_dotProduct]
  change (star w.val ⬝ᵥ (rankOne x *ᵥ w.val)).re / len w.val ^ 2 = _
  rw [action,dotProduct_smul,smul_eq_mul,e,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,normal,dotProduct_smul,smul_eq_mul,map_mul,map_inv₀]
  simp [Complex.normSq_ofReal,pow_two,div_eq_mul_inv,mul_comm]

omit [DecidableEq J] in
theorem normalReal {x : J → ℂ} (h : star x = x) : star (normal x) = normal x := by
  simp [normal,star_smul,h]

end ConeStability.Flag
