import NoncommutativeConeStability.WedgeBasis

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset
open scoped Matrix

variable {m : ℕ}

def up (s : Signs m) : Full m := ∑ i, sg s i • create i

def kernel (s t : Signs m) : Full m := up s * (up t)ᴴ

theorem up_anti (s : Signs m) (j : Fin m) :
    up s * create j = -(create j * up s) := by
  rw [up,sum_mul,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm,anti i j,smul_neg]

theorem up_swap (s t : Signs m) : up s * up t = -(up t * up s) := by
  rw [show up t = ∑ i, sg t i • create i from rfl]
  rw [mul_sum,sum_mul,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_smul_comm,smul_mul_assoc,up_anti,smul_neg]

theorem up_sq (s : Signs m) : up s * up s = 0 := by
  have h := up_swap s s
  ext S T
  have e := congrArg (fun A : Full m => A S T) h
  dsimp only [neg_apply] at e
  have u : (2 : ℂ) * (up s * up s) S T = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e
  exact (mul_eq_zero.mp u).resolve_left (by norm_num)

theorem adj_up (s : Signs m) : (up s)ᴴ = ∑ i, sg s i • (create i)ᴴ := by
  simp only [up,conjTranspose_sum,conjTranspose_smul,sg_star]

theorem up_mixed (s t : Signs m) :
    (up s)ᴴ * up t + up t * (up s)ᴴ = (∑ i, sg s i * sg t i) • (1 : Full m) := by
  rw [adj_up,sum_mul,mul_sum,← sum_add_distrib,Finset.sum_smul]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm,← smul_add,← smul_smul]
  congr 1
  rw [up,mul_sum,sum_mul,← sum_add_distrib]
  simp only [smul_mul_assoc,mul_smul_comm,← smul_add,mixed,smul_ite,smul_zero,sum_ite_eq,
    mem_univ,if_true]

theorem up_self (s : Signs m) :
    (up s)ᴴ * up s = (m : ℂ) • (1 : Full m) - kernel s s := by
  rw [eq_sub_iff_add_eq,kernel,up_mixed]
  simp

theorem kernel_sq (s : Signs m) : kernel s s * kernel s s = (m : ℂ) • kernel s s := by
  unfold kernel
  rw [mul_assoc,← mul_assoc (up s)ᴴ,up_self,sub_mul,smul_mul_assoc,one_mul,
    mul_sub,mul_smul_comm,← mul_assoc (up s) (kernel s s)]
  rw [kernel,← mul_assoc (up s) (up s),up_sq,zero_mul,zero_mul,sub_zero]

theorem expand (s t : Signs m) :
    kernel s t = ∑ i, ∑ j, (sg s i * sg t j) • (create i * (create j)ᴴ) := by
  rw [kernel,adj_up,up,sum_mul]
  simp only [mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

theorem kernel_prod (s t : Signs m) :
    kernel s s * kernel t t =
      (∑ i, sg s i * sg t i) • kernel s t - (up s * up t) * (up t * up s)ᴴ := by
  have h := eq_sub_of_add_eq (up_mixed s t)
  unfold kernel
  rw [mul_assoc,← mul_assoc (up s)ᴴ,h,sub_mul,smul_mul_assoc,one_mul,
    mul_sub,mul_smul_comm,conjTranspose_mul]
  simp only [mul_assoc]

theorem commutator (s t : Signs m) :
    kernel s s * kernel t t - kernel t t * kernel s s =
      (∑ i, sg s i * sg t i) • (kernel s t - kernel t s) := by
  have h : ∑ i, sg t i * sg s i = ∑ i, sg s i * sg t i := by simp only [mul_comm]
  have e : (up t * up s) * (up s * up t)ᴴ = (up s * up t) * (up t * up s)ᴴ := by
    rw [up_swap t s,conjTranspose_neg,neg_mul,mul_neg]
  rw [kernel_prod,kernel_prod,h,e,sub_sub_sub_cancel_right,smul_sub]

end ConeStability.Wedge
