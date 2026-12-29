import NoncommutativeConeStability.RetractSquare
import NoncommutativeConeStability.Bridges
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Tactic.FinCases

noncomputable section
namespace ConeStability.Retract
open scoped ComplexOrder

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Two columns with a common initial weight. No idempotence is required. -/
structure Frame (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] where
  a : Fin 2 → A
  H : A
  pos : 0 ≤ H
  unit : ‖H‖ = 1
  gram : ∀ i j, star (a i) * a j = if i = j then H else 0
  weight : H * H ≤ H

theorem frame (nc : ∃ x y : A, x*y ≠ y*x) : Nonempty (Frame A) := by
  obtain ⟨x,hx,nx⟩ := squareZero nc
  let H := star x * x
  let y := CFC.sqrt H
  have hp : 0 ≤ H := star_mul_self_nonneg _
  have sy : IsSelfAdjoint y := IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg
  have yy : y*y = H := CFC.sqrt_mul_sqrt_self H hp
  have yx : y*x = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul,sy.star_eq,mul_assoc,← mul_assoc y,yy]
    unfold H
    rw [mul_assoc (star x) x,hx,mul_zero,mul_zero]
  have xy : star x * y = 0 := by simpa only [star_mul,sy.star_eq,star_zero] using congrArg star yx
  refine ⟨⟨![y,x],H,hp,?_,?_,?_⟩⟩
  · unfold H
    rw [CStarRing.norm_star_mul_self,nx,one_mul]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [sy.star_eq,yy,yx,xy,H]
  · have h := CStarAlgebra.conjugate_le_norm_smul (a := x) (b := x*star x)
    rw [CStarRing.norm_self_mul_star,nx,one_mul,one_smul,← mul_assoc,mul_assoc _ (star x)] at h
    exact h

private def hermitianPart (f : A →L[ℂ] ℂ) : A →ₗ[ℂ] ℂ where
  toFun x := (f x + star (f (star x))) / 2
  map_add' x y := by simp only [star_add,map_add]; ring
  map_smul' t x := by
    simp only [star_smul,map_smul,star_star,smul_eq_mul,RingHom.id_apply,star_mul]
    ring

omit [PartialOrder A] [StarOrderedRing A] in
private theorem hermitianPart_star (f : A →L[ℂ] ℂ) (x : A) :
    hermitianPart f (star x) = star (hermitianPart f x) := by
  change (f (star x) + star (f (star (star x)))) / 2 = star ((f x + star (f (star x))) / 2)
  simp [Complex.star_def,add_comm]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem hermitianPart_value (f : A →L[ℂ] ℂ) {x : A} (hx : IsSelfAdjoint x) :
    hermitianPart f x = ((f x).re : ℂ) := by
  change (f x + star (f (star x))) / 2 = _
  rw [hx.star_eq,Complex.star_def,Complex.add_conj]
  push_cast
  ring

/-- Only the order intervals below multiples of the weight enter the compression. -/
structure Support (H : A) where
  φ : A →ₗ[ℂ] ℂ
  hermitian : ∀ x, φ (star x) = star (φ x)
  top : φ (H*H) = 1
  interval : ∀ (x : A) (t : ℝ), 0 ≤ x → x ≤ t • H → 0 ≤ t →
    0 ≤ φ x ∧ φ x ≤ (t : ℂ)

/-- A norming functional for the sum of the weight and its square attains one
on both. Taking its Hermitian part suffices on the required order intervals. -/
theorem support (w : Frame A) : Nonempty (Support w.H) := by
  have s := IsSelfAdjoint.of_nonneg w.pos
  have p : 0 ≤ w.H*w.H := by simpa only [s.star_eq] using star_mul_self_nonneg w.H
  have n : ‖w.H*w.H‖ = 1 := by
    simpa only [s.star_eq,w.unit,one_mul] using (CStarRing.norm_star_mul_self (x := w.H))
  have lower : 2 ≤ ‖w.H + w.H*w.H‖ := by
    have h := CStarAlgebra.norm_le_norm_of_nonneg_of_le (add_nonneg p p)
      (add_le_add_left w.weight (w.H*w.H) |>.trans (add_comm _ _).le)
    rw [← two_smul ℝ,norm_smul,n,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),mul_one] at h
    exact h
  obtain ⟨f,nf,hf⟩ := exists_dual_vector ℂ (w.H + w.H*w.H)
    (norm_pos_iff.mp (by linarith))
  have bound (x : A) : (f x).re ≤ ‖x‖ := by
    refine (Complex.re_le_norm _).trans ?_
    simpa only [nf,one_mul] using f.le_opNorm x
  have eq := congrArg Complex.re hf
  rw [map_add,Complex.add_re] at eq
  change (f w.H).re + (f (w.H*w.H)).re = ‖w.H+w.H*w.H‖ at eq
  have h : (f w.H).re = 1 := by linarith [bound w.H,bound (w.H*w.H),w.unit]
  have k : (f (w.H*w.H)).re = 1 := by linarith [bound w.H,bound (w.H*w.H),w.unit]
  refine ⟨⟨hermitianPart f,hermitianPart_star f,?_,?_⟩⟩
  · rw [hermitianPart_value f (IsSelfAdjoint.of_nonneg p),k,Complex.ofReal_one]
  intro x t hx ht hn
  rw [hermitianPart_value f (IsSelfAdjoint.of_nonneg hx)]
  have a : ‖t • w.H‖ = t := by rw [norm_smul,w.unit,mul_one,Real.norm_eq_abs,abs_of_nonneg hn]
  have b := (bound x).trans ((CStarAlgebra.norm_le_norm_of_nonneg_of_le hx ht).trans_eq a)
  have c := (bound (t • w.H-x)).trans ((CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (sub_nonneg.mpr ht) (sub_le_self _ hx)).trans_eq a)
  rw [map_sub,Complex.sub_re,← Complex.coe_smul,map_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,h] at c
  exact ⟨Complex.zero_le_real.mpr (by linarith),Complex.real_le_real.mpr b⟩



theorem row_norm (w : Frame A) : ‖∑ i, w.a i * star (w.a i)‖ ≤ 1 := by
  let T := ∑ i, w.a i * star (w.a i)
  have pos : 0 ≤ T := Finset.sum_nonneg fun i _ => mul_star_self_nonneg _
  have s := IsSelfAdjoint.of_nonneg pos
  have ta (j) : T * w.a j = w.a j * w.H := by
    unfold T
    rw [Finset.sum_mul]
    simp only [mul_assoc,w.gram,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have tt : T * T ≤ T := by
    calc
      T * T = ∑ i, T * (w.a i * star (w.a i)) := Finset.mul_sum _ _ _
      _ ≤ T := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_assoc,ta]
        simpa only [w.unit,one_smul] using CStarAlgebra.conjugate_le_norm_smul'
          (a := w.a i) (IsSelfAdjoint.of_nonneg w.pos)
  have h := CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg T)
    (show star T*T ≤ T by rwa [s.star_eq])
  rw [CStarRing.norm_star_mul_self] at h
  change ‖T‖ ≤ 1
  nlinarith

end ConeStability.Retract
