import NoncommutativeConeStability.RetractFrame
import NoncommutativeConeStability.Trees

noncomputable section
namespace ConeStability.Retract
open Trees FiveRays.Bloch Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

local instance matrixUnital (n : ℕ) : CStarAlgebra (Mat n) where
  norm_mul_self_le := CStarRing.norm_mul_self_le

theorem matrix_positive (M : Two) : 0 ≤ M ↔ psd M := by
  change 0 ≤ M ↔ Matrix.PosSemidef M
  rw [Matrix.posSemidef_iff_eq_transpose_mul_self]
  constructor
  · intro h
    refine ⟨CFC.sqrt M,?_⟩
    change M = star (CFC.sqrt M) * CFC.sqrt M
    rw [(IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq,CFC.sqrt_mul_sqrt_self _ h]
  · rintro ⟨y,hy⟩
    rw [hy]
    exact star_mul_self_nonneg y

theorem matrix_norm {M : Two} {t : ℝ} (ht : 0 ≤ t) (hp : psd M)
    (hq : psd (t • (1 : Two) - M)) : ‖M‖ ≤ t := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap M ht ((matrix_positive _).mpr hp)).mpr
  rw [Algebra.algebraMap_eq_smul_one]
  exact sub_nonneg.mp ((matrix_positive _).mpr hq)

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def liftMatrix (w : Frame A) : Two →ₗ[ℂ] A where
  toFun M := ∑ i, ∑ j, M i j • (w.a i * star (w.a j))
  map_add' M N := by simp only [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' t M := by simp only [Matrix.smul_apply,smul_sum,smul_smul,smul_eq_mul,RingHom.id_apply]

theorem lift_positive (w : Frame A) {M : Two} (h : psd M) :
    0 ≤ liftMatrix w M := by
  obtain ⟨B,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp h
  let v := fun k => ∑ i, star (B k i) • w.a i
  have e : liftMatrix w (Bᴴ * B) = ∑ k, v k * star (v k) := by
    change (∑ i, ∑ j, (Bᴴ * B) i j • (w.a i * star (w.a j))) = _
    have row (k) : v k * star (v k) = ∑ i, ∑ j, (star (B k i) * B k j) •
        (w.a i * star (w.a j)) := by
      unfold v
      rw [Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [star_sum,Finset.mul_sum]
      exact sum_congr rfl fun j _ => by
        rw [star_smul,star_star,smul_mul_assoc,mul_smul_comm,smul_smul]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,sum_smul,row]
    rw [sum_comm (f := fun k i => ∑ j, (star (B k i) * B k j) • (w.a i * star (w.a j)))]
    exact sum_congr rfl fun i _ => sum_comm
  rw [e]
  exact sum_nonneg fun i _ => mul_star_self_nonneg _

theorem lift_norm (w : Frame A) {M : Two} (h : psd M) : ‖liftMatrix w M‖ ≤ ‖M‖ := by
  have hm := (matrix_positive M).mpr h
  have hi := (IsSelfAdjoint.of_nonneg hm).le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hi
  have p := lift_positive w ((matrix_positive _).mp (sub_nonneg.mpr hi))
  rw [map_sub,← Complex.coe_smul,map_smul,Complex.coe_smul,sub_nonneg] at p
  have one : liftMatrix w 1 = ∑ i, w.a i * star (w.a i) := by
    simp [liftMatrix,Matrix.one_apply,ite_smul]
  refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le (lift_positive w h) p).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),one]
  exact mul_le_of_le_one_right (norm_nonneg _) (row_norm w)

omit [StarOrderedRing A] in
theorem extract (w : Frame A) (M : Two) (i j : Fin 2) :
    star (w.a i) * liftMatrix w M * w.a j = M i j • (w.H*w.H) := by
  change star (w.a i) * (∑ k, ∑ l, M k l • (w.a k * star (w.a l))) * w.a j = _
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    ← mul_assoc (star (w.a i)) (w.a _) (star (w.a _)),mul_assoc _ (star (w.a _)) (w.a j),
    w.gram]
  simp [ite_mul,mul_ite,smul_ite]

end ConeStability.Retract
