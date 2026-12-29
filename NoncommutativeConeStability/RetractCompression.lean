import NoncommutativeConeStability.RetractSection

noncomputable section
namespace ConeStability.Retract
open Trees FiveRays.Bloch Finset Matrix
open scoped Matrix.L2OpNorm ComplexOrder

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def compressMatrix (w : Frame A) (s : Support w.H) : A →ₗ[ℂ] Two where
  toFun x i j := s.φ (star (w.a i) * x * w.a j)
  map_add' x y := by
    ext i j : 1
    simp only [mul_add,add_mul,map_add,Matrix.add_apply]
  map_smul' t x := by
    ext i j : 1
    simp only [mul_smul_comm,smul_mul_assoc,map_smul,Matrix.smul_apply,RingHom.id_apply]

omit [StarOrderedRing A] in
theorem recover (w : Frame A) (s : Support w.H) (M : Two) :
    compressMatrix w s (liftMatrix w M) = M := by
  ext i j : 1
  change s.φ (star (w.a i) * liftMatrix w M * w.a j) = M i j
  rw [extract,map_smul,s.top,smul_eq_mul,mul_one]

omit [StarOrderedRing A] in
theorem hermitian (w : Frame A) (s : Support w.H) {x : A} (hx : IsSelfAdjoint x) :
    (compressMatrix w s x).IsHermitian := by
  ext i j : 1
  change star (s.φ (star (w.a j) * x * w.a i)) = s.φ (star (w.a i) * x * w.a j)
  rw [← s.hermitian,StarMul.star_mul,StarMul.star_mul,star_star,hx.star_eq,mul_assoc]

private def vector (w : Frame A) (z : Fin 2 → ℂ) : A := ∑ i, z i • w.a i
private def mass (z : Fin 2 → ℂ) : ℝ := ∑ i, Complex.normSq (z i)

private lemma mass_eq (z : Fin 2 → ℂ) : (mass z : ℂ) = star z ⬝ᵥ z := by
  simp only [mass,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,dotProduct,
    Pi.star_apply,Complex.star_def]

omit [StarOrderedRing A] in
private lemma vector_sq (w : Frame A) (z : Fin 2 → ℂ) :
    star (vector w z) * vector w z = mass z • w.H := by
  rw [← Complex.coe_smul,mass_eq]
  simp only [vector,star_sum,star_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,
    mul_smul_comm,smul_smul,w.gram,smul_ite,smul_zero,sum_ite_eq',mem_univ,if_true,
    dotProduct,Pi.star_apply,sum_smul]
  exact sum_congr rfl fun i _ => by rw [mul_comm (z i)]

omit [StarOrderedRing A] in
private lemma evaluation (w : Frame A) (s : Support w.H) (x : A) (z : Fin 2 → ℂ) :
    star z ⬝ᵥ (compressMatrix w s x *ᵥ z) =
    s.φ (star (vector w z) * x * vector w z) := by
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,vector,star_sum,star_smul,
    Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  change star (z i) * (s.φ (star (w.a i) * x * w.a j) * z j) = _
  ring

theorem compression_interval (w : Frame A) (s : Support w.H) {x : A} (hx : 0 ≤ x) :
    psd (compressMatrix w s x) ∧ psd (‖x‖ • (1 : Two) - compressMatrix w s x) := by
  have h := hermitian w s (IsSelfAdjoint.of_nonneg hx)
  have test (z : Fin 2 → ℂ) :
      0 ≤ star z ⬝ᵥ (compressMatrix w s x *ᵥ z) ∧
      star z ⬝ᵥ (compressMatrix w s x *ᵥ z) ≤ ((‖x‖ * mass z : ℝ) : ℂ) := by
    rw [evaluation]
    have e := CStarAlgebra.conjugate_le_norm_smul (a := vector w z) (IsSelfAdjoint.of_nonneg hx)
    rw [vector_sq,smul_smul] at e
    exact s.interval _ _ (conjugate_nonneg hx _) e (mul_nonneg (norm_nonneg _)
      (sum_nonneg fun _ _ => Complex.normSq_nonneg _))
  refine ⟨⟨h,fun z => (test z).1⟩,?_,?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      star_trivial,h.eq]
  · intro z
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,dotProduct_sub,
      dotProduct_smul,sub_nonneg,Complex.real_smul,← mass_eq,← Complex.ofReal_mul]
    exact (test z).2

end ConeStability.Retract
