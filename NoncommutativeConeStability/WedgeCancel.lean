import NoncommutativeConeStability.WedgeFlat

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
variable {P : I → Matrix J J ℂ} {p : ℝ} {r : ℕ}

def diagonal (X : Matrix J J ℂ) : J → ℝ := fun j => (X j j).re

theorem Flat.diagonalLeft (h : Flat P p r) (i : I) : diagonal (P i) = p • (1 : J → ℝ) := by
  ext j
  simp [diagonal,h.diag]

theorem Flat.diagonalRight (h : Flat P p r) (b : ℝ) (i : I) :
    diagonal (other P b i) = (1-b*p) • (1 : J → ℝ) := by
  ext j
  simp [diagonal,other,h.diag]

theorem Flat.equalSum (h : Flat P p r) (b : ℝ) :
    ∑ i, (1-b*p) • P i = ∑ i, p • other P b i := by
  simp only [other,← Finset.smul_sum,sum_sub_distrib,sum_const,card_univ,h.total]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul,← sub_smul,smul_smul]
  congr 1
  ring

theorem Flat.equalDiagonal (h : Flat P p r) (b : ℝ) (i : I) :
    diagonal ((1-b*p) • P i) = diagonal (p • other P b i) := by
  ext j
  simp [diagonal,other,h.diag]
  ring

theorem Flat.cancel (h : Flat P p r) (b : ℝ) (f : (J → ℝ) → ℝ)
    (l : Matrix J J ℂ →ₗ[ℝ] ℝ) :
    ∑ i, (f (diagonal ((1-b*p) • P i)) + l ((1-b*p) • P i)) =
      ∑ i, (f (diagonal (p • other P b i)) + l (p • other P b i)) := by
  simp only [sum_add_distrib,← map_sum,h.equalSum,h.equalDiagonal]

theorem Flat.weightedCancel (h : Flat P p r) {b : ℝ} (hb : b ≤ 1) (f : (J → ℝ) → ℝ)
    (hom : ∀ t : ℝ, 0 ≤ t → f (t • (1 : J → ℝ)) = t*f 1)
    (l : Matrix J J ℂ →ₗ[ℝ] ℝ) :
    ∑ i, (1-b*p)*(f (diagonal (P i)) + l (P i)) =
      ∑ i, p*(f (diagonal (other P b i)) + l (other P b i)) := by
  have hq : 0 ≤ 1-b*p := sub_nonneg.mpr
    ((mul_le_of_le_one_left h.lower.le hb).trans h.upper.le)
  have e := congrArg l (h.equalSum b)
  simp only [map_sum,map_smul,smul_eq_mul] at e
  simp only [h.diagonalLeft,h.diagonalRight,hom p h.lower.le,hom _ hq,mul_add,
    sum_add_distrib,e]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

variable [Nonempty J]

/-- The two weighted leaf evaluations give a lower bound against every
homogeneous diagonal function plus a real linear functional. -/
theorem Flat.distance (h : Flat P p r) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (f : (J → ℝ) → ℝ) (hom : ∀ t : ℝ, 0 ≤ t → f (t • (1 : J → ℝ)) = t*f 1)
    (l : Matrix J J ℂ →ₗ[ℝ] ℝ) (F : Matrix J J ℂ → ℝ) {K : ℝ}
    (bound : ∀ X : Matrix J J ℂ, X.PosSemidef → |F X-(f (diagonal X)+l X)| ≤ K*‖X‖) :
    ∑ i, ((1-b*p)*F (P i)-p*F (other P b i)) ≤
      Fintype.card I * ((1-b*p+p)*K) := by
  have hq : 0 ≤ 1-b*p := sub_nonneg.mpr
    ((mul_le_of_le_one_left h.lower.le hb').trans h.upper.le)
  let G := fun X => f (diagonal X)+l X
  have he : ∑ i, ((1-b*p)*G (P i)-p*G (other P b i)) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (h.weightedCancel hb' f hom l)
  calc
    _ ≤ ∑ i, ((1-b*p+p)*K + ((1-b*p)*G (P i)-p*G (other P b i))) := by
      apply sum_le_sum
      intro i _
      have u := h.unit i
      have v := h.otherUnit i hb hb'
      have a := bound _ u.1
      have c := bound _ v.1
      rw [u.2,mul_one] at a
      rw [v.2,mul_one] at c
      dsimp [G]
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp a).2 hq,
        mul_le_mul_of_nonneg_left (abs_le.mp c).1 h.lower.le]
    _ = _ := by rw [sum_add_distrib,he,add_zero,sum_const,card_univ,nsmul_eq_mul]

end ConeStability.Wedge
