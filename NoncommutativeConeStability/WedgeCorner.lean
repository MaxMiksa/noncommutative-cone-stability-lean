import NoncommutativeConeStability.WedgeRange
import NoncommutativeConeStability.IncidenceCorner

noncomputable section
namespace ConeStability.Wedge
open Incidence
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {m n : ℕ} (h : m ≤ n)

theorem corner_pad (A : Mat m) : Incidence.submatrix h (pad h A) = A := by
  change (columns h)ᴴ * (columns h * A * (columns h)ᴴ) * columns h = A
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ortho,Matrix.one_mul,
    Matrix.mul_assoc,ortho,Matrix.mul_one]

theorem pad_entry (A : Mat m) (i : Fin n) :
    diagonal (pad h A) i = ∑ j : Fin m, if i = Fin.castLE h j then diagonal A j else 0 := by
  change ((columns h * A * (columns h)ᴴ) i i).re = _
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : i = Fin.castLE h j
  · subst i
    rw [Matrix.mul_apply,Finset.sum_eq_single j]
    · simp [columns,diagonal]
    · intro k _ hk
      have ne : Fin.castLE h j ≠ Fin.castLE h k := fun a => hk (Fin.ext (congrArg (@Fin.val n) a.symm))
      simp [columns,ne]
    · simp
  · simp [columns,e]

def padDiagonal : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (readDiag n).comp ((pad h).comp (insertDiag m))

theorem padDiagonal_apply (x : Fin m → ℝ) (i : Fin n) :
    padDiagonal h x i = ∑ j : Fin m, if i = Fin.castLE h j then x j else 0 := by
  change diagonal (pad h (insertDiag m x)) i = _
  rw [pad_entry]
  simp [diagonal,insertDiag]

theorem padDiagonal_pos {x : Fin m → ℝ} (hx : 0 ≤ x) : 0 ≤ padDiagonal h x := by
  intro i
  rw [padDiagonal_apply]
  exact Finset.sum_nonneg fun j _ => ite_nonneg (hx j) le_rfl

theorem pad_diagonal (A : Mat m) : diagonal (pad h A) = padDiagonal h (diagonal A) := by
  funext i
  rw [pad_entry,padDiagonal_apply]

variable [NeZero m]

theorem corner_norm (A : Mat n) : ‖Incidence.submatrix h A‖ ≤ ‖A‖ := by
  have u := Matrix.l2_opNorm_mul ((columns h)ᴴ * A) (columns h)
  have v := Matrix.l2_opNorm_mul (columns h)ᴴ A
  rw [Matrix.l2_opNorm_conjTranspose,columnsNorm,one_mul] at v
  rw [columnsNorm,mul_one] at u
  exact u.trans v

theorem pad_norm (A : Mat m) : ‖pad h A‖ = ‖A‖ := by
  have u := Matrix.l2_opNorm_mul (columns h * A) (columns h)ᴴ
  have v := Matrix.l2_opNorm_mul (columns h) A
  rw [columnsNorm,one_mul] at v
  rw [Matrix.l2_opNorm_conjTranspose,columnsNorm,mul_one] at u
  have k := corner_norm h (pad h A)
  rw [corner_pad] at k
  exact le_antisymm (u.trans v) k

def admissible (F : Mat m → ℝ) : Prop :=
  (∀ (t : ℝ) A, 0 ≤ t → A.PosSemidef → F (t • A) = t * F A) ∧
  (∀ A B : Mat m, A.PosSemidef → B.PosSemidef → |F (A+B)-F A-F B| ≤ ‖A+B‖)

theorem corner_admissible {F : Mat m → ℝ} (hf : admissible F) :
    admissible (F ∘ Incidence.submatrix h) := by
  have pos (A : Mat n) (ha : A.PosSemidef) : (Incidence.submatrix h A).PosSemidef :=
    ha.conjTranspose_mul_mul_same (columns h)
  constructor
  · intro t A ht ha
    simp only [Function.comp_apply,map_smul]
    exact hf.1 _ _ ht (pos _ ha)
  · intro A B ha hb
    simp only [Function.comp_apply,map_add]
    exact (hf.2 _ _ (pos _ ha) (pos _ hb)).trans (by
      rw [← map_add]
      exact corner_norm h _)

/-- Restriction to the initial corner preserves the entire approximation class,
including nonlinear homogeneous functions of the fixed diagonal. -/
theorem corner_distance (F : Mat m → ℝ) (f : (Fin n → ℝ) → ℝ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → 0 ≤ x → f (t • x) = t * f x)
    (l : Mat n →ₗ[ℝ] ℝ) {K : ℝ}
    (bound : ∀ X : Mat n, X.PosSemidef →
      |(F ∘ Incidence.submatrix h) X - (f (diagonal X) + l X)| ≤ K*‖X‖) :
    (∀ (t : ℝ) x, 0 ≤ t → 0 ≤ x →
      (f ∘ padDiagonal h) (t • x) = t * (f ∘ padDiagonal h) x) ∧
    ∀ A : Mat m, A.PosSemidef →
      |F A - ((f ∘ padDiagonal h) (diagonal A) + (l.comp (pad h)) A)| ≤ K*‖A‖ := by
  constructor
  · intro t x ht hx
    rw [Function.comp_apply,map_smul]
    exact hom _ _ ht (padDiagonal_pos h hx)
  · intro A ha
    have k := bound (pad h A) (ha.mul_mul_conjTranspose_same (columns h))
    rw [Function.comp_apply,corner_pad,pad_diagonal,pad_norm] at k
    exact k

end ConeStability.Wedge
