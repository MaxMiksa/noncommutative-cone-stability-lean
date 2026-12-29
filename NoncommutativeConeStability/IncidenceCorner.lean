import NoncommutativeConeStability.IncidenceMatrix

noncomputable section
namespace ConeStability.Incidence
open FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {m n : ℕ}

def columns (h : m ≤ n) : Matrix (Fin n) (Fin m) ℂ :=
  fun i j => if i = Fin.castLE h j then 1 else 0

theorem ortho (h : m ≤ n) : (columns h)ᴴ * columns h = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (Fin.castLE h i)]
  · simp [columns,Matrix.one_apply,Fin.ext_iff]
  · intro k _ hk
    simp [columns,hk]
  · simp

theorem columnsNorm [NeZero m] (h : m ≤ n) : ‖columns h‖ = 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self (columns h)
  rw [ortho,norm_one] at he
  nlinarith [norm_nonneg (columns h)]

def submatrix (h : m ≤ n) : Square n →ₗ[ℝ] Square m where
  toFun A := (columns h)ᴴ * A * columns h
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' t A := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

def pad (h : m ≤ n) : Square m →ₗ[ℝ] Square n where
  toFun A := columns h * A * (columns h)ᴴ
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' t A := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem matrixDimension [NeZero m] (h : m ≤ n) {K : ℝ} (hk : ConeBound (@psd n) K) :
    ConeBound (@psd m) K := by
  refine retract (pad h) (submatrix h)
    (fun _ ha => Matrix.PosSemidef.mul_mul_conjTranspose_same ha (columns h))
    (fun _ ha => Matrix.PosSemidef.conjTranspose_mul_mul_same ha (columns h)) ?_ ?_ ?_ hk
  · intro A
    have u := Matrix.l2_opNorm_mul (columns h * A) (columns h)ᴴ
    have v := Matrix.l2_opNorm_mul (columns h) A
    rw [columnsNorm,one_mul] at v
    rw [Matrix.l2_opNorm_conjTranspose,columnsNorm,mul_one] at u
    exact u.trans v
  · intro A
    have u := Matrix.l2_opNorm_mul ((columns h)ᴴ * A) (columns h)
    have v := Matrix.l2_opNorm_mul (columns h)ᴴ A
    rw [Matrix.l2_opNorm_conjTranspose,columnsNorm,one_mul] at v
    rw [columnsNorm,mul_one] at u
    exact u.trans v
  · intro A
    change (columns h)ᴴ * (columns h * A * (columns h)ᴴ) * columns h = A
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ortho,Matrix.one_mul,
      Matrix.mul_assoc,ortho,Matrix.mul_one]

theorem matrixMonotone : Monotone matrixK := by
  intro a b h
  unfold matrixK
  apply le_csInf (show {t : ℝ | 0 ≤ t ∧ ConeBound (@psd b) t}.Nonempty from
    ⟨_,Nat.cast_nonneg _,matrixFinite b⟩)
  intro t ht
  rcases Nat.eq_zero_or_pos a with e|e
  · subst a
    exact (best_le (Nat.cast_nonneg _) (matrixFinite 0)).trans (by simpa using ht.1)
  haveI : NeZero a := ⟨e.ne'⟩
  exact best_le ht.1 (matrixDimension h ht.2)

end ConeStability.Incidence
