import NoncommutativeConeStability.Results
import NoncommutativeConeStability.IncidenceLeaves

noncomputable section
namespace ConeStability.Incidence
open FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {d : ℕ}

def insertDiag (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] Square d where
  toFun x := Matrix.diagonal fun i => (x i : ℂ)
  map_add' x y := by simp [Matrix.diagonal_add]
  map_smul' t x := by
    ext i j
    simp [Matrix.diagonal_apply,Complex.real_smul]

def readDiag (d : ℕ) : Square d →ₗ[ℝ] (Fin d → ℝ) where
  toFun A := fun i => (A i i).re
  map_add' A B := by ext; simp
  map_smul' t A := by ext; simp

theorem insertPos (x : Fin d → ℝ) (hx : 0 ≤ x) : psd (insertDiag d x) := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  exact Complex.le_def.mpr ⟨hx i,rfl⟩

theorem readPos (A : Square d) (ha : psd A) : 0 ≤ readDiag d A := by
  intro i
  have h := Matrix.PosSemidef.re_dotProduct_nonneg ha (Pi.single i 1)
  change 0 ≤ (A i i).re
  simpa [Matrix.mulVec_single,dotProduct,Pi.single_apply] using h

theorem readNorm (A : Square d) : ‖readDiag d A‖ ≤ ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr
  intro i
  change ‖(A i i).re‖ ≤ ‖A‖
  rw [Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single i 1)
  rw [EuclideanSpace.norm_single,norm_one,mul_one] at h
  have u := (PiLp.norm_apply_le _ i).trans h
  change ‖(A *ᵥ Pi.single i 1) i‖ ≤ ‖A‖ at u
  simpa [Matrix.mulVec_single] using u

theorem insertNorm (x : Fin d → ℝ) : ‖insertDiag d x‖ ≤ ‖x‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
  intro v
  change ‖Matrix.toEuclideanLin (insertDiag d x) v‖ ≤ ‖x‖ * ‖v‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖(Matrix.diagonal (fun j => (x j : ℂ)) *ᵥ (v : Fin d → ℂ)) i‖ ^ 2 ≤ _
  have e : (Matrix.diagonal (fun j => (x j : ℂ)) *ᵥ (v : Fin d → ℂ)) i =
      (x i : ℂ) * v i := by
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]
  rw [e,norm_mul,Complex.norm_real,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2)
    (sq_nonneg _)

theorem diagonalTransfer {K : ℝ} (h : ConeBound (@psd d) K) :
    ClassicalBound (Fin d) K := by
  refine retract (insertDiag d) (readDiag d) insertPos readPos insertNorm readNorm ?_ h
  intro x
  funext i
  simp [readDiag,insertDiag]

open Trees

theorem finiteTable {X ι : Type} [NormedAddCommGroup X] (D : Data X)
    (v : ι → X) (hv : ∀ i, D.C (v i)) (m : ℕ) : D.Table v m m := by
  have h (n : ℕ) : D.Line v (n+1) n 0 := by
    induction n with
    | zero => simpa using (Data.leaf (D := D) (v := v))
    | succ n ih =>
      exact ih.join Data.leaf hv (Nat.cast_nonneg _) le_rfl le_rfl
        (by positivity) (by push_cast; ring) (by ring)
  intro a b _ _ hc _
  have u := h m a (by omega)
  have v' := h m b (by omega)
  linarith only [u,v',mul_le_mul_of_nonneg_left (D.root_le v a) (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left (D.root_le v b) (Nat.cast_nonneg (α := ℝ) m)]

theorem matrixFinite (n : ℕ) : ConeBound (@psd n) (↑(n*n : ℕ)) := by
  letI := finiteSelf (Mat n)
  apply extendMatrix
  apply (saIffPositive _).mpr
  apply finiteCone (Positive (A := Mat n)) le_rfl
    (fun t x ht hx => smul_nonneg ht (show 0 ≤ x.val from hx))
    (fun _ _ hx hy => pos_add hx hy) (fun _ _ hx hy => norm_left hx hy)
    (n*n) (matrixDim n) _ (Nat.cast_nonneg _)
  exact fun D v hv => finiteTable D v hv _

end ConeStability.Incidence
