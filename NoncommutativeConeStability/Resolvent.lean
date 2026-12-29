import NoncommutativeConeStability.Signing
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace ConeStability.Ramanujan

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem resolventReal (B : Matrix V V ℂ) (hb : B.IsHermitian) (v : V → ℂ) :
    (star v ⬝ᵥ (B *ᵥ v)).im = 0 := by
  have e := star_dotProduct v (B *ᵥ v)
  rw [star_mulVec, hb.eq, ← dotProduct_mulVec] at e
  have hi := congrArg Complex.im e
  rw [Complex.star_def, Complex.conj_im] at hi
  linarith

private theorem resolventPositive (z v : V → ℂ) (hz : ∀ i, 0 < (z i).im) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (diagonal z *ᵥ v)).im := by
  have term (i : V) :
      (star v i * (diagonal z *ᵥ v) i).im = (z i).im * Complex.normSq (v i) := by
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm,
      mul_comm _ (v i), Complex.mul_conj]
    simp
  unfold dotProduct
  rw [Complex.im_sum]
  simp only [term]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hz j).le (Complex.normSq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hz i) (Complex.normSq_pos.mpr hi)⟩

/-- A Hermitian matrix cannot agree on a nonzero vector with a diagonal
operator whose entries all lie in the open upper half-plane. -/
theorem pencil_stable (A : Matrix V V ℝ) (ha : A.IsHermitian) : Stable (pencil A) := by
  intro z hz h
  unfold pencil at h
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [sub_mulVec, sub_eq_zero] at he
  have hb := ha.map (algebraMap ℝ ℂ) (by intro r; simp [Complex.star_def])
  have hp := resolventPositive z v hz hv
  rw [he, resolventReal _ hb] at hp
  exact (lt_irrefl _) hp

/-- Evaluating the determinant entrywise specializes the diagonal variables
of the pencil to a common complex argument. -/
theorem pencil_eval (A : Matrix V V ℝ) (z : ℂ) :
    A.charpoly.eval₂ (algebraMap ℝ ℂ) z = pencil A (fun _ => z) := by
  rw [Matrix.charpoly, ← Polynomial.coe_eval₂RingHom, RingHom.map_det,
    RingHom.mapMatrix_apply, pencil]
  apply congrArg Matrix.det
  ext i j
  by_cases h : i = j <;> simp [h, Polynomial.coe_eval₂RingHom, diagonal]

end ConeStability.Ramanujan
