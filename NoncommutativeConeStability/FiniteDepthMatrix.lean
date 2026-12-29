import NoncommutativeConeStability.FiniteDepth
import NoncommutativeConeStability.UniformSigned
import NoncommutativeConeStability.Density

noncomputable section
namespace ConeStability.FiniteDepth
open Finset

open Trees Effects FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix

/-- If a side uses the extra leaf, the other side is empty. Its last merge
    then has zero cost, even for cones which contain a line. -/
theorem sharpCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module.Finite ℝ X]
    (C : X → Prop) (zero : C 0)
    (scale : ∀ (a : ℝ) x, 0 ≤ a → C x → C (a • x))
    (add : ∀ x y, C x → C y → C (x+y)) {k : ℕ}
    (dim : Module.finrank ℝ X ≤ 2^k) : ConeBound C k := by
  classical
  intro F δ hd hom defect
  have hf : F 0 = 0 := by simpa using hom 0 0 le_rfl zero
  apply Diagonal.ofSmallRelations C scale F hom _ (by positivity)
  intro s t v hv hc he
  have basic := binary zero add hd hf (fun x y hx hy =>
    (defect x y hx hy).trans (mul_le_mul_of_nonneg_left (norm_add_le x y) hd)) hv k
  have side (a b : Finset (Subtype C)) (h : a.card+b.card ≤ Module.finrank ℝ X+1)
      (e : ∑ i ∈ a, v i = ∑ i ∈ b, v i) :
      |F (∑ i ∈ a, v i) - ∑ i ∈ a, F (v i)| ≤ (k:ℝ)*δ*∑ i ∈ a, ‖v i‖ := by
    by_cases ha : a.card ≤ 2^k
    · exact basic a ha
    have hb : b = ∅ := card_eq_zero.mp (by omega)
    rw [hb,sum_empty] at e
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < a.card by omega)
    have h1 := basic (a.erase i) (by rw [card_erase_of_mem hi]; omega)
    have h2 := defect _ _ (sum_mem zero add hv (a.erase i)) (hv i)
    rw [sum_erase_add _ _ hi,e,norm_zero,mul_zero,abs_le] at h2
    have h3 := abs_le.mp h1
    rw [e,← sum_erase_add a (fun j => F (v j)) hi,
      ← sum_erase_add a (fun j => ‖v j‖) hi,abs_le]
    have hi' : 0 ≤ (k:ℝ)*δ*‖v i‖ := by positivity
    constructor <;> linarith only [h2,h3,hi']
  have a := abs_le.mp (side s t hc he)
  have b := abs_le.mp (side t s (by omega) he.symm)
  rw [he] at a
  linarith only [a,b]

variable {n k : ℕ}

theorem realMatrix (h : n*n+1 ≤ 2^k) : RealBound (selfAdjoint (Mat n)) k := by
  letI := finiteSelf (Mat n)
  exact realDepth ((Nat.add_le_add_right (matrixDim n) 1).trans h)

theorem positiveMatrixDepth (h : n*n ≤ 2^k) : ConeBound (Positive (A := Mat n)) k := by
  letI := finiteSelf (Mat n)
  exact sharpCone _ positiveData.zero positiveData.scale positiveData.add ((matrixDim n).trans h)

theorem matrixDepth (h : n*n ≤ 2^k) : ConeBound (@psd n) k :=
  extendMatrix ((saIffPositive _).mpr (positiveMatrixDepth h))

theorem signedDepth (h : n*n ≤ 2^k) : Dyadic.SignedBound (Mat n) (1+4*(k:ℝ)) := by
  apply Dyadic.liftSigned
  intro v ε B hd he hb
  exact cone_to_linear positiveData positiveGenerating (by positivity)
    (positiveMatrixDepth h) hd he hb

theorem densityDepth [NeZero n] (h : n*n ≤ 2^k) : DensityBound n (4+8*(k:ℝ)) :=
  cone_to_density (by positivity) (matrixDepth h)

attribute [local instance] Effects.densityMatrixAlgebra

theorem stateDepth [NeZero n] (h : n*n ≤ 2^k) :
    StateBound (Effect (A := Mat n)) (1 : selfAdjoint (Mat n)) (4+8*(k:ℝ)) :=
  density_bound_iff.mp (densityDepth h)

theorem realRange (h : n ≤ 362) : realK (Mat n) ≤ 17 := by
  have e : n*n+1 ≤ 2^17 :=
    (Nat.add_le_add_right (Nat.mul_le_mul h h) 1).trans (by norm_num)
  simpa using best_le (by positivity) (realMatrix e)

theorem matrixRange (h : n ≤ 131072) : matrixK n ≤ 34 := by
  have e : n*n ≤ 2^34 := (Nat.mul_le_mul h h).trans (by norm_num)
  simpa using best_le (by positivity) (matrixDepth e)

theorem signedRange (h : n ≤ 362) : best (Dyadic.SignedBound (Mat n)) ≤ 69 := by
  have e : n*n ≤ 2^17 := (Nat.mul_le_mul h h).trans (by norm_num)
  have g := best_le (by positivity) (signedDepth e)
  norm_num at g
  exact g

theorem densityRange [NeZero n] (h : n ≤ 32) : best (DensityBound n) ≤ 84 := by
  have e : n*n ≤ 2^10 := (Nat.mul_le_mul h h).trans (by norm_num)
  have g := best_le (by positivity) (densityDepth e)
  norm_num at g
  exact g

theorem stateRange [NeZero n] (h : n ≤ 32) :
    best (StateBound (Effect (A := Mat n)) (1 : selfAdjoint (Mat n))) ≤ 84 := by
  have e : n*n ≤ 2^10 := (Nat.mul_le_mul h h).trans (by norm_num)
  have g := best_le (by positivity) (stateDepth e)
  norm_num at g
  exact g

end ConeStability.FiniteDepth
