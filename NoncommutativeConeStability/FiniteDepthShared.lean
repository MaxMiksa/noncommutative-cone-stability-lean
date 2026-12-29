import NoncommutativeConeStability.FiniteDepthMatrix
import NoncommutativeConeStability.FiniteDepthReal

noncomputable section
namespace ConeStability.FiniteDepth
open Finset

open Trees Effects FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {X ι : Type*} [NormedAddCommGroup X]

/-- Separate the top merge from the depth charged to the leaves. -/
theorem rootCharge {C : X → Prop} (zero : C 0) (add : ∀ x y, C x → C y → C (x+y))
    {F : X → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (hf : F 0 = 0)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    {v : ι → X} (hv : ∀ i, C (v i)) (k : ℕ) (s : Finset ι) (hs : s.card ≤ 2^k*2) :
    |F (∑ i ∈ s, v i) - ∑ i ∈ s, F (v i)| ≤
      (k:ℝ)*δ*(∑ i ∈ s, ‖v i‖) + δ*‖∑ i ∈ s, v i‖ := by
  classical
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (s := s) (Nat.div_le_self s.card 2)
  have hu : (s \ t).card ≤ 2^k := by rw [card_sdiff ht]; omega
  have basic := binary zero add hd hf (fun x y hx hy =>
    (defect x y hx hy).trans (mul_le_mul_of_nonneg_left (norm_add_le x y) hd)) hv k
  have ha := abs_le.mp (basic (s \ t) hu)
  have hb := abs_le.mp (basic t (by omega))
  have hh := abs_le.mp (defect _ _ (sum_mem zero add hv (s \ t)) (sum_mem zero add hv t))
  rw [sum_sdiff ht (f := v)] at hh
  rw [← sum_sdiff ht (f := fun i => F (v i)),← sum_sdiff ht (f := fun i => ‖v i‖),abs_le]
  constructor <;> linarith only [ha,hb,hh]

/-- With more than twice the half-depth capacity on one side, the other side
    saves a full level. Its mass dominates the common root. -/
theorem sharedRoot {C : X → Prop} (zero : C 0) (add : ∀ x y, C x → C y → C (x+y))
    {F : X → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (hf : F 0 = 0)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    {v : ι → X} (hv : ∀ i, C (v i)) (k : ℕ) (s t : Finset ι)
    (hs : s.card ≤ 2^(k+1)*2) (ht : t.card ≤ 2^k)
    (he : ∑ i ∈ s, v i = ∑ i ∈ t, v i) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      ((k:ℝ)+1)*δ*((∑ i ∈ s, ‖v i‖)+∑ i ∈ t, ‖v i‖) := by
  have a := abs_le.mp (rootCharge zero add hd hf defect hv (k+1) s hs)
  have b := abs_le.mp (binary zero add hd hf (fun x y hx hy =>
    (defect x y hx hy).trans (mul_le_mul_of_nonneg_left (norm_add_le x y) hd)) hv k t ht)
  rw [he,Nat.cast_succ] at a
  have c := mul_le_mul_of_nonneg_left (norm_sum_le t v) hd
  rw [abs_le]
  constructor <;> linarith only [a,b,c]

theorem coneExtended [NormedSpace ℝ X] [Module.Finite ℝ X]
    (C : X → Prop) (zero : C 0)
    (scale : ∀ (a : ℝ) x, 0 ≤ a → C x → C (a • x))
    (add : ∀ x y, C x → C y → C (x+y)) {k : ℕ}
    (dim : Module.finrank ℝ X ≤ 3*2^k) : ConeBound C ((k:ℝ)+1) := by
  intro F δ hd hom defect
  have hf : F 0 = 0 := by simpa using hom 0 0 le_rfl zero
  apply Diagonal.ofSmallRelations C scale F hom _ (by positivity)
  intro s t v hv hc he
  have hpow : 0 < 2^k := by positivity
  have bound := sharedRoot zero add hd hf defect hv k
  by_cases hs : s.card ≤ 2^(k+1)
  · by_cases ht : t.card ≤ 2^(k+1)
    · have basic := binary zero add hd hf (fun x y hx hy =>
        (defect x y hx hy).trans (mul_le_mul_of_nonneg_left (norm_add_le x y) hd)) hv (k+1)
      have a := abs_le.mp (basic s hs)
      have b := abs_le.mp (basic t ht)
      rw [he,Nat.cast_succ] at a
      rw [Nat.cast_succ] at b
      linarith only [a,b]
    rw [pow_succ] at ht
    have h := bound t s (by rw [pow_succ]; omega) (by omega) he.symm
    rw [abs_sub_comm,add_comm (∑ i ∈ t, ‖v i‖)] at h
    exact (le_abs_self _).trans h
  rw [pow_succ] at hs
  exact (le_abs_self _).trans (bound s t (by rw [pow_succ]; omega) (by omega) he)

variable {n k : ℕ}

theorem positiveExtended (h : n*n ≤ 3*2^k) :
    ConeBound (Positive (A := Mat n)) ((k:ℝ)+1) := by
  letI := finiteSelf (Mat n)
  exact coneExtended _ positiveData.zero positiveData.scale positiveData.add ((matrixDim n).trans h)

theorem matrixExtendedDepth (h : n*n ≤ 3*2^k) : ConeBound (@psd n) ((k:ℝ)+1) :=
  extendMatrix ((saIffPositive _).mpr (positiveExtended h))

theorem signedExtendedDepth (h : n*n ≤ 3*2^k) :
    Dyadic.SignedBound (Mat n) (1+4*((k:ℝ)+1)) := by
  apply Dyadic.liftSigned
  intro v ε B hd he hb
  exact cone_to_linear positiveData positiveGenerating (by positivity)
    (positiveExtended h) hd he hb

theorem matrixExtended (h : n ≤ 160529) : matrixK n ≤ 34 := by
  have e : n*n ≤ 3*2^33 := (Nat.mul_le_mul h h).trans (by norm_num)
  have g := best_le (by positivity) (matrixExtendedDepth e)
  norm_num at g
  exact g

theorem signedExtended (h : n ≤ 443) : best (Dyadic.SignedBound (Mat n)) ≤ 69 := by
  have e : n*n ≤ 3*2^16 := (Nat.mul_le_mul h h).trans (by norm_num)
  have g := best_le (by positivity) (signedExtendedDepth e)
  norm_num at g
  exact g

theorem densityExtended [NeZero n] (h : n ≤ 39) : DensityBound n 84 := by
  have e : n*n ≤ 3*2^9 := (Nat.mul_le_mul h h).trans (by norm_num)
  have g := cone_to_density (by positivity) (matrixExtendedDepth e)
  norm_num at g
  exact g

attribute [local instance] Effects.densityMatrixAlgebra

theorem stateExtended [NeZero n] (h : n ≤ 39) :
    best (StateBound (Effect (A := Mat n)) (1 : selfAdjoint (Mat n))) ≤ 84 :=
  best_le (by norm_num) (density_bound_iff.mp (densityExtended h))

end ConeStability.FiniteDepth
