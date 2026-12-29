import NoncommutativeConeStability.FiniteDepth
import NoncommutativeConeStability.Results

noncomputable section
namespace ConeStability.FiniteDepth
open Finset

open Trees
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {X ι : Type*} [NormedAddCommGroup X]

/-- An odd function pays no error at the root of a zero sum. -/
theorem zeroSum {F : X → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (hf : F 0 = 0)
    (odd : ∀ x, F (-x) = -F x)
    (defect : ∀ x y, |F (x+y)-F x-F y| ≤ δ*(‖x‖+‖y‖))
    (v : ι → X) {k : ℕ} (s : Finset ι) (hs : s.card ≤ 2^(k+1))
    (he : ∑ i ∈ s, v i = 0) :
    |∑ i ∈ s, F (v i)| ≤ (k:ℝ)*δ*∑ i ∈ s, ‖v i‖ := by
  classical
  rw [pow_succ] at hs
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (s := s) (Nat.div_le_self s.card 2)
  have hu : (s \ t).card ≤ 2^k := by rw [card_sdiff ht]; omega
  have h := binary (C := fun _ : X => True) trivial (fun _ _ _ _ => trivial) hd hf
    (fun x y _ _ => defect x y) (v := v) (fun _ => trivial) k
  have a := abs_le.mp (h (s \ t) hu)
  have b := abs_le.mp (h t (by omega))
  rw [← sum_sdiff ht (f := v)] at he
  rw [eq_neg_of_add_eq_zero_left he,odd] at a
  rw [← sum_sdiff ht (f := fun i => F (v i)),← sum_sdiff ht (f := fun i => ‖v i‖),abs_le]
  constructor <;> linarith only [a,b]

/-- Orient both sides into a single signed relation before bisecting. -/
theorem realBalanced [NormedSpace ℝ X] [Module.Finite ℝ X] {k : ℕ}
    (dim : Module.finrank ℝ X+1 ≤ 2^(k+1)) : RealBound X k := by
  classical
  intro F δ hd hom defect
  have hf : F 0 = 0 := by simpa using hom 0 0
  have odd (x : X) : F (-x) = -F x := by simpa using hom (-1) x
  suffices h : ∃ l : X →ₗ[ℝ] ℝ, ∀ x, True → |F x-l x| ≤ (k:ℝ)*δ*‖x‖ from
    h.imp (fun _ g x => g x trivial)
  apply Diagonal.ofSmallRelations (fun _ => True) (fun _ _ _ _ => trivial)
    F (fun a x _ _ => hom a x) _ (by positivity)
  intro s t v _ hc he
  let w : s ⊕ t → X := Sum.elim (fun i => v i.val) (fun i => -v i.val)
  have hw : ∑ i, w i = 0 := by
    simp only [Fintype.sum_sum_type,w,Sum.elim_inl,Sum.elim_inr,sum_neg_distrib,
      s.sum_coe_sort v,t.sum_coe_sort v,he,add_neg_cancel]
  have hcard : (univ : Finset (s ⊕ t)).card ≤ 2^(k+1) := by
    simpa using hc.trans dim
  have h := zeroSum hd hf odd defect w univ hcard hw
  simp only [Fintype.sum_sum_type,w,Sum.elim_inl,Sum.elim_inr,odd,norm_neg,
    sum_neg_distrib,s.sum_coe_sort (fun i => F (v i)),t.sum_coe_sort (fun i => F (v i)),
    s.sum_coe_sort (fun i => ‖v i‖),t.sum_coe_sort (fun i => ‖v i‖),← sub_eq_add_neg] at h
  exact (le_abs_self _).trans h

theorem realExtended {n : ℕ} (h : n ≤ 511) : realK (Mat n) ≤ 17 := by
  letI := finiteSelf (Mat n)
  have e : Module.finrank ℝ (selfAdjoint (Mat n))+1 ≤ 2^(17+1) :=
    (Nat.add_le_add_right ((matrixDim n).trans (Nat.mul_le_mul h h)) 1).trans (by norm_num)
  simpa using best_le (by positivity) (realBalanced (k := 17) e)

end ConeStability.FiniteDepth
