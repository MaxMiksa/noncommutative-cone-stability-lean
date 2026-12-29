import NoncommutativeConeStability.Trees

noncomputable section
namespace ConeStability.FiniteDepth
open Finset

variable {X ι : Type*} [NormedAddCommGroup X]

theorem sum_mem {C : X → Prop} (zero : C 0) (add : ∀ x y, C x → C y → C (x+y))
    {v : ι → X} (hv : ∀ i, C (v i)) (s : Finset ι) : C (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih => rw [sum_insert hi]; exact add _ _ (hv i) ih

/-- A binary tree of depth at most k charges each leaf at most k times. -/
theorem binary {C : X → Prop} (zero : C 0) (add : ∀ x y, C x → C y → C (x+y))
    {F : X → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (hf : F 0 = 0)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*(‖x‖+‖y‖))
    {v : ι → X} (hv : ∀ i, C (v i)) (k : ℕ) (s : Finset ι) (hs : s.card ≤ 2^k) :
    |F (∑ i ∈ s, v i) - ∑ i ∈ s, F (v i)| ≤ (k:ℝ)*δ*∑ i ∈ s, ‖v i‖ := by
  classical
  induction k generalizing s with
  | zero =>
    rw [pow_zero] at hs
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h,hf]
    obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hs (card_pos.mpr h))
    simp
  | succ k ih =>
    rw [pow_succ] at hs
    obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (s := s) (Nat.div_le_self s.card 2)
    have hu : (s \ t).card ≤ 2^k := by rw [card_sdiff ht]; omega
    have ha := abs_le.mp (ih (s \ t) hu)
    have hb := abs_le.mp (ih t (by omega))
    have hz := defect _ _ (sum_mem zero add hv (s \ t)) (sum_mem zero add hv t)
    have hh := abs_le.mp (hz.trans (mul_le_mul_of_nonneg_left
      (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)) hd))
    rw [sum_sdiff ht (f := v)] at hh
    rw [← sum_sdiff ht (f := fun i => F (v i)),← sum_sdiff ht (f := fun i => ‖v i‖),
      Nat.cast_succ,abs_le]
    constructor <;> linarith only [ha,hb,hh]

variable [NormedSpace ℝ X] [Module.Finite ℝ X]

theorem compression (C : X → Prop) (zero : C 0)
    (scale : ∀ (a : ℝ) x, 0 ≤ a → C x → C (a • x))
    (add : ∀ x y, C x → C y → C (x+y)) {k : ℕ}
    (dim : Module.finrank ℝ X + 1 ≤ 2^k)
    (F : X → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (hom : ∀ (a : ℝ) x, 0 ≤ a → C x → F (a • x) = a * F x)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*(‖x‖+‖y‖)) :
    ∃ l : X →ₗ[ℝ] ℝ, ∀ x, C x → |F x-l x| ≤ (k:ℝ)*δ*‖x‖ := by
  have hf : F 0 = 0 := by simpa using hom 0 0 le_rfl zero
  apply Diagonal.ofSmallRelations C scale F hom _ (by positivity)
  intro s t v hv hc he
  have a := abs_le.mp (binary zero add hd hf defect hv k s (by omega))
  have b := abs_le.mp (binary zero add hd hf defect hv k t (by omega))
  rw [he] at a
  linarith only [a,b]

theorem realDepth {k : ℕ} (dim : Module.finrank ℝ X + 1 ≤ 2^k) : RealBound X k := by
  intro F δ hd hom defect
  obtain ⟨l,h⟩ := compression (fun _ : X => True) trivial (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) dim F δ hd (fun a x _ _ => hom a x) (fun x y _ _ => defect x y)
  exact ⟨l,fun x => h x trivial⟩

theorem coneDepth (C : X → Prop) (zero : C 0)
    (scale : ∀ (a : ℝ) x, 0 ≤ a → C x → C (a • x))
    (add : ∀ x y, C x → C y → C (x+y)) {k : ℕ}
    (dim : Module.finrank ℝ X + 1 ≤ 2^k) : ConeBound C k := by
  intro F δ hd hom defect
  exact compression C zero scale add dim F δ hd hom (fun x y hx hy =>
    (defect x y hx hy).trans (mul_le_mul_of_nonneg_left (norm_add_le x y) hd))

end ConeStability.FiniteDepth
