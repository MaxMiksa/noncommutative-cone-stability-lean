import NoncommutativeConeStability.Diagonal
import NoncommutativeConeStability.Bridges
import NoncommutativeConeStability.Chart
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace ConeStability.Trees

open Finset

noncomputable section

/-- Allocate the most expensive leaves to the shallower subtree. -/
theorem splitWeights {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (k l : ℕ) (s : Finset ι) (hc : s.card ≤ k+l) :
    ∃ t : Finset ι, t ⊆ s ∧ s.card ≤ k+t.card ∧ t.card ≤ l ∧
      ((k : ℝ)+l) * (∑ i ∈ t, w i) ≤ (l : ℝ) * ∑ i ∈ s, w i := by
  classical
  induction k generalizing s with
  | zero => exact ⟨s,Subset.rfl,by omega,by omega,by simp⟩
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      exact ⟨∅,Subset.rfl,by simp,by simp,by simp⟩
    obtain ⟨i,hi,hm⟩ := s.exists_max_image w h
    obtain ⟨t,ht,ha,hb,he⟩ := ih (s.erase i) (by rw [card_erase_of_mem hi]; omega)
    refine ⟨t,ht.trans (erase_subset _ _),?_,hb,?_⟩
    · rw [card_erase_of_mem hi] at ha
      omega
    · have hm' : ∑ j ∈ t, w j ≤ (l : ℝ) * w i := by
        calc
          _ ≤ ∑ _j ∈ t, w i := sum_le_sum (fun j hj => hm j (mem_of_mem_erase (ht hj)))
          _ = (t.card : ℝ)*w i := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (hw i)
      rw [sum_erase_eq_sub hi] at he
      push_cast
      linarith

variable {X ι : Type*} [NormedAddCommGroup X]

structure Data (X : Type*) [NormedAddCommGroup X] where
  C : X → Prop
  F : X → ℝ
  δ : ℝ
  zero : C 0
  add : ∀ x y, C x → C y → C (x+y)
  mono : ∀ x y, C x → C y → ‖x‖ ≤ ‖x+y‖
  nonneg : 0 ≤ δ
  atZero : F 0 = 0
  defect : ∀ x y, C x → C y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖

namespace Data
variable (D : Data X)

def mass (v : ι → X) (s : Finset ι) : ℝ := ∑ i ∈ s, D.δ * ‖v i‖
def root (v : ι → X) (s : Finset ι) : ℝ := D.δ * ‖∑ i ∈ s, v i‖
def err (v : ι → X) (s : Finset ι) : ℝ :=
  |D.F (∑ i ∈ s, v i) - ∑ i ∈ s, D.F (v i)|

theorem root_le (v : ι → X) (s : Finset ι) : D.root v s ≤ D.mass v s := by
  unfold mass root
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) D.nonneg

theorem positive (v : ι → X) (hv : ∀ i, D.C (v i)) (s : Finset ι) :
    D.C (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.zero
  | @insert i s hi ih => rw [sum_insert hi]; exact D.add _ _ (hv i) ih

theorem root_mono (v : ι → X) (hv : ∀ i, D.C (v i)) {s t : Finset ι} (h : t ⊆ s) :
    D.root v t ≤ D.root v s := by
  classical
  have a := D.mono _ _ (D.positive v hv t) (D.positive v hv (s \ t))
  rw [add_comm,sum_sdiff h] at a
  exact mul_le_mul_of_nonneg_left a D.nonneg

theorem merge [DecidableEq ι] (v : ι → X) (hv : ∀ i, D.C (v i))
    {s t : Finset ι} (h : t ⊆ s) :
    D.err v s ≤ D.root v s + D.err v (s \ t) + D.err v t := by
  have z := D.defect _ _ (D.positive v hv (s \ t)) (D.positive v hv t)
  rw [sum_sdiff h,abs_le] at z
  unfold err root
  have a := abs_le.mp (le_refl |D.F (∑ i ∈ s \ t, v i) - ∑ i ∈ s \ t, D.F (v i)|)
  have b := abs_le.mp (le_refl |D.F (∑ i ∈ t, v i) - ∑ i ∈ t, D.F (v i)|)
  rw [abs_le]
  constructor <;> linarith only [a,b,z,sum_sdiff h (f := fun i => D.F (v i))]

/-- A linear majorant with coefficients for root cost and total leaf mass. -/
def Line (v : ι → X) (n : ℕ) (c d : ℝ) : Prop :=
  ∀ s : Finset ι, s.card ≤ n → D.err v s ≤ c * D.root v s + d * D.mass v s

variable {D} {v : ι → X}

theorem leaf : D.Line v 1 0 0 := by
  intro s hs
  rcases Nat.eq_zero_or_pos s.card with h|h
  · simp [err,card_eq_zero.mp h,D.atZero]
  obtain ⟨i,hi⟩ := card_eq_one.mp (show s.card = 1 by omega)
  simp [err,hi]

theorem Line.join {k l : ℕ} {a b c d u w : ℝ}
    (A : D.Line v k a b) (B : D.Line v l c d) (hv : ∀ i, D.C (v i))
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hbd : b ≤ d)
    (hp : 0 < (k : ℝ) + l)
    (hu : u = 1 + a + c) (hw : w * ((k : ℝ) + l) = b*k + d*l) :
    D.Line v (k+l) u w := by
  classical
  intro s hs
  obtain ⟨t,ht,htk,htl,h⟩ := splitWeights (fun i => D.δ * ‖v i‖)
    (fun i => mul_nonneg D.nonneg (norm_nonneg _)) k l s hs
  have e := A (s \ t) (by rw [card_sdiff ht]; omega)
  have f := B t htl
  have r := mul_le_mul_of_nonneg_left (D.root_mono v hv (sdiff_subset (t := t) (s := s))) ha
  have q := mul_le_mul_of_nonneg_left (D.root_mono v hv ht) hc
  have hm : D.mass v (s \ t) + D.mass v t = D.mass v s := sum_sdiff ht
  have g : b*D.mass v (s \ t) + d*D.mass v t ≤ w*D.mass v s := by
    change ((k : ℝ)+l)*D.mass v t ≤ (l : ℝ)*D.mass v s at h
    rw [show D.mass v (s \ t) = D.mass v s - D.mass v t by linarith only [hm]]
    apply le_of_mul_le_mul_left _ hp
    have hg := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hbd)
    have hh := congrArg (fun z => z * D.mass v s) hw
    dsimp at hh
    linarith only [hg,hh]
  rw [hu]
  linarith only [D.merge v hv ht,e,f,r,q,g]

theorem Line.uncap {n : ℕ} {a b w : ℝ} (A : D.Line v n a b)
    (ha : 0 ≤ a) (hw : w = a+b) : D.Line v n 0 w := by
  intro s hs
  rw [hw]
  linarith only [A s hs,mul_le_mul_of_nonneg_left (D.root_le v s) ha]

end Data

namespace Data

variable {D : Data X} {v : ι → X}

theorem line2 (hv : ∀ i, D.C (v i)) : D.Line v 2 1 (0/2) := by
  apply Line.join (leaf (D := D) (v := v)) (leaf (D := D) (v := v)) hv <;> norm_num

theorem free2 (hv : ∀ i, D.C (v i)) : D.Line v 2 0 (2/2) := by
  apply Line.uncap (line2 hv) <;> norm_num

theorem line3 (hv : ∀ i, D.C (v i)) : D.Line v 3 1 (2/3) := by
  apply Line.join (leaf (D := D) (v := v)) (free2 hv) hv <;> norm_num

theorem free3 (hv : ∀ i, D.C (v i)) : D.Line v 3 0 (5/3) := by
  apply Line.uncap (line3 hv) <;> norm_num

theorem line4 (hv : ∀ i, D.C (v i)) : D.Line v 4 1 (4/4) := by
  apply Line.join (free2 hv) (free2 hv) hv <;> norm_num

theorem free4 (hv : ∀ i, D.C (v i)) : D.Line v 4 0 (8/4) := by
  apply Line.uncap (line4 hv) <;> norm_num

theorem line5 (hv : ∀ i, D.C (v i)) : D.Line v 5 1 (7/5) := by
  apply Line.join (free2 hv) (free3 hv) hv <;> norm_num

theorem free5 (hv : ∀ i, D.C (v i)) : D.Line v 5 0 (12/5) := by
  apply Line.uncap (line5 hv) <;> norm_num

theorem line6 (hv : ∀ i, D.C (v i)) : D.Line v 6 1 (10/6) := by
  apply Line.join (free3 hv) (free3 hv) hv <;> norm_num

theorem free6 (hv : ∀ i, D.C (v i)) : D.Line v 6 0 (16/6) := by
  apply Line.uncap (line6 hv) <;> norm_num

theorem line7 (hv : ∀ i, D.C (v i)) : D.Line v 7 1 (13/7) := by
  apply Line.join (free3 hv) (free4 hv) hv <;> norm_num

theorem free7 (hv : ∀ i, D.C (v i)) : D.Line v 7 0 (20/7) := by
  apply Line.uncap (line7 hv) <;> norm_num

theorem line8 (hv : ∀ i, D.C (v i)) : D.Line v 8 1 (16/8) := by
  apply Line.join (free4 hv) (free4 hv) hv <;> norm_num

theorem free8 (hv : ∀ i, D.C (v i)) : D.Line v 8 0 (24/8) := by
  apply Line.uncap (line8 hv) <;> norm_num

theorem line9 (hv : ∀ i, D.C (v i)) : D.Line v 9 1 (20/9) := by
  apply Line.join (free4 hv) (free5 hv) hv <;> norm_num

theorem line10 (hv : ∀ i, D.C (v i)) : D.Line v 10 1 (24/10) := by
  apply Line.join (free5 hv) (free5 hv) hv <;> norm_num

theorem line11 (hv : ∀ i, D.C (v i)) : D.Line v 11 1 (28/11) := by
  apply Line.join (free5 hv) (free6 hv) hv <;> norm_num

theorem line12 (hv : ∀ i, D.C (v i)) : D.Line v 12 1 (32/12) := by
  apply Line.join (free6 hv) (free6 hv) hv <;> norm_num

theorem line13 (hv : ∀ i, D.C (v i)) : D.Line v 13 1 (36/13) := by
  apply Line.join (free6 hv) (free7 hv) hv <;> norm_num

theorem line14 (hv : ∀ i, D.C (v i)) : D.Line v 14 1 (40/14) := by
  apply Line.join (free7 hv) (free7 hv) hv <;> norm_num

theorem line15 (hv : ∀ i, D.C (v i)) : D.Line v 15 1 (44/15) := by
  apply Line.join (free7 hv) (free8 hv) hv <;> norm_num

theorem line16 (hv : ∀ i, D.C (v i)) : D.Line v 16 1 (48/16) := by
  apply Line.join (free8 hv) (free8 hv) hv <;> norm_num

theorem cap9 (hv : ∀ i, D.C (v i)) : D.Line v 9 2 (15/9) := by
  apply Line.join (line5 hv) (free4 hv) hv <;> norm_num

theorem cap14 (hv : ∀ i, D.C (v i)) : D.Line v 14 3 (26/14) := by
  apply Line.join (line7 hv) (line7 hv) hv <;> norm_num

theorem cap15 (hv : ∀ i, D.C (v i)) : D.Line v 15 2 (36/15) := by
  apply Line.join (line8 hv) (free7 hv) hv <;> norm_num

theorem cap16 (hv : ∀ i, D.C (v i)) : D.Line v 16 3 (32/16) := by
  apply Line.join (line8 hv) (line8 hv) hv <;> norm_num

def Row (D : Data X) (v : ι → X) (r s : ℕ) (K : ℝ) : Prop :=
  ∀ a b : Finset ι, a.card ≤ r → b.card ≤ s → D.root v a = D.root v b →
    D.err v a + D.err v b ≤ K * (D.mass v a + D.mass v b)

theorem row2_1 (hv : ∀ i, D.C (v i)) : D.Row v 1 2 (1/2) := by
  intro a b ha hb eq
  have x := (leaf (D := D) (v := v)) a ha
  have y := line2 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row3_1 (hv : ∀ i, D.C (v i)) : D.Row v 1 3 (5/6) := by
  intro a b ha hb eq
  have x := (leaf (D := D) (v := v)) a ha
  have y := line3 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row3_2 (hv : ∀ i, D.C (v i)) : D.Row v 2 2 (1) := by
  intro a b ha hb eq
  have x := line2 hv a ha
  have y := line2 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row4_1 (hv : ∀ i, D.C (v i)) : D.Row v 1 4 (1) := by
  intro a b ha hb eq
  have x := (leaf (D := D) (v := v)) a ha
  have y := line4 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row4_2 (hv : ∀ i, D.C (v i)) : D.Row v 2 3 (4/3) := by
  intro a b ha hb eq
  have x := line2 hv a ha
  have y := line3 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row9_1 (hv : ∀ i, D.C (v i)) : D.Row v 1 9 (25/14) := by
  intro a b ha hb eq
  have x := (leaf (D := D) (v := v)) a ha
  have y := line9 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  have z := cap9 hv b hb
  linarith [D.root_le v a,D.root_le v b]

theorem row9_2 (hv : ∀ i, D.C (v i)) : D.Row v 2 8 (2) := by
  intro a b ha hb eq
  have x := line2 hv a ha
  have y := line8 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row9_3 (hv : ∀ i, D.C (v i)) : D.Row v 3 7 (95/42) := by
  intro a b ha hb eq
  have x := line3 hv a ha
  have y := line7 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row9_4 (hv : ∀ i, D.C (v i)) : D.Row v 4 6 (7/3) := by
  intro a b ha hb eq
  have x := line4 hv a ha
  have y := line6 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row9_5 (hv : ∀ i, D.C (v i)) : D.Row v 5 5 (12/5) := by
  intro a b ha hb eq
  have x := line5 hv a ha
  have y := line5 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row16_1 (hv : ∀ i, D.C (v i)) : D.Row v 1 16 (7/3) := by
  intro a b ha hb eq
  have x := (leaf (D := D) (v := v)) a ha
  have y := line16 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  have z := cap16 hv b hb
  linarith [D.root_le v a,D.root_le v b]

theorem row16_2 (hv : ∀ i, D.C (v i)) : D.Row v 2 15 (60/23) := by
  intro a b ha hb eq
  have x := line2 hv a ha
  have y := line15 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  have z := cap15 hv b hb
  linarith [D.root_le v a,D.root_le v b]

theorem row16_3 (hv : ∀ i, D.C (v i)) : D.Row v 3 14 (176/63) := by
  intro a b ha hb eq
  have x := line3 hv a ha
  have y := line14 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  have z := cap14 hv b hb
  linarith [D.root_le v a,D.root_le v b]

theorem row16_4 (hv : ∀ i, D.C (v i)) : D.Row v 4 13 (75/26) := by
  intro a b ha hb eq
  have x := line4 hv a ha
  have y := line13 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row16_5 (hv : ∀ i, D.C (v i)) : D.Row v 5 12 (91/30) := by
  intro a b ha hb eq
  have x := line5 hv a ha
  have y := line12 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row16_6 (hv : ∀ i, D.C (v i)) : D.Row v 6 11 (205/66) := by
  intro a b ha hb eq
  have x := line6 hv a ha
  have y := line11 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row16_7 (hv : ∀ i, D.C (v i)) : D.Row v 7 10 (219/70) := by
  intro a b ha hb eq
  have x := line7 hv a ha
  have y := line10 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem row16_8 (hv : ∀ i, D.C (v i)) : D.Row v 8 9 (28/9) := by
  intro a b ha hb eq
  have x := line8 hv a ha
  have y := line9 hv b hb
  have p : 0 ≤ D.root v a := mul_nonneg D.nonneg (norm_nonneg _)
  linarith [D.root_le v a,D.root_le v b]

theorem Row.weaken {r s : ℕ} {K L : ℝ} (h : D.Row v r s K) (hKL : K ≤ L) :
    D.Row v r s L := by
  intro a b ha hb eq
  have nn (t) : 0 ≤ D.mass v t :=
    sum_nonneg fun _ _ => mul_nonneg D.nonneg (norm_nonneg _)
  exact (h a b ha hb eq).trans (mul_le_mul_of_nonneg_right hKL (add_nonneg (nn _) (nn _)))

def Table (D : Data X) (v : ι → X) (m : ℕ) (K : ℝ) : Prop :=
  ∀ a b : Finset ι, 0 < a.card → a.card ≤ b.card → a.card + b.card ≤ m+1 →
    D.root v a = D.root v b → D.err v a + D.err v b ≤ K * (D.mass v a + D.mass v b)

theorem table2 (hv : ∀ i, D.C (v i)) : D.Table v 2 (1/2) := by
  intro a b ha hb hc eq
  have h : a.card = 1 := by omega
  exact ((row2_1 hv).weaken (L := 1/2) (by norm_num)) a b h.le (by omega) eq

theorem table3 (hv : ∀ i, D.C (v i)) : D.Table v 3 (1) := by
  intro a b ha hb hc eq
  have h : a.card = 1 ∨ a.card = 2 := by omega
  rcases h with h|h
  · exact ((row3_1 hv).weaken (L := 1) (by norm_num)) a b h.le (by omega) eq
  · exact ((row3_2 hv).weaken (L := 1) (by norm_num)) a b h.le (by omega) eq

theorem table4 (hv : ∀ i, D.C (v i)) : D.Table v 4 (4/3) := by
  intro a b ha hb hc eq
  have h : a.card = 1 ∨ a.card = 2 := by omega
  rcases h with h|h
  · exact ((row4_1 hv).weaken (L := 4/3) (by norm_num)) a b h.le (by omega) eq
  · exact ((row4_2 hv).weaken (L := 4/3) (by norm_num)) a b h.le (by omega) eq

theorem table9 (hv : ∀ i, D.C (v i)) : D.Table v 9 (12/5) := by
  intro a b ha hb hc eq
  have h : a.card = 1 ∨ a.card = 2 ∨ a.card = 3 ∨ a.card = 4 ∨ a.card = 5 := by omega
  rcases h with h|h|h|h|h
  · exact ((row9_1 hv).weaken (L := 12/5) (by norm_num)) a b h.le (by omega) eq
  · exact ((row9_2 hv).weaken (L := 12/5) (by norm_num)) a b h.le (by omega) eq
  · exact ((row9_3 hv).weaken (L := 12/5) (by norm_num)) a b h.le (by omega) eq
  · exact ((row9_4 hv).weaken (L := 12/5) (by norm_num)) a b h.le (by omega) eq
  · exact ((row9_5 hv).weaken (L := 12/5) (by norm_num)) a b h.le (by omega) eq

theorem table16 (hv : ∀ i, D.C (v i)) : D.Table v 16 (219/70) := by
  intro a b ha hb hc eq
  have h : a.card = 1 ∨ a.card = 2 ∨ a.card = 3 ∨ a.card = 4 ∨ a.card = 5 ∨ a.card = 6 ∨ a.card = 7 ∨ a.card = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h
  · exact ((row16_1 hv).weaken (L := 219/70) (by norm_num)) a b h.le (by omega) eq
  · exact ((row16_2 hv).weaken (L := 219/70) (by norm_num)) a b h.le (by omega) eq
  · exact ((row16_3 hv).weaken (L := 219/70) (by norm_num)) a b h.le (by omega) eq
  · exact ((row16_4 hv).weaken (L := 219/70) (by norm_num)) a b h.le (by omega) eq
  · exact ((row16_5 hv).weaken (L := 219/70) (by norm_num)) a b h.le (by omega) eq
  · exact ((row16_6 hv).weaken (L := 219/70) (by norm_num)) a b h.le (by omega) eq
  · exact ((row16_7 hv).weaken (L := 219/70) (by norm_num)) a b h.le (by omega) eq
  · exact ((row16_8 hv).weaken (L := 219/70) (by norm_num)) a b h.le (by omega) eq

theorem zeroCost (hv : ∀ i, D.C (v i)) {s : Finset ι}
    (h : D.root v s = 0) (hd : 0 < D.δ) : D.err v s = 0 := by
  classical
  have hz (i) (hi : i ∈ s) : v i = 0 := by
    have he := D.root_mono v hv (singleton_subset_iff.mpr hi)
    rw [h] at he
    simp only [root,sum_singleton] at he
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right he hd)
  have a : (∑ i ∈ s, v i) = 0 := sum_eq_zero hz
  have b : (∑ i ∈ s, D.F (v i)) = 0 := sum_eq_zero fun i hi => by rw [hz i hi,D.atZero]
  simp [err,a,b,D.atZero]

theorem Table.apply {m : ℕ} {K : ℝ} (tab : D.Table v m K)
    (hK : 0 ≤ K) (hv : ∀ i, D.C (v i))
    (s t : Finset ι) (hc : s.card + t.card ≤ m+1)
    (he : ∑ i ∈ s, v i = ∑ i ∈ t, v i) :
    ∑ i ∈ s, D.F (v i) - ∑ i ∈ t, D.F (v i) ≤
      K*D.δ*((∑ i ∈ s, ‖v i‖) + ∑ i ∈ t, ‖v i‖) := by
  have eq : D.root v s = D.root v t := by simp only [root,he]
  have a : D.err v s + D.err v t ≤ K * (D.mass v s + D.mass v t) := by
    by_cases hs : 0 < s.card ∧ 0 < t.card
    · rcases le_total s.card t.card with h|h
      · exact tab s t hs.1 h hc eq
      · rw [add_comm (D.err _ _),add_comm (D.mass _ _)]
        exact tab t s hs.2 h (by omega) eq.symm
    have hzero (u : Finset ι) (hu : u.card = 0) : D.root v u = 0 := by
      simp [root,card_eq_zero.mp hu]
    have hr : D.root v s = 0 := by
      rcases (show s.card = 0 ∨ t.card = 0 by omega) with h|h
      · exact hzero _ h
      · exact eq.trans (hzero _ h)
    have hz (u : Finset ι) (hu : D.root v u = 0) : D.err v u = 0 := by
      rcases D.nonneg.eq_or_lt with h|h
      · have add (x y) (hx : D.C x) (hy : D.C y) : D.F (x+y) = D.F x + D.F y := by
          have q := D.defect x y hx hy
          rw [← h,zero_mul,abs_nonpos_iff,sub_eq_zero] at q
          linarith
        have aux (a : Finset ι) : D.F (∑ i ∈ a, v i) = ∑ i ∈ a, D.F (v i) := by
          classical
          induction a using Finset.induction_on with
          | empty => simpa using D.atZero
          | @insert i a hi ih =>
            rw [sum_insert hi,sum_insert hi,add _ _ (hv i) (D.positive v hv a),ih]
        simp only [err,aux,sub_self,abs_zero]
      · exact zeroCost hv hu h
    rw [hz s hr,hz t (eq.symm.trans hr),add_zero]
    exact mul_nonneg hK (add_nonneg (hr ▸ D.root_le v s : 0 ≤ D.mass v s)
      (le_trans (by rw [← eq,hr]) (D.root_le v t)))
  simp only [err,mass,← mul_sum,← mul_add,he] at a
  rw [mul_assoc K]
  linarith only [a,neg_le_abs (D.F (∑ i ∈ t, v i) - ∑ i ∈ s, D.F (v i)),
    le_abs_self (D.F (∑ i ∈ t, v i) - ∑ i ∈ t, D.F (v i))]

end Data

theorem finiteCone [NormedSpace ℝ X] [Module.Finite ℝ X]
    (C : X → Prop) (zero : C 0)
    (sm : ∀ (t : ℝ) x, 0 ≤ t → C x → C (t • x))
    (add : ∀ x y, C x → C y → C (x+y))
    (mono : ∀ x y, C x → C y → ‖x‖ ≤ ‖x+y‖)
    (m : ℕ) (dim : Module.finrank ℝ X ≤ m) (K : ℝ) (hK : 0 ≤ K)
    (tab : ∀ (D : Data X) (v : Subtype C → X), (∀ i, D.C (v i)) → D.Table v m K) :
    ConeBound C K := by
  intro F δ hd hom defect
  have hz : F 0 = 0 := by simpa using hom 0 0 le_rfl zero
  let D : Data X := ⟨C,F,δ,zero,add,mono,hd,hz,defect⟩
  apply Diagonal.ofSmallRelations C sm F hom (K*δ) (mul_nonneg hK hd)
  intro s t v hv hc he
  exact (tab D v hv).apply hK hv s t (by omega) he


open scoped Matrix.L2OpNorm

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

scoped instance matrixAlgebra (d : ℕ) : NonUnitalCStarAlgebra (Mat d) where
  norm_mul_self_le := CStarRing.norm_mul_self_le

scoped instance matrixOrder (d : ℕ) : PartialOrder (Mat d) :=
  CStarAlgebra.spectralOrder (Mat d)

scoped instance matrixStarOrder (d : ℕ) : StarOrderedRing (Mat d) :=
  CStarAlgebra.spectralOrderedRing (Mat d)

theorem finiteSelf (A : Type*) [NonUnitalCStarAlgebra A] [Module.Finite ℝ A] :
    Module.Finite ℝ (selfAdjoint A) := by
  let u : selfAdjoint A →ₗ[ℝ] A :=
    { toFun := Subtype.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact Module.Finite.of_injective u (fun _ _ h => Subtype.ext h)

theorem dimSelf (A : Type*) [NonUnitalCStarAlgebra A] [Module.Finite ℝ A] :
    Module.finrank ℝ (selfAdjoint A) + Module.finrank ℝ (selfAdjoint A) ≤
      Module.finrank ℝ A := by
  letI := finiteSelf A
  let u : selfAdjoint A × selfAdjoint A →ₗ[ℝ] A :=
    { toFun := fun x => x.1.val + Complex.I • x.2.val
      map_add' := by
        intro x y
        change x.1.val + y.1.val + Complex.I • (x.2.val + y.2.val) = _
        rw [smul_add]
        abel
      map_smul' := by
        intro a x
        change a • x.1.val + Complex.I • a • x.2.val = a • (x.1.val + Complex.I • x.2.val)
        rw [smul_add,smul_comm] }
  have inj : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    rintro ⟨x,y⟩ h
    change x.val + Complex.I • y.val = 0 at h
    have hs := congrArg star h
    rw [star_add,star_smul,(show IsSelfAdjoint x.val from x.property).star_eq,
      (show IsSelfAdjoint y.val from y.property).star_eq,Complex.star_def,Complex.conj_I,
      neg_smul,star_zero] at hs
    have e : (2 : ℝ) • x.val = 0 := by
      rw [two_smul]
      calc
        _ = (x.val + Complex.I • y.val) + (x.val + -(Complex.I • y.val)) := by abel
        _ = 0 := by rw [h,hs,add_zero]
    have hx := (smul_eq_zero.mp e).resolve_left (by norm_num)
    rw [hx,zero_add] at h
    have hy := (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  rw [← Module.finrank_prod]
  exact LinearMap.finrank_le_finrank_of_injective inj

theorem matrixDim (n : ℕ) : Module.finrank ℝ (selfAdjoint (Mat n)) ≤ n*n := by
  have hc : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq,Module.finrank_prod,Module.finrank_self]
  have h := dimSelf (Mat n)
  rw [show Module.finrank ℝ (Mat n) = n*n*2 by
    simp only [Mat,Module.finrank_matrix,Fintype.card_fin,hc]] at h
  omega

theorem matrixThree : ConeBound (Positive (A := Mat 3)) (12/5) := by
  letI := finiteSelf (Mat 3)
  apply finiteCone (Positive (A := Mat 3)) le_rfl
    (fun t x ht hx => smul_nonneg ht (show 0 ≤ x.val from hx))
    (fun _ _ hx hy => pos_add hx hy) (fun _ _ hx hy => norm_left hx hy)
    9 (matrixDim 3) _ (by norm_num)
  exact fun _ _ hv => Data.table9 hv

theorem matrixFour : ConeBound (Positive (A := Mat 4)) (219/70) := by
  letI := finiteSelf (Mat 4)
  apply finiteCone (Positive (A := Mat 4)) le_rfl
    (fun t x ht hx => smul_nonneg ht (show 0 ≤ x.val from hx))
    (fun _ _ hx hy => pos_add hx hy) (fun _ _ hx hy => norm_left hx hy)
    16 (matrixDim 4) _ (by norm_num)
  exact fun _ _ hv => Data.table16 hv

end

end ConeStability.Trees

namespace ConeStability.Trees

open FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {n : ℕ}

theorem positiveMatrix (x : selfAdjoint (Mat n)) : Positive x ↔ saCone x := by
  change 0 ≤ x.val ↔ Matrix.PosSemidef x.val
  rw [Matrix.posSemidef_iff_eq_transpose_mul_self]
  constructor
  · intro h
    refine ⟨CFC.sqrt x.val,?_⟩
    change x.val = star (CFC.sqrt x.val) * CFC.sqrt x.val
    rw [(IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq,CFC.sqrt_mul_sqrt_self _ h]
  · rintro ⟨y,hy⟩
    rw [hy]
    exact star_mul_self_nonneg y

theorem saIffPositive (K : ℝ) : ConeBound (@saCone n) K ↔
    ConeBound (Positive (A := Mat n)) K := by
  rw [show @saCone n = Positive (A := Mat n) from funext fun x => propext (positiveMatrix x).symm]

theorem extendMatrix {K : ℝ} (h : ConeBound (@saCone n) K) :
    ConeBound (@psd n) K := by
  intro F δ hd hom defect
  let G := fun x : selfAdjoint (Mat n) => F x.val
  obtain ⟨l,hl⟩ := h G δ hd (fun t x ht hx => hom t x.val ht hx)
    (fun x y hx hy => defect x.val y.val hx hy)
  refine ⟨l.comp realProjection,fun x hx => ?_⟩
  have hp : saCone (realProjection x) := by
    unfold saCone
    rw [fixed hx]
    exact hx
  have e := hl _ hp
  change |F (realProjection x).val - l (realProjection x)| ≤
    K*δ*‖(realProjection x).val‖ at e
  rw [fixed hx] at e
  exact e

theorem saThree : ConeBound (@saCone 3) (12/5) := (saIffPositive _).mpr matrixThree

theorem saFour : ConeBound (@saCone 4) (219/70) := (saIffPositive _).mpr matrixFour

theorem psdThree : ConeBound (@psd 3) (12/5) := extendMatrix saThree

theorem psdFour : ConeBound (@psd 4) (219/70) := extendMatrix saFour

theorem separationThree :
    ConeBound (fun x : Fin 3 → ℝ => 0 ≤ x) 1 ∧
    (∀ K, ConeBound (@saCone 3) K → 1 < K) ∧ ConeBound (@saCone 3) (12/5) := by
  exact ⟨Diagonal.upperThree,fun K h => lt_of_lt_of_le (by norm_num)
    (sa_lower (by norm_num : 2 ≤ 3) h),saThree⟩

end ConeStability.Trees


namespace ConeStability.Trees.Envelope

noncomputable section

/-- A leaf is not charged. The larger child comes first at each split. -/
def charge (n : ℕ) : List ℕ := if n ≤ 1 then [] else [n]

def lower : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d+1, n =>
    let a := (n+1)/2
    let b := n/2
    charge a ++ charge b ++ lower d a ++ lower d b

/-- Four levels include every internal node for at most sixteen leaves. -/
def sizes (n : ℕ) := charge n ++ lower 3 n

def value (x : ℝ) : List ℕ → ℝ
  | [] => 0
  | n :: ns => min 1 (n*x) + value x ns

def H (n : ℕ) (a : ℝ) : ℝ := value (a/n) (sizes n)

theorem value_append (x : ℝ) (a b : List ℕ) : value x (a ++ b) = value x a + value x b := by
  induction a with
  | nil => simp [value]
  | cons n ns ih => simp only [List.cons_append,value,ih,add_assoc]

private theorem empty_levels (d : ℕ) : lower d 0 = [] ∧ lower d 1 = [] := by
  induction d with
  | zero => simp [lower]
  | succ d ih =>
    have a : (0+1)/2 = 0 := by decide
    have b : (1+1)/2 = 1 := by decide
    have c : 1/2 = 0 := by decide
    simp [lower,charge,a,b,c,ih.1,ih.2]

variable {X ι : Type*} [NormedAddCommGroup X] {D : Data X} {v : ι → X}

/-- The affine cost is evaluated at a chosen common leaf weight. -/
private def Support (D : Data X) (v : ι → X) (n : ℕ) (x y : ℝ) : Prop :=
  ∃ c d : ℝ, 0 ≤ c ∧ D.Line v n c d ∧ c+d*(n*x) ≤ y

private theorem finish {k l : ℕ} {x y z a b c d : ℝ}
    (hv : ∀ i, D.C (v i)) (hp : 0 < (k:ℝ)+l)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hbd : b ≤ d)
    (A : D.Line v k a b) (B : D.Line v l c d)
    (ey : a+b*(k*x) ≤ y) (ez : c+d*(l*x) ≤ z) :
    Support D v (k+l) x (min 1 (((k:ℝ)+l)*x) + y + z) := by
  let w := (b*k+d*l)/((k:ℝ)+l)
  have hw : w*((k:ℝ)+l) = b*k + d*l := div_mul_cancel₀ _ hp.ne'
  have hj := Data.Line.join A B hv ha hc hbd hp (show 1+a+c = 1+a+c from rfl) hw
  have he : w*(((k:ℝ)+l)*x) = b*(k*x)+d*(l*x) := by
    rw [← mul_assoc,hw]; ring
  have hn : 0 ≤ 1+a+c := by linarith
  rcases le_total 1 (((k:ℝ)+l)*x) with h|h
  · refine ⟨1+a+c,w,hn,hj,?_⟩
    rw [Nat.cast_add,min_eq_left h]
    linarith only [he,ey,ez]
  · have u := Data.Line.uncap hj hn (show 1+a+c+w = 1+a+c+w from rfl)
    refine ⟨0,1+a+c+w,le_rfl,u,?_⟩
    rw [Nat.cast_add,min_eq_right h]
    linarith only [ey,ez,he,mul_le_mul_of_nonneg_right h ha,
      mul_le_mul_of_nonneg_right h hc]

private theorem combine {k l : ℕ} {x y z : ℝ}
    (hv : ∀ i, D.C (v i)) (hp : 0 < (k:ℝ)+l)
    (A : Support D v k x y) (B : Support D v l x z) :
    Support D v (k+l) x (min 1 (((k:ℝ)+l)*x) + y + z) := by
  obtain ⟨a,b,ha,Al,ey⟩ := A
  obtain ⟨c,d,hc,Bl,ez⟩ := B
  rcases le_total b d with h|h
  · exact finish hv hp ha hc h Al Bl ey ez
  · rw [Nat.add_comm k l,add_comm (k:ℝ) (l:ℝ),add_right_comm _ y z]
    exact finish hv (by linarith) hc ha h Bl Al ez ey

private theorem support (hv : ∀ i, D.C (v i)) (x : ℝ) (d n : ℕ)
    (hn : 0 < n) (hu : n ≤ 2^(d+1)) :
    Support D v n x (value x (charge n ++ lower d n)) := by
  have one : Support D v 1 x 0 := ⟨0,0,le_rfl,Data.leaf,by simp⟩
  induction d generalizing n with
  | zero =>
    have h : n = 1 ∨ n = 2 := by norm_num at hu; omega
    rcases h with rfl|rfl
    · simpa [charge,lower,value] using one
    · have t := combine hv (k := 1) (l := 1) (by norm_num) one one
      norm_num [charge,lower,value] at t ⊢
      exact t
  | succ d ih =>
    by_cases h : n = 1
    · simpa only [h,(empty_levels (d+1)).2,show charge 1 = [] by rfl,List.append_nil,value]
        using one
    let k := (n+1)/2
    let l := n/2
    have he : k+l = n := by dsimp [k,l]; omega
    rw [pow_succ _ (d+1)] at hu
    have hk := ih k (by dsimp [k]; omega) (by dsimp [k]; omega)
    have hl := ih l (by dsimp [l]; omega) (by dsimp [l]; omega)
    have hp : 0 < (k:ℝ)+l := by exact_mod_cast (show 0 < k+l by omega)
    have hz := combine hv hp hk hl
    rw [← Nat.cast_add,he] at hz
    have a : charge n = [n] := if_neg (by omega)
    rw [a,lower]
    change Support D v n x
      (value x ([n] ++ (charge k ++ charge l ++ lower d k ++ lower d l)))
    simp only [List.singleton_append,value,value_append] at hz ⊢
    rw [show min 1 ((n:ℝ)*x) + (value x (charge k) + value x (charge l) +
        value x (lower d k) + value x (lower d l)) =
      min 1 ((n:ℝ)*x) + (value x (charge k) + value x (lower d k)) +
        (value x (charge l) + value x (lower d l)) by ring]
    exact hz

theorem balanced (hv : ∀ i, D.C (v i)) (s : Finset ι)
    (hs : 0 < s.card) (hu : s.card ≤ 16) (p a : ℝ)
    (hp : D.root v s = p) (hn : 0 ≤ p) (ha : D.mass v s = p*a) :
    D.err v s ≤ p * H s.card a := by
  obtain ⟨c,d,_,h,u⟩ := support hv (a/(s.card:ℝ)) 3 s.card hs hu
  have hpos : 0 < (s.card:ℝ) := by exact_mod_cast hs
  rw [mul_div_cancel₀ _ hpos.ne'] at u
  refine (h s le_rfl).trans ?_
  rw [hp,ha]
  change c*p + d*(p*a) ≤ p * value (a/s.card) (charge s.card ++ lower 3 s.card)
  linarith only [mul_le_mul_of_nonneg_left u hn]

theorem cut (x : ℝ) (l : List ℕ) (c : ℕ) :
    value x l ≤ c + ((l.drop c).sum : ℝ) * x := by
  induction l generalizing c with
  | nil => simp [value]
  | cons n ns ih =>
    cases c with
    | zero =>
      have h := ih 0
      simp only [List.drop_zero,Nat.cast_zero,zero_add] at h
      simp only [value,List.drop_zero,Nat.cast_zero,zero_add,List.sum_cons,Nat.cast_add]
      linarith only [h,min_le_right (1 : ℝ) (n*x)]
    | succ c =>
      simp only [value,List.drop_succ_cons,Nat.cast_succ]
      linarith only [ih c,min_le_left (1 : ℝ) (n*x)]

theorem majorant {n c d : ℕ} (hn : 0 < n)
    (test : ∀ i : Fin (n+1), ((sizes i.val).drop c).sum * n ≤ d*i.val)
    {s : ℕ} (hs : 1 ≤ s) (hu : s ≤ n) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ c + ((d : ℝ)/n)*a := by
  have h : (((sizes s).drop c).sum : ℝ)*n ≤ (d : ℝ)*s := by
    exact_mod_cast (show ((sizes s).drop c).sum*n ≤ d*s from test ⟨s,by omega⟩)
  have hp : 0 < (s : ℝ) := by exact_mod_cast hs
  have hq : 0 < (n : ℝ) := by exact_mod_cast hn
  have hz := (div_le_div_iff₀ hp hq).mpr h
  apply (cut (a/s) (sizes s) c).trans
  apply add_le_add le_rfl
  rw [← mul_div_assoc,mul_comm _ a,mul_div_assoc,mul_comm a]
  exact mul_le_mul_of_nonneg_right hz (by linarith)

def ratios (m r : ℕ) (d : ℝ) : Set ℝ :=
  {z | ∃ (s : ℕ) (a b : ℝ), r ≤ s ∧ r+s ≤ m+1 ∧
    1 ≤ a ∧ a ≤ min (r : ℝ) d ∧ 1 ≤ b ∧ b ≤ min (s : ℝ) d ∧
    z = (H r a + H s b)/(a+b)}

private theorem nodes1 : sizes 1 = [] := by decide

private theorem line1 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 1) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 0 + (0/1)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 1) (c := 0) (d := 0) (by decide) (by decide) h k ha

private theorem nodes2 : sizes 2 = [2] := by decide

private theorem line2 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 2) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (0/2)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 2) (c := 1) (d := 0) (by decide) (by decide) h k ha

private theorem nodes3 : sizes 3 = [3,2] := by decide

private theorem line3 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 3) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (2/3)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 3) (c := 1) (d := 2) (by decide) (by decide) h k ha

private theorem nodes4 : sizes 4 = [4,2,2] := by decide

private theorem line4 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 4) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (4/4)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 4) (c := 1) (d := 4) (by decide) (by decide) h k ha

private theorem nodes5 : sizes 5 = [5,3,2,2] := by decide

private theorem line5 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 5) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (7/5)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 5) (c := 1) (d := 7) (by decide) (by decide) h k ha

private theorem nodes6 : sizes 6 = [6,3,3,2,2] := by decide

private theorem line6 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 6) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (10/6)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 6) (c := 1) (d := 10) (by decide) (by decide) h k ha

private theorem nodes7 : sizes 7 = [7,4,3,2,2,2] := by decide

private theorem line7 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 7) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (13/7)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 7) (c := 1) (d := 13) (by decide) (by decide) h k ha

private theorem nodes8 : sizes 8 = [8,4,4,2,2,2,2] := by decide

private theorem line8 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 8) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (16/8)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 8) (c := 1) (d := 16) (by decide) (by decide) h k ha

private theorem nodes9 : sizes 9 = [9,5,4,3,2,2,2,2] := by decide

private theorem line9 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 9) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (20/9)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 9) (c := 1) (d := 20) (by decide) (by decide) h k ha

private theorem cap9 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 9) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 2 + (15/9)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 9) (c := 2) (d := 15) (by decide) (by decide) h k ha

private theorem nodes10 : sizes 10 = [10,5,5,3,2,2,3,2,2] := by decide

private theorem line10 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 10) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (24/10)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 10) (c := 1) (d := 24) (by decide) (by decide) h k ha

private theorem nodes11 : sizes 11 = [11,6,5,3,3,2,2,3,2,2] := by decide

private theorem line11 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 11) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (28/11)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 11) (c := 1) (d := 28) (by decide) (by decide) h k ha

private theorem nodes12 : sizes 12 = [12,6,6,3,3,2,2,3,3,2,2] := by decide

private theorem line12 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 12) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (32/12)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 12) (c := 1) (d := 32) (by decide) (by decide) h k ha

private theorem nodes13 : sizes 13 = [13,7,6,4,3,2,2,2,3,3,2,2] := by decide

private theorem line13 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 13) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (36/13)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 13) (c := 1) (d := 36) (by decide) (by decide) h k ha

private theorem nodes14 : sizes 14 = [14,7,7,4,3,2,2,2,4,3,2,2,2] := by decide

private theorem line14 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 14) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (40/14)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 14) (c := 1) (d := 40) (by decide) (by decide) h k ha

private theorem cap14 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 14) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 3 + (26/14)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 14) (c := 3) (d := 26) (by decide) (by decide) h k ha

private theorem nodes15 : sizes 15 = [15,8,7,4,4,2,2,2,2,4,3,2,2,2] := by decide

private theorem line15 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 15) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (44/15)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 15) (c := 1) (d := 44) (by decide) (by decide) h k ha

private theorem cap15 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 15) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 2 + (36/15)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 15) (c := 2) (d := 36) (by decide) (by decide) h k ha

private theorem nodes16 : sizes 16 = [16,8,8,4,4,2,2,2,2,4,4,2,2,2,2] := by decide

private theorem line16 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 16) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 1 + (48/16)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 16) (c := 1) (d := 48) (by decide) (by decide) h k ha

private theorem cap16 {s : ℕ} (h : 1 ≤ s) (k : s ≤ 16) {a : ℝ} (ha : 1 ≤ a) :
    H s a ≤ 3 + (32/16)*a := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
    majorant (n := 16) (c := 3) (d := 32) (by decide) (by decide) h k ha

theorem maximum2_1 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 2 1 d) (1/2) := by
  constructor
  · refine ⟨2,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes1,nodes2,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line1 (s := 1) (by omega) le_rfl ha
    have y := line2 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum3_1 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 3 1 d) (5/6) := by
  constructor
  · refine ⟨3,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes1,nodes3,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line1 (s := 1) (by omega) le_rfl ha
    have y := line3 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum3_2 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 3 2 d) (1) := by
  constructor
  · refine ⟨2,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes2,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line2 (s := 2) (by omega) le_rfl ha
    have y := line2 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum4_1 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 4 1 d) (1) := by
  constructor
  · refine ⟨4,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes1,nodes4,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line1 (s := 1) (by omega) le_rfl ha
    have y := line4 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum4_2 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 4 2 d) (4/3) := by
  constructor
  · refine ⟨3,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes2,nodes3,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line2 (s := 2) (by omega) le_rfl ha
    have y := line3 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum9_1 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 9 1 d) (25/14) := by
  constructor
  · refine ⟨9,1,9/5,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes1,nodes9,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line1 (s := 1) (by omega) le_rfl ha
    have y := line9 (s := s) (by omega) (by omega) hb
    have w := cap9 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum9_2 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 9 2 d) (2) := by
  constructor
  · refine ⟨8,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes2,nodes8,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line2 (s := 2) (by omega) le_rfl ha
    have y := line8 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum9_3 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 9 3 d) (95/42) := by
  constructor
  · refine ⟨7,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes3,nodes7,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line3 (s := 3) (by omega) le_rfl ha
    have y := line7 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum9_4 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 9 4 d) (7/3) := by
  constructor
  · refine ⟨6,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes4,nodes6,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line4 (s := 4) (by omega) le_rfl ha
    have y := line6 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum9_5 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 9 5 d) (12/5) := by
  constructor
  · refine ⟨5,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes5,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line5 (s := 5) (by omega) le_rfl ha
    have y := line5 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum16_1 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 16 1 d) (7/3) := by
  constructor
  · refine ⟨16,1,2,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes1,nodes16,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line1 (s := 1) (by omega) le_rfl ha
    have y := line16 (s := s) (by omega) (by omega) hb
    have w := cap16 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum16_2 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 16 2 d) (60/23) := by
  constructor
  · refine ⟨15,1,15/8,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes2,nodes15,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line2 (s := 2) (by omega) le_rfl ha
    have y := line15 (s := s) (by omega) (by omega) hb
    have w := cap15 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum16_3 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 16 3 d) (176/63) := by
  constructor
  · refine ⟨14,1,2,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes3,nodes14,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line3 (s := 3) (by omega) le_rfl ha
    have y := line14 (s := s) (by omega) (by omega) hb
    have w := cap14 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum16_4 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 16 4 d) (75/26) := by
  constructor
  · refine ⟨13,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes4,nodes13,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line4 (s := 4) (by omega) le_rfl ha
    have y := line13 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum16_5 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 16 5 d) (91/30) := by
  constructor
  · refine ⟨12,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes5,nodes12,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line5 (s := 5) (by omega) le_rfl ha
    have y := line12 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum16_6 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 16 6 d) (205/66) := by
  constructor
  · refine ⟨11,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes6,nodes11,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line6 (s := 6) (by omega) le_rfl ha
    have y := line11 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum16_7 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 16 7 d) (219/70) := by
  constructor
  · refine ⟨10,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes7,nodes10,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line7 (s := 7) (by omega) le_rfl ha
    have y := line10 (s := s) (by omega) (by omega) hb
    linarith

theorem maximum16_8 (d : ℝ) (hd : 2 ≤ d) : IsGreatest (ratios 16 8 d) (28/9) := by
  constructor
  · refine ⟨9,1,1,by norm_num,by norm_num,le_rfl,le_min (by norm_num) (by linarith),
      by norm_num,le_min (by norm_num) (by linarith),?_⟩
    norm_num [H,nodes8,nodes9,value,min_def]
  · rintro z ⟨s,a,b,hs,hc,ha,_,hb,_,rfl⟩
    apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
    have x := line8 (s := 8) (by omega) le_rfl ha
    have y := line9 (s := s) (by omega) (by omega) hb
    linarith

end
end ConeStability.Trees.Envelope
