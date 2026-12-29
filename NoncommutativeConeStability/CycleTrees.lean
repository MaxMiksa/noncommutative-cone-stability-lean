import NoncommutativeConeStability.Diagonal

noncomputable section
namespace ConeStability.Diagonal.Cycle
open Finset

abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ} {ι : Type} {F : Vec n → ℝ} {δ : ℝ}

def Defect (F : Vec n → ℝ) (δ : ℝ) :=
  ∀ x y, 0 ≤ x → 0 ≤ y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖

theorem tripleTree (hd : 0 ≤ δ) (df : Defect F δ)
    (v : ι → Vec n) (hv : ∀ i, 0 ≤ v i) (s : Finset ι) (hs : s.card = 3)
    (i : ι) (hi : i ∈ s) :
    |F (∑ j ∈ s, v j) - ∑ j ∈ s, F (v j)| ≤
      δ * (‖∑ j ∈ s, v j‖ + (∑ j ∈ s, ‖v j‖) - ‖v i‖) := by
  classical
  have a := pairCost (C := fun x => 0 ≤ x) df hv (s.erase i)
    (by rw [card_erase_of_mem hi,hs])
  have b := df _ _ (hv i) (show 0 ≤ ∑ j ∈ s.erase i, v j from sum_nonneg fun j _ => hv j)
  rw [add_sum_erase _ _ hi] at b
  have c := mul_le_mul_of_nonneg_left (norm_sum_le (s.erase i) v) hd
  rw [sum_erase_eq_sub (f := fun j => ‖v j‖) hi] at c
  rw [abs_le] at a b ⊢
  have e := add_sum_erase s (fun j => F (v j)) hi
  constructor <;> linarith only [a,b,c,e]

theorem tripleMean (hd : 0 ≤ δ) (df : Defect F δ)
    (v : ι → Vec n) (hv : ∀ i, 0 ≤ v i) (s : Finset ι) (hs : s.card = 3) :
    |F (∑ j ∈ s, v j) - ∑ j ∈ s, F (v j)| ≤
      δ * (‖∑ j ∈ s, v j‖ + 2/3 * ∑ j ∈ s, ‖v j‖) := by
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => ‖v i‖) (card_pos.mp (by omega))
  have h : ∑ j ∈ s, ‖v j‖ ≤ 3 * ‖v i‖ := by
    simpa [hs] using sum_le_card_nsmul s (fun j => ‖v j‖) ‖v i‖ hm
  exact (tripleTree hd df v hv s hs i hi).trans
    (mul_le_mul_of_nonneg_left (by linarith only [h]) hd)

private theorem fiveTree (hd : 0 ≤ δ) (df : Defect F δ)
    (v : ι → Vec n) (hv : ∀ i, 0 ≤ v i) (s : Finset ι) (hs : s.card = 5) :
    |F (∑ j ∈ s, v j) - ∑ j ∈ s, F (v j)| ≤
      δ * (‖∑ j ∈ s, v j‖ + 8/5 * ∑ j ∈ s, ‖v j‖) := by
  classical
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => ‖v i‖) (card_pos.mp (by omega))
  have h : ∑ j ∈ s, ‖v j‖ ≤ 5 * ‖v i‖ := by
    simpa [hs] using sum_le_card_nsmul s (fun j => ‖v j‖) ‖v i‖ hm
  have a := quadCost (C := fun x => 0 ≤ x) hd df hv
    (fun _ => sum_nonneg fun j _ => hv j) (s.erase i) (by rw [card_erase_of_mem hi,hs])
  have b := df _ _ (hv i) (show 0 ≤ ∑ j ∈ s.erase i, v j from sum_nonneg fun j _ => hv j)
  rw [add_sum_erase _ _ hi] at b
  have c := mul_le_mul_of_nonneg_left (norm_sum_le (s.erase i) v) hd
  rw [sum_erase_eq_sub (f := fun j => ‖v j‖) hi] at c a
  rw [abs_le] at a b ⊢
  have e := add_sum_erase s (fun j => F (v j)) hi
  constructor <;> linarith only [a,b,c,e,mul_le_mul_of_nonneg_left h hd]

def Balanced (F : Vec n → ℝ) (δ K : ℝ) : Prop :=
  ∀ (ι : Type) (s t : Finset ι) (v : ι → Vec n), (∀ i, 0 ≤ v i) →
    s.card = 3 → t.card = 3 → ∑ i ∈ s, v i = ∑ i ∈ t, v i →
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      K * δ * ((∑ i ∈ s, ‖v i‖) + ∑ i ∈ t, ‖v i‖)

private theorem ordered {K : ℝ} (hk : 8/5 ≤ K) (hd : 0 ≤ δ) (hf : F 0 = 0)
    (df : Defect F δ) (bal : Balanced F δ K)
    (s t : Finset ι) (v : ι → Vec n) (hv : ∀ i, 0 ≤ v i)
    (ord : s.card ≤ t.card) (h : s.card + t.card ≤ 6)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      K * δ * ((∑ i ∈ s, ‖v i‖) + ∑ i ∈ t, ‖v i‖) := by
  classical
  have pt (x y : Vec n) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x+y = 0) : x = 0 :=
    le_antisymm (by simpa [e] using (le_add_of_nonneg_right hy : x ≤ x+y)) hx
  have hK : 0 ≤ K := by linarith
  by_cases small : s.card+t.card ≤ 5
  · exact smallTreeBound (C := fun x : Vec n => 0 ≤ x) le_rfl (fun _ _ => add_nonneg)
      pt hd hf df hv s t small K hK (by intro; linarith) (by intro; linarith)
      (by intro; linarith) eq
  have ha := norm_sum_le s v
  rw [eq] at ha
  have hb := norm_sum_le t v
  have lo := mul_le_mul_of_nonneg_right hk (mul_nonneg hd
    (add_nonneg ((norm_nonneg _).trans ha) ((norm_nonneg _).trans hb)))
  rw [← mul_assoc, ← mul_assoc] at lo
  by_cases z : s.card = 0
  · rw [card_eq_zero.mp z,sum_empty] at eq
    have ez : ∑ i ∈ t, F (v i) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [pt _ _ (hv i) (show 0 ≤ ∑ j ∈ t.erase i, v j from sum_nonneg fun j _ => hv j)
        ((add_sum_erase t v hi).trans eq.symm),hf]
    rw [card_eq_zero.mp z,sum_empty,ez,sub_zero,abs_zero]
    exact mul_nonneg (mul_nonneg hK hd) (add_nonneg (sum_nonneg fun _ _ => norm_nonneg _)
      (sum_nonneg fun _ _ => norm_nonneg _))
  by_cases b : s.card = 3
  · exact bal ι s t v hv b (by omega) eq
  apply le_trans _ lo
  by_cases p : s.card = 1
  · have a : ∑ i ∈ s, F (v i) = F (∑ i ∈ t, v i) := by
      rw [← eq]
      obtain ⟨i,rfl⟩ := card_eq_one.mp p
      simp
    rw [a]
    refine (fiveTree hd df v hv t (by omega)).trans ?_
    rw [mul_assoc (8/5 : ℝ), mul_left_comm (8/5 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha,norm_nonneg (∑ i ∈ t, v i)]) hd
  have a := pairCost (C := fun x => 0 ≤ x) df hv s (by omega)
  rw [eq] at a
  have c := quadCost (C := fun x => 0 ≤ x) hd df hv
    (fun _ => sum_nonneg fun j _ => hv j) t (by omega)
  rw [abs_le] at a c ⊢
  constructor <;> linarith only [a,c,mul_le_mul_of_nonneg_left ha hd,
    mul_le_mul_of_nonneg_left hb hd,mul_nonneg hd (norm_nonneg (∑ i ∈ t, v i))]

theorem ofBalanced {K : ℝ} (hk : 8/5 ≤ K)
    (bal : ∀ (F : Vec 5 → ℝ) (δ : ℝ), 0 ≤ δ → Defect F δ → Balanced F δ K) :
    ConeBound (fun x : Vec 5 => 0 ≤ x) K := by
  intro F δ hd hom df
  have hf : F 0 = 0 := by simpa using hom 0 0 le_rfl le_rfl
  apply ofSmallRelations _ (fun _ _ ha hx i => mul_nonneg ha (hx i)) F hom (K*δ)
    (mul_nonneg (by linarith) hd)
  intro s t v hv h eq
  have h' : s.card+t.card ≤ 6 := by simpa [Vec] using h
  apply (le_abs_self _).trans
  rcases le_total s.card t.card with e|e
  · exact ordered hk hd hf df (bal F δ hd df) s t v hv e h' eq
  rw [abs_sub_comm,add_comm (∑ i ∈ s, ‖v i‖)]
  exact ordered hk hd hf df (bal F δ hd df) t s v hv e (by omega) eq.symm

theorem fiveTreeBound : ConeBound (fun x : Vec 5 => 0 ≤ x) (5/3) := by
  apply ofBalanced (by norm_num)
  intro F δ hd df ι s t v hv hs ht eq
  have a := tripleMean hd df v hv s hs
  have b := tripleMean hd df v hv t ht
  have u := norm_sum_le s v
  rw [eq] at a u
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a,b,mul_le_mul_of_nonneg_left u hd,
    mul_le_mul_of_nonneg_left (norm_sum_le t v) hd]

end ConeStability.Diagonal.Cycle
