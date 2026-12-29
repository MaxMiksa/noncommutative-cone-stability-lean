import NoncommutativeConeStability.IncidenceLeaves

noncomputable section
namespace ConeStability.Incidence
open Finset

variable {α I : Type} [Fintype α] [Fintype I] [Nonempty α] [Nonempty I] [DecidableEq I]

theorem pairBound {D : α → Finset I} (h : Meets D 2) {k : ℕ}
    (reg : ∀ a, (D a).card = k) {K : ℝ} (hk : ClassicalBound α K) :
    2 * ((Fintype.card I : ℝ) - k) / (Fintype.card I + (k : ℝ)/3) ≤ K := by
  have h1 := h.down (show 1 ≤ 2 by decide)
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  have hkn : (k : ℝ) ≤ Fintype.card I := by
    exact_mod_cast ((reg (Classical.arbitrary α)) ▸ card_le_univ (D (Classical.arbitrary α)) :
      k ≤ Fintype.card I)
  have hd : 0 < (Fintype.card I : ℝ) + k/3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  apply (div_le_iff₀ hd).mpr
  have hc := certificate (A := 2) (B := 2/3) (b := 2/3) (δ := 1) reg
    (by norm_num) (by norm_num) zero_le_one (by linarith) (peak D (2/3))
    (fun _ x ht _ => peakSmul h1 _ x ht) (fun _ _ => pairDefect h)
    (fun i => le_trans (by linarith [blockHigh h1 le_rfl i] : (2:ℝ) ≤ 2 * level D 1 (block D i))
      (le_max_right ..))
    (fun i => max_le
      (by linarith [(otherUnit D (b := 2/3) (by norm_num) (by norm_num) i).2])
      (by linarith [otherLow (n := 1) h (2/3) i])) hk
  linarith only [hc]

omit [Fintype α] [Fintype I] [Nonempty I] in
theorem ofPairs {D : α → Finset I}
    (pairs : ∀ i j, ∃ a, i ∈ D a ∧ j ∈ D a) : Meets D 2 := by
  intro S hs
  rcases hs.eq_or_lt with e|e
  · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp e
    obtain ⟨a,hi,hj⟩ := pairs i j
    exact ⟨a,insert_subset hi (singleton_subset_iff.mpr hj)⟩
  by_cases h : S.card = 0
  · rw [card_eq_zero.mp h]
    exact ⟨Classical.arbitrary α,empty_subset _⟩
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨a,hi,_⟩ := pairs i i
  exact ⟨a,singleton_subset_iff.mpr hi⟩

def cyclic (d : ℕ) (s : Finset ℕ) (a : Fin d) : Finset (Fin d) :=
  univ.filter fun i => (a.val+i.val)%d ∈ s

def ten := cyclic 10 {0,1,2,5}
def nineteen := cyclic 19 {0,1,2,6,9}

theorem tenRegular : ∀ a, (ten a).card = 4 := by decide

theorem tenPairs : Meets ten 2 := by
  apply ofPairs
  decide

theorem nineteenRegular : ∀ a, (nineteen a).card = 5 := by decide

theorem nineteenPairs : Meets nineteen 2 := by
  apply ofPairs
  decide

theorem lowerTen {d : ℕ} (hd : 10 ≤ d) {K : ℝ} (h : ClassicalBound (Fin d) K) :
    18/17 ≤ K := by
  have u := pairBound tenPairs tenRegular (dimension (by simpa using hd) h)
  norm_num at u ⊢
  exact u

theorem lowerNineteen {d : ℕ} (hd : 19 ≤ d) {K : ℝ} (h : ClassicalBound (Fin d) K) :
    42/31 ≤ K := by
  have u := pairBound nineteenPairs nineteenRegular (dimension (by simpa using hd) h)
  norm_num at u ⊢
  exact u

end ConeStability.Incidence
