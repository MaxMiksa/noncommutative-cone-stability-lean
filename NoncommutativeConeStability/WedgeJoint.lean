import NoncommutativeConeStability.WedgeAlgebra

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset
open scoped Matrix

variable {m n r : ℕ}

def Grade (n : ℕ) (X : Full m) := ∀ S T, X S T ≠ 0 → S.card = n

theorem Grade.create_mul {X : Full m} (h : Grade n X) (i : Fin m) :
    Grade (n+1) (create i * X) := by
  intro S T ne
  rw [Wedge.create_mul] at ne
  split at ne
  · rename_i hi
    have e := h (S.erase i) T (right_ne_zero_of_mul ne)
    rw [card_erase_of_mem hi] at e
    have := card_pos.mpr ⟨i,hi⟩
    omega
  · contradiction

theorem Grade.up_mul {X : Full m} (h : Grade n X) (s : Signs m) :
    Grade (n+1) (up s * X) := by
  intro S T ne
  by_contra k
  apply ne
  rw [up,sum_mul,Matrix.sum_apply]
  apply sum_eq_zero
  intro i _
  rw [smul_mul_assoc,Matrix.smul_apply]
  have e : (create i * X) S T = 0 := by
    by_contra hel
    exact k (h.create_mul i S T hel)
  rw [e,smul_zero]

theorem nonzero_entry {X : Full m} (h : X ≠ 0) : ∃ S T, X S T ≠ 0 := by
  by_contra! e
  exact h (by ext; apply e)

theorem Grade.extend {X : Full m} (h : Grade n X) (hn : n < m) (hx : X ≠ 0) :
    ∃ i, create i * X ≠ 0 := by
  obtain ⟨S,T,ne⟩ := nonzero_entry hx
  obtain ⟨i,_,hi⟩ := exists_mem_not_mem_of_card_lt_card
    (show S.card < (univ : Index m).card by rw [h S T ne,card_univ,Fintype.card_fin]; exact hn)
  refine ⟨i,?_⟩
  intro e
  have he : (create i * X) (insert i S) T = 0 := by rw [e]; rfl
  rw [Wedge.create_mul,if_pos (mem_insert_self _ _),erase_insert hi] at he
  have hp : parity i (insert i S) ≠ 0 := by simp [parity]
  exact (mul_ne_zero hp ne) he

def Joint (L : Finset (Signs m)) (n : ℕ) :=
  ∃ X : Full m, X ≠ 0 ∧ Grade n X ∧ ∀ s ∈ L, up s * X = 0

theorem joint_step {L : Finset (Signs m)} (h : Joint L n) (hn : n < m) (s : Signs m) :
    Joint (insert s L) (n+1) := by
  obtain ⟨X,hx,hg,hL⟩ := h
  by_cases e : up s * X = 0
  · obtain ⟨i,hi⟩ := hg.extend hn hx
    refine ⟨_,hi,hg.create_mul i,?_⟩
    intro t ht
    have k : up t * X = 0 := by
      rcases mem_insert.mp ht with rfl|hh
      · exact e
      · exact hL _ hh
    rw [← mul_assoc,up_anti,neg_mul,mul_assoc,k,mul_zero,neg_zero]
  · refine ⟨_,e,hg.up_mul s,?_⟩
    intro t ht
    rw [← mul_assoc]
    rcases mem_insert.mp ht with rfl|hh
    · rw [up_sq,zero_mul]
    · rw [up_swap,neg_mul,mul_assoc,hL t hh,mul_zero,neg_zero]

theorem joint_base (L : Finset (Signs m)) (h : L.card ≤ m) : Joint L L.card := by
  induction L using Finset.induction_on with
  | empty =>
    let X : Full m := Matrix.of fun S _ => if S = ∅ then 1 else 0
    refine ⟨X,?_,?_,by simp⟩
    · intro e
      have k := congrArg (fun A : Full m => A ∅ ∅) e
      simp [X] at k
    · intro S T ne
      by_cases e : S = ∅
      · simp [e]
      · simp [X,e] at ne
  | @insert s L hs ih =>
    rw [card_insert_of_not_mem hs] at h ⊢
    exact joint_step (ih (by omega)) h s

theorem joint (L : Finset (Signs m)) (h : L.card ≤ r) (hr : r ≤ m) : Joint L r := by
  induction r, h using Nat.le_induction with
  | base => exact joint_base L hr
  | succ n hn ih =>
    obtain ⟨X,hx,hg,hL⟩ := ih (by omega)
    obtain ⟨i,hi⟩ := hg.extend (by omega) hx
    refine ⟨_,hi,hg.create_mul i,?_⟩
    intro t ht
    rw [← mul_assoc,up_anti,neg_mul,mul_assoc,hL t ht,mul_zero,neg_zero]

theorem joint_action (s : Signs m) (X : Full m) (h : up s * X = 0) :
    kernel s s * X = (m : ℂ) • X := by
  have e := congrArg (fun A : Full m => A * X) (up_self s)
  dsimp only at e
  rw [mul_assoc,h,mul_zero,sub_mul,smul_mul_assoc,one_mul] at e
  exact (sub_eq_zero.mp e.symm).symm

end ConeStability.Wedge
