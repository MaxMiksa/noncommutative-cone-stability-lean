import NoncommutativeConeStability.WedgeHodge

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset
open scoped Matrix

abbrev Index (m : ℕ) := Finset (Fin m)
abbrev Full (m : ℕ) := Matrix (Index m) (Index m) ℂ
abbrev Slice (m r : ℕ) := {S : Index m // S.card = r}

variable {m : ℕ}

def parity (i : Fin m) (S : Index m) : ℂ := (-1)^((S.filter (· < i)).card)

@[simp] theorem parity_sq (i : Fin m) (S : Index m) : parity i S * parity i S = 1 := by
  rw [parity,← mul_pow]
  simp

@[simp] theorem parity_star (i : Fin m) (S : Index m) : star (parity i S) = parity i S := by
  simp [parity]

theorem parity_ins (i j : Fin m) (S : Index m) (h : j ∉ S) :
    parity i (insert j S) = if j < i then -parity i S else parity i S := by
  unfold parity
  rw [filter_insert]
  by_cases e : j < i
  · rw [if_pos e,if_pos e,card_insert_of_not_mem (by simp [h]),pow_succ]
    ring
  · simp [e]

theorem parity_del (i j : Fin m) (S : Index m) (h : j ∈ S) :
    parity i (S.erase j) = if j < i then -parity i S else parity i S := by
  have e := parity_ins i j (S.erase j) (not_mem_erase _ _)
  rw [insert_erase h] at e
  by_cases h' : j < i <;> simp only [h',if_true,if_false] at e ⊢
  · rw [e,neg_neg]
  · exact e.symm

/-- Left exterior multiplication by the i-th coordinate vector. -/
def create (i : Fin m) : Full m := Matrix.of fun S T =>
  if i ∈ S then parity i S * (1 : Full m) (S.erase i) T else 0

@[simp] theorem parity_conj (i : Fin m) (S : Index m) :
    starRingEnd ℂ (parity i S) = parity i S := parity_star i S

theorem create_col (i : Fin m) (S T : Index m) :
    create i S T = if i ∈ T then 0 else parity i T * (1 : Full m) S (insert i T) := by
  simp only [create,of_apply,one_apply]
  by_cases a : i ∈ S
  · rw [if_pos a]
    by_cases b : i ∈ T
    · have k : S.erase i ≠ T := fun e => not_mem_erase i S (e.symm ▸ b)
      simp [b,k]
    · rw [if_neg b]
      by_cases e : S.erase i = T
      · subst T
        simp [insert_erase a,parity_del i i S a]
      · have k : S ≠ insert i T := fun h => e (by rw [h,erase_insert b])
        simp [e,k]
  · have k : S ≠ insert i T := fun h => a (by rw [h]; simp)
    simp [a,k]

theorem create_mul (i : Fin m) (M : Full m) (S T : Index m) :
    (create i * M) S T = if i ∈ S then parity i S * M (S.erase i) T else 0 := by
  rw [mul_apply]
  by_cases h : i ∈ S <;> simp [create,h,one_apply]

theorem adj_mul (i : Fin m) (M : Full m) (S T : Index m) :
    ((create i)ᴴ * M) S T = if i ∈ S then 0 else parity i S * M (insert i S) T := by
  rw [mul_apply]
  by_cases h : i ∈ S <;> simp [conjTranspose_apply,create_col,h,apply_ite (starRingEnd ℂ),one_apply]

theorem create_apply (i : Fin m) (S T : Index m) :
    create i S T = if i ∈ S then parity i S * (1 : Full m) (S.erase i) T else 0 := rfl

theorem adj_apply (i : Fin m) (S T : Index m) :
    (create i)ᴴ S T = if i ∈ S then 0 else parity i S * (1 : Full m) (insert i S) T := by
  by_cases h : i ∈ S <;> simp [conjTranspose_apply,create_col,h,apply_ite (starRingEnd ℂ),one_apply,eq_comm]

theorem anti (i j : Fin m) : create i * create j = -(create j * create i) := by
  ext S T
  rw [neg_apply,create_mul,create_mul,create_apply,create_apply]
  by_cases e : i = j
  · subst j; simp
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [hi,hj,e,Ne.symm e]
  rw [parity_del _ _ _ hi,parity_del _ _ _ hj,erase_right_comm]
  rcases lt_or_gt_of_ne e with h|h <;> simp [h,not_lt_of_ge h.le] <;> ring

theorem mixed (i j : Fin m) :
    (create i)ᴴ * create j + create j * (create i)ᴴ = if i = j then 1 else 0 := by
  ext S T
  rw [add_apply,adj_mul,create_mul,create_apply,adj_apply]
  by_cases e : i = j
  · subst j
    by_cases h : i ∈ S
    · simp [h,insert_erase h,parity_del _ _ _ h,← mul_assoc]
      rw [insert_erase h]
    · simp [h,erase_insert h,parity_ins _ _ _ h,← mul_assoc]
      rw [erase_insert h]
  rw [if_neg e,zero_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [hi,hj,e,Ne.symm e]
  rw [parity_ins _ _ _ hi,parity_del _ _ _ hj,erase_insert_of_ne e]
  rcases lt_or_gt_of_ne e with h|h <;> simp [h,not_lt_of_ge h.le] <;> ring

end ConeStability.Wedge
