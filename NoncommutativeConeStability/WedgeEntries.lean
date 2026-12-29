import NoncommutativeConeStability.WedgeAlgebra

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset
open scoped Matrix

variable {m : ℕ}

theorem hop (i j : Fin m) (S T : Index m) :
    (create i * (create j)ᴴ) S T =
      if i ∈ S then if j ∈ S.erase i then 0
      else parity i S * parity j (S.erase i) * (1 : Full m) (insert j (S.erase i)) T
      else 0 := by
  rw [create_mul,adj_apply]
  split_ifs <;> simp [mul_assoc]

theorem hop_self (i : Fin m) (S T : Index m) :
    (create i * (create i)ᴴ) S T = if i ∈ S then (1 : Full m) S T else 0 := by
  rw [hop,if_neg (not_mem_erase _ _)]
  by_cases h : i ∈ S
  · rw [if_pos h,if_pos h,insert_erase h,parity_del i i _ h,if_neg (lt_irrefl _),parity_sq,one_mul]
  · rw [if_neg h,if_neg h]

theorem hop_support {i j : Fin m} {S T : Index m} (h : (create i * (create j)ᴴ) S T ≠ 0) :
    i ∈ S ∧ j ∉ S.erase i ∧ insert j (S.erase i) = T := by
  rw [hop,one_apply] at h
  split_ifs at h <;> simp_all

theorem kernel_entry (s t : Signs m) (S T : Index m) :
    kernel s t S T = ∑ i, ∑ j, sg s i * sg t j * (create i * (create j)ᴴ) S T := by
  rw [expand]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem weight (S T : Index m) :
    ∑ i, (create i * (create i)ᴴ) S T = (S.card : ℂ) * (1 : Full m) S T := by
  simp only [hop_self,← sum_filter]
  rw [show univ.filter (fun i => i ∈ S) = S by ext; simp,sum_const,nsmul_eq_mul]

theorem kernel_diag (s : Signs m) (S : Index m) : kernel s s S S = S.card := by
  rw [kernel_entry]
  calc
    _ = ∑ i, (create i * (create i)ᴴ) S S := by
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single i,sg_sq,one_mul]
      · intro j _ ne
        suffices (create i * (create j)ᴴ) S S = 0 by rw [this,mul_zero]
        by_contra h
        obtain ⟨hi,_,e⟩ := hop_support h
        have k : i ∈ insert j (S.erase i) := e.symm ▸ hi
        simp [Ne.symm ne] at k
      · simp
    _ = _ := by rw [weight,one_apply_eq,mul_one]

theorem kernel_block (s t : Signs m) (S T : Index m) (h : S.card ≠ T.card) :
    kernel s t S T = 0 := by
  rw [kernel_entry]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  suffices (create i * (create j)ᴴ) S T = 0 by rw [this,mul_zero]
  by_contra ne
  obtain ⟨hi,hj,rfl⟩ := hop_support ne
  rw [card_insert_of_not_mem hj,card_erase_of_mem hi] at h
  have := card_pos.mpr ⟨i,hi⟩
  omega

theorem kernel_total (S T : Index m) :
    ∑ s : Signs m, kernel s s S T =
      (Fintype.card (Signs m) : ℂ) * (S.card * (1 : Full m) S T) := by
  simp only [kernel_entry]
  rw [sum_comm,← weight,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_eq_single i]
  · simp
  · intro j _ ne
    rw [← sum_mul,sg_cross (Ne.symm ne),zero_mul]
  · simp

/-- A change of one basis index isolates exactly one hopping term. -/
theorem kernel_hop (s t : Signs m) (S : Index m) {i j : Fin m} (hi : i ∈ S) (hj : j ∉ S) :
    kernel s t S (insert j (S.erase i)) =
      sg s i * sg t j * (parity i S * parity j (S.erase i)) := by
  have ij : i ≠ j := fun e => hj (e ▸ hi)
  have unique (a b : Fin m)
      (h : (create a * (create b)ᴴ) S (insert j (S.erase i)) ≠ 0) : a = i ∧ b = j := by
    obtain ⟨_,_,e⟩ := hop_support h
    constructor
    · by_contra ne
      have k : i ∈ insert b (S.erase a) := mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm ne,hi⟩)
      rw [e] at k
      simp [ij] at k
    · have k : j ∈ insert b (S.erase a) := by rw [e]; exact mem_insert_self _ _
      exact ((mem_insert.mp k).resolve_right (fun h => hj (mem_of_mem_erase h))).symm
  rw [kernel_entry,sum_eq_single i]
  · rw [sum_eq_single j]
    · rw [hop,if_pos hi,if_neg (fun k => hj (mem_of_mem_erase k)),one_apply_eq,mul_one]
    · intro b _ ne
      rw [show (create i * (create b)ᴴ) S (insert j (S.erase i)) = 0 from
        Classical.byContradiction fun h => ne (unique _ _ h).2,mul_zero]
    · simp
  · intro a _ ne
    apply sum_eq_zero
    intro b _
    rw [show (create a * (create b)ᴴ) S (insert j (S.erase i)) = 0 from
      Classical.byContradiction fun h => ne (unique _ _ h).1,mul_zero]
  · simp

end ConeStability.Wedge
