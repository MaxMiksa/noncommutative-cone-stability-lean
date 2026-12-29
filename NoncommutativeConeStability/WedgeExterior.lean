import NoncommutativeConeStability.WedgeSlice
import NoncommutativeConeStability.WedgeCancel

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {m r : ℕ}

theorem dimension (m r : ℕ) : Fintype.card (Slice m r) = m.choose r := by
  rw [Fintype.card_finset_len,Fintype.card_fin]

theorem kernel_distinct (hm : 3 ≤ m) (S : Index m) {i j : Fin m}
    (hi : i ∈ S) (hj : j ∉ S) :
    let s := plus m
    let t := toggle i s
    let T := insert j (S.erase i)
    (kernel s s * kernel t t) S T ≠ (kernel t t * kernel s s) S T := by
  dsimp only
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have nz : (m : ℂ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 2))
  rw [← sub_ne_zero,← Matrix.sub_apply,commutator,oneFlip,Matrix.smul_apply,smul_eq_mul,
    Matrix.sub_apply,kernel_hop _ _ S hi hj,kernel_hop _ _ S hi hj,sg_toggle,sg_toggle,
    if_neg hij,if_pos rfl]
  apply mul_ne_zero nz
  rw [show sg (plus m) i = 1 by rfl,show sg (plus m) j = 1 by rfl]
  have h : parity i S * parity j (S.erase i) ≠ 0 := by simp [parity]
  convert mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) h using 1
  ring

theorem proj_distinct (hr : 2 ≤ r) (hm : r < m) :
    ∃ s t : Signs m, proj r s * proj r t ≠ proj r t * proj r s := by
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (s := (univ : Index m))
    (show r ≤ _ by rw [card_univ,Fintype.card_fin]; exact hm.le)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j,_,hj⟩ := exists_mem_not_mem_of_card_lt_card
    (show S.card < (univ : Index m).card by rw [card_univ,Fintype.card_fin]; omega)
  have hT : (insert j (S.erase i)).card = r := by
    rw [card_insert_of_not_mem (fun h => hj (mem_of_mem_erase h)),card_erase_of_mem hi]
    omega
  let s := plus m
  let t := toggle i s
  refine ⟨s,t,?_⟩
  intro eq
  let A : Slice m r := ⟨S,hS⟩
  let B : Slice m r := ⟨_,hT⟩
  have k : (proj r s * proj r t) A B = (proj r t * proj r s) A B := by rw [eq]
  rw [proj_mul,proj_mul] at k
  have ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  exact kernel_distinct (by omega) S hi hj (mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero ne)) k)

theorem exteriorFlat (hr : 2 ≤ r) (hm : r < m) :
    Flat (@proj m r) ((r : ℝ)/m) r := by
  have hp : 0 < m := by omega
  have hq : 0 < r := by omega
  refine ⟨by positivity,?_,proj_adj r,proj_idem hp r,proj_diag,proj_total m r,
    proj_meets hp hm.le,proj_distinct hr hm⟩
  exact (div_lt_one (by positivity : (0 : ℝ) < m)).mpr (by exact_mod_cast hm)

theorem proj_rank (hr : 2 ≤ r) (hm : r < m) (s : Signs m) :
    (proj r s).rank = (m-1).choose (r-1) := by
  have h := (exteriorFlat hr hm).rank s
  rw [dimension,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,
    ← mul_div_assoc] at h
  have e : m.choose r * r = m * (m-1).choose (r-1) := by
    have k := Nat.succ_mul_choose_eq (m-1) (r-1)
    rw [show (m-1).succ = m by omega,show (r-1).succ = r by omega] at k
    exact k.symm
  have ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [← Nat.cast_mul,e,Nat.cast_mul,mul_div_cancel_left₀ _ ne] at h
  exact_mod_cast h

end ConeStability.Wedge
