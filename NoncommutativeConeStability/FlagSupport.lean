import NoncommutativeConeStability.FlagLeaves

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {m r : ℕ}

def expandVec (x : Slice m r → ℂ) : Full m :=
  Matrix.of fun S _ => if e : S.card = r then x ⟨S,e⟩ else 0

theorem expand_at (x : Slice m r → ℂ) (S : Slice m r) (T : Index m) :
    expandVec x S.val T = x S := by simp [expandVec,S.property]

theorem killed {x : Slice m r → ℂ} {s : Signs m} (h : proj r s *ᵥ x = x) :
    Wedge.up s * expandVec x = 0 := by
  have e : expandVec x = (m:ℂ)⁻¹ • (kernel s s * expandVec x) := by
    ext S T
    rw [Matrix.smul_apply,smul_eq_mul,mul_apply]
    by_cases hs : S.card = r
    · let U : Slice m r := ⟨S,hs⟩
      rw [← restrict_sum s U (fun V => expandVec x V T)]
      change expandVec x U.val T = _
      simp only [expand_at,mul_sum]
      simpa only [mulVec,dotProduct,proj_apply,mul_assoc] using (congrFun h U).symm
    · rw [sum_eq_zero,mul_zero]
      · simp [expandVec,hs]
      intro V _
      by_cases hv : V.card = r
      · rw [kernel_block _ _ _ _ (by omega),zero_mul]
      · simp [expandVec,hv]
  rw [e,mul_smul_comm,kernel,← mul_assoc,← mul_assoc,up_sq,zero_mul,zero_mul,smul_zero]

theorem killCoordinate {Y : Full m} {s : Signs m} {i : Fin m}
    (h : Wedge.up s * Y = 0) (k : Wedge.up (toggle i s) * Y = 0) :
    create i * Y = 0 := by
  have e := sub_eq_zero.mpr (h.trans k.symm)
  rw [Wedge.up,Wedge.up,← sub_mul,← sum_sub_distrib,sum_eq_single i] at e
  · rw [sg_toggle,if_pos rfl,← sub_smul,smul_mul_assoc] at e
    exact (smul_eq_zero.mp e).resolve_left (by unfold sg; split <;> norm_num)
  · intro j _ hj
    rw [sg_toggle,if_neg (Ne.symm hj),sub_self]
  · simp

def directions (s : Signs m) (A : Index m) := insert s (A.image (fun i => toggle i s))

theorem support {s : Signs m} {A : Index m} {x : Slice m r → ℂ}
    (h : ∀ i ∈ directions s A, proj r i *ᵥ x = x) {S : Index m}
    (ne : expandVec x S ∅ ≠ 0) : A ⊆ S := by
  intro i hi
  by_contra hn
  have k := killCoordinate (killed (h s (mem_insert_self _ _)))
    (killed (h (toggle i s) (mem_insert_of_mem (mem_image_of_mem _ hi))))
  have e : (create i * expandVec x) (insert i S) ∅ = 0 := by rw [k]; rfl
  rw [create_mul,if_pos (mem_insert_self _ _),erase_insert hn] at e
  exact mul_ne_zero (by simp [parity]) ne e

theorem pin {s : Signs m} {A : Index m} (ha : A.card+1 = r)
    {x : Slice m r → ℂ} (h : ∀ i ∈ directions s A, proj r i *ᵥ x = x)
    {j : Fin m} (hj : j ∉ A) (e : expandVec x (insert j A) ∅ = 0) : x = 0 := by
  funext S
  change x S = 0
  by_contra ne
  have nz : expandVec x S.val ∅ ≠ 0 := by rwa [expand_at]
  have hs := support h nz
  have hj' : j ∉ S.val := by
    intro h'
    have eq : insert j A = S.val := eq_of_subset_of_card_le (insert_subset h' hs)
      (by rw [card_insert_of_not_mem hj,S.property,ha])
    exact nz (eq ▸ e)
  let U := insert j S.val
  have eq : (Wedge.up s * expandVec x) U ∅ = 0 := by
    rw [killed (h s (mem_insert_self _ _))]; rfl
  rw [Wedge.up,sum_mul,Matrix.sum_apply,sum_eq_single j] at eq
  · rw [smul_mul_assoc,Matrix.smul_apply,smul_eq_mul,create_mul,
      if_pos (mem_insert_self _ _),erase_insert hj'] at eq
    exact mul_ne_zero (by unfold sg; split <;> norm_num)
      (mul_ne_zero (by simp [parity]) nz) eq
  · intro i _ hij
    rw [smul_mul_assoc,Matrix.smul_apply,create_mul]
    split
    · next hi =>
        have z : expandVec x (U.erase i) ∅ = 0 := by
          by_contra hz
          have sub := support h hz
          have k : j ∈ U.erase i := mem_erase.mpr ⟨Ne.symm hij,mem_insert_self _ _⟩
          have r' : (U.erase i).card = r := by
            rw [card_erase_of_mem hi,show U.card = r+1 by
              rw [show U = insert j S.val from rfl,card_insert_of_not_mem hj',S.property]]
            omega
          have t : insert j A = U.erase i := eq_of_subset_of_card_le (insert_subset k sub)
            (by rw [card_insert_of_not_mem hj,ha,r'])
          exact hz (t ▸ e)
        rw [z,mul_zero,smul_zero]
    · rw [smul_zero]
  · simp

end ConeStability.Flag
