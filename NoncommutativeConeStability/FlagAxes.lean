import NoncommutativeConeStability.FlagRigid

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m r : ℕ}

theorem realEntry (s : Signs m) (S T : Slice m r) :
    star (proj r s S T) = proj r s S T := by
  rw [proj_apply,kernel_entry]
  have hopReal (i j : Fin m) :
      star ((create i * (create j)ᴴ) S.val T.val) = (create i * (create j)ᴴ) S.val T.val := by
    rw [hop]
    split_ifs <;> simp [Matrix.one_apply,mul_comm,mul_left_comm,mul_assoc,apply_ite (starRingEnd ℂ)]
  simp only [StarMul.star_mul,star_inv₀,star_natCast,star_sum,hopReal,sg_star]
  simp only [mul_comm,mul_left_comm,mul_assoc]

theorem realJoint (h : Flat (@proj m r) ((r:ℝ)/m) r)
    (L : Finset (Signs m)) (hl : L.card ≤ r) :
    ∃ w ∈ joint (@proj m r) L, star w.val = w.val := by
  obtain ⟨x,hx,fx⟩ := h.meets L hl
  have conj (s : Signs m) (hs : s ∈ L) : proj r s *ᵥ star x = star x := by
    have e := congrArg star (fx s hs)
    funext i
    have t := congrFun e i
    simpa only [Pi.star_apply,mulVec,dotProduct,star_sum,StarMul.star_mul,realEntry,
      mul_comm] using t
  by_cases e : x + star x = 0
  · have z : star x = -x := eq_neg_of_add_eq_zero_right e
    refine ⟨⟨Complex.I • x,smul_ne_zero Complex.I_ne_zero hx⟩,?_,?_⟩
    · intro i hi
      exact (mulVec_smul _ _ _).trans (congrArg (fun y => Complex.I • y) (fx i hi))
    · change star (Complex.I • x) = _
      rw [star_smul,z,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]
  · refine ⟨⟨x + star x,e⟩,?_,?_⟩
    · intro i hi
      rw [mulVec_add,fx i hi,conj i hi]
    · change star (x + star x) = _
      rw [star_add,star_star,add_comm]

/-- Two real orthogonal top lines, constructed by flipping disjoint
coordinate sets. No parity condition on the ambient dimension is needed. -/
theorem orthogonalLines (hr : 4 ≤ r) (hm : 4*r ≤ m)
    (h : Flat (@proj m r) ((r:ℝ)/m) r) :
    ∃ A B : Index m, ∃ s : Signs m, ∃ x y : Probe (Slice m r),
      A.card+1 = r ∧ B.card+1 = r ∧ Disjoint A B ∧
      x ∈ joint (proj r) (directions s A) ∧ y ∈ joint (proj r) (directions s B) ∧
      star x.val = x.val ∧ star y.val = y.val ∧ star x.val ⬝ᵥ y.val = 0 := by
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq (s := (univ : Index m)) (n := r-1)
    (by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq (s := (univ : Index m) \ A) (n := r-1)
    (by rw [card_sdiff ha,card_univ,Fintype.card_fin]; omega)
  have dis : Disjoint A B := disjoint_left.mpr (fun _ i j => (mem_sdiff.mp (hb j)).2 i)
  let s : Signs m := fun _ => false
  have size (C : Index m) (hc : C.card = r-1) : (directions s C).card ≤ r :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans (by omega))
  obtain ⟨x,hx,ex⟩ := realJoint h _ (size A ca)
  obtain ⟨y,hy,ey⟩ := realJoint h _ (size B cb)
  refine ⟨A,B,s,x,y,by omega,by omega,dis,hx,hy,ex,ey,?_⟩
  rw [ex]
  apply sum_eq_zero
  intro U _
  by_contra ne
  have u := support (x := x.val) hx (S := U.val) (by rw [expand_at]; exact left_ne_zero_of_mul ne)
  have v := support (x := y.val) hy (S := U.val) (by rw [expand_at]; exact right_ne_zero_of_mul ne)
  have k := card_le_card (union_subset u v)
  rw [card_union_of_disjoint dis,U.property] at k
  omega

end ConeStability.Flag
