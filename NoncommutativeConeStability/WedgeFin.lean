import NoncommutativeConeStability.WedgeExterior

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {m r d : ℕ}

/-- Simultaneous permutation of the rows and columns keeps the specified
diagonal basis, with its labels changed by e. -/
theorem Flat.relabel {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K] {P : I → Matrix J J ℂ} {p : ℝ}
    (h : Flat P p r) (e : K ≃ J) :
    Flat (fun i => (P i).submatrix e e) p r := by
  refine ⟨h.lower,h.upper,?_,?_,fun i j => h.diag i (e j),?_,?_,?_⟩
  · intro i
    rw [conjTranspose_submatrix,h.adj]
  · intro i
    rw [submatrix_mul_equiv,h.idem]
  · ext a b
    simp only [Matrix.sum_apply,submatrix_apply]
    rw [← Matrix.sum_apply,h.total,Matrix.smul_apply,Matrix.smul_apply,
      one_apply,one_apply]
    simp only [e.injective.eq_iff]
  · intro S hs
    obtain ⟨x,hx,hS⟩ := h.meets S hs
    refine ⟨x ∘ e,?_,?_⟩
    · intro k
      apply hx
      funext a
      simpa using congrFun k (e.symm a)
    · intro i hi
      rw [submatrix_mulVec_equiv,show (x ∘ e) ∘ e.symm = x by ext; simp,hS i hi]
  · obtain ⟨i,j,k⟩ := h.distinct
    refine ⟨i,j,?_⟩
    rw [submatrix_mul_equiv,submatrix_mul_equiv]
    intro he
    apply k
    ext a b
    simpa using congrArg (fun M : Matrix K K ℂ => M (e.symm a) (e.symm b)) he

def labels (h : m.choose r = d) : Fin d ≃ Slice m r :=
  (Fintype.equivFinOfCardEq ((dimension m r).trans h)).symm

def family (h : m.choose r = d) (s : Signs m) : Mat d :=
  (proj r s).submatrix (labels h) (labels h)

theorem familyFlat (hr : 2 ≤ r) (hm : r < m) (hd : m.choose r = d) :
    Flat (family hd) ((r : ℝ)/m) r :=
  (exteriorFlat hr hm).relabel (labels hd)

theorem familyRank (hr : 2 ≤ r) (hm : r < m) (hd : m.choose r = d) (s : Signs m) :
    (family hd s).rank = (m-1).choose (r-1) := by
  have e := (familyFlat hr hm hd).rank s
  rw [Fintype.card_fin] at e
  have k := (exteriorFlat hr hm).rank s
  rw [dimension,proj_rank hr hm,hd] at k
  exact_mod_cast e.trans k.symm

theorem choose24 : Nat.choose 24 3 = 2024 := by decide

theorem flat2024 : Flat (family choose24) (1/8) 3 := by
  rw [show (1 : ℝ)/8 = (↑(3 : ℕ) : ℝ)/↑(24 : ℕ) by norm_num]
  exact familyFlat (by decide) (by decide) choose24

theorem rank2024 (s : Signs 24) : (family choose24 s).rank = 253 := by
  rw [familyRank (by decide) (by decide)]
  decide

theorem dyadicFlat (L : ℕ) (hL : 1 ≤ L) :
    Flat (family (rfl : Nat.choose (4*L*2^L) (2^L) = _)) (1/(4*(L : ℝ))) (2^L) := by
  have hr : 2 ≤ 2^L := by
    exact (show 2 = (2 : ℕ)^1 by norm_num).le.trans (Nat.pow_le_pow_right (by decide) hL)
  have hm : 2^L < 4*L*2^L := by
    nlinarith [Nat.mul_le_mul_right (2^L) (show 1 ≤ L from hL)]
  have k := familyFlat hr hm rfl
  have e : ((↑(2^L : ℕ) : ℝ)/↑(4*L*2^L : ℕ)) = 1/(4*(L : ℝ)) := by
    push_cast
    field_simp
    ring
  rwa [e] at k

end ConeStability.Wedge
