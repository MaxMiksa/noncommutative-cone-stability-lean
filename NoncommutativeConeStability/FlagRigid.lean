import NoncommutativeConeStability.FlagSupport

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m r : ℕ}

theorem rescale (x : Slice m r → ℂ) (A : Block m r) {c : ℂ} (hc : c ≠ 0) :
    evalAt (c • x) A = evalAt x A := by
  have eq (y : Slice m r → ℂ) :
      (star (c • x) ⬝ᵥ (c • y)).re = Complex.normSq c * (star x ⬝ᵥ y).re := by
    rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,Complex.star_def,← Complex.normSq_eq_conj_mul_self]
    simp
  simp only [evalAt,LinearMap.coe_mk,AddHom.coe_mk,lengthEq,mulVec_smul,eq]
  exact mul_div_mul_left _ _ (Complex.normSq_pos.mpr hc).ne'

theorem uniqueLine {A : Index m} (ha : A.card+1 = r) (s : Signs m)
    {j : Fin m} (hj : j ∉ A)
    {x y : Probe (Slice m r)} (hx : x ∈ joint (proj r) (directions s A))
    (hy : y ∈ joint (proj r) (directions s A)) :
    ∃ c : ℂ, c ≠ 0 ∧ x.val = c • y.val := by
  let U : Slice m r := ⟨insert j A,by rw [card_insert_of_not_mem hj,ha]⟩
  have ne {w : Probe (Slice m r)} (hw : w ∈ joint (proj r) (directions s A)) : w.val U ≠ 0 := by
    intro e
    apply w.property
    apply pin ha hw hj
    exact (expand_at w.val U ∅).trans e
  let c := x.val U / y.val U
  refine ⟨c,div_ne_zero (ne hx) (ne hy),sub_eq_zero.mp (pin ha (s := s) ?_ hj ?_)⟩
  · intro i hi
    rw [mulVec_sub,mulVec_smul,hx i hi,hy i hi]
  · change expandVec _ U.val ∅ = 0
    rw [expand_at,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (ne hy),sub_self]

theorem rigidity [Nonempty (Slice m r)] (hr : 1 ≤ r) (hm : r ≤ m)
    (h : Flat (@proj m r) ((r:ℝ)/m) r) : Rigid h := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Index m)) (n := r-1)
    (by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨j,_,hj⟩ := exists_mem_not_mem_of_card_lt_card 
    (show A.card < (univ : Index m).card by rw [card_univ,Fintype.card_fin]; omega)
  let s : Signs m := fun _ => false
  have size : (directions s A).card ≤ r := by
    apply (card_insert_le _ _).trans
    exact (Nat.add_le_add_right card_image_le 1).trans (by omega)
  obtain ⟨y,hy,fy⟩ := h.meets _ size
  let w : Probe (Slice m r) := ⟨y,hy⟩
  refine ⟨_,⟨directions s A,size,rfl⟩,w,fy,?_⟩
  intro u hu i
  obtain ⟨c,hc,e⟩ := uniqueLine (r := r) (A := A) (by omega) s hj (x := u) (y := w) hu fy
  rw [e,rescale _ _ hc]

end ConeStability.Flag
