import NoncommutativeConeStability.Flag

noncomputable section
namespace ConeStability.Flag
open Finset

theorem doubleRank {m s : ℕ} (hs : 2 ≤ s) (hm : 4*(s+s) ≤ m) :
    2 * (m-(s+1)).choose (s-1) < (m-s).choose s := by
  have e := Nat.succ_mul_choose_eq (m-(s+1)) (s-1)
  rw [show (m-(s+1)).succ = m-s by omega,show (s-1).succ = s by omega] at e
  have z := Nat.choose_pos (show s-1 ≤ m-(s+1) by omega)
  have t := Nat.mul_lt_mul_of_pos_right (show s*2 < m-s by omega) z
  rw [e, Nat.mul_assoc s, Nat.mul_comm _ s] at t
  exact Nat.lt_of_mul_lt_mul_left t

/-- Two signs on each pair, with an optional unpaired coordinate. -/
abbrev Paired (n k : ℕ) := Fin n ⊕ (Fin n ⊕ Fin k)

def row {n : ℕ} (k : ℕ) (t : ℂ) (s : Wedge.Signs n) : Paired n k → ℂ :=
  Sum.elim (Wedge.sg s) (Sum.elim (fun i => t * Wedge.sg s i) (fun _ => 1))

theorem cross {n k : ℕ} (s t : Wedge.Signs n) :
    star (row k 1 s) ⬝ᵥ row k (-1) t = (k:ℂ) := by
  simp [dotProduct,Fintype.sum_sum_type,row,sum_neg_distrib,← add_assoc]

theorem rowSigns {n k : ℕ} {t : ℂ} (ht : t = 1 ∨ t = -1) (s : Wedge.Signs n)
    (i : Paired n k) : row k t s i = 1 ∨ row k t s i = -1 := by
  rcases i with i | (i | i) <;> rcases ht with rfl|rfl <;>
    simp [row,Wedge.sg] <;> cases h : s i <;> simp

theorem spanRows {n k : ℕ} (t : ℂ) (i : Fin n) :
    ∃ y ∈ Submodule.span ℂ (Set.range (row (n := n) k t)),
      ∀ j : Fin n, y (Sum.inl j) = if i = j then 1 else 0 := by
  let s : Wedge.Signs n := fun _ => false
  let V := Submodule.span ℂ (Set.range (row (n := n) k t))
  have h (a : Wedge.Signs n) : row k t a ∈ V := Submodule.subset_span ⟨a,rfl⟩
  refine ⟨(2:ℂ)⁻¹ • (row k t s - row k t (Wedge.toggle i s)),
    V.smul_mem _ (V.sub_mem (h _) (h _)),?_⟩
  intro j
  by_cases e : i = j
  · subst j
    norm_num [row,Wedge.sg,Wedge.toggle,s]
  · simp [row,Wedge.sg,Wedge.toggle,s,e]

theorem rankRows {n k : ℕ} (t : ℂ) :
    n ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (row (n := n) k t))) := by
  let V := Submodule.span ℂ (Set.range (row (n := n) k t))
  let f : V →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun y i => y.val (Sum.inl i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have sur : Function.Surjective f := by
    intro x
    choose y hy eq using fun i : Fin n => spanRows (k := k) t i
    refine ⟨∑ i, x i • (⟨y i,hy i⟩ : V),?_⟩
    rw [map_sum]
    funext j
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑ i, x i * y i (Sum.inl j)) = x j
    simp [eq]
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr sur)
  have left : Function.LeftInverse f g := fun x => LinearMap.congr_fun hg x
  have inj := left.injective
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

theorem pairedFamily {m r : ℕ} (hm : 4*r ≤ m) :
    ∃ n k : ℕ, Fintype.card (Paired n k) = m ∧ k ≤ 1 ∧
      r ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (row (n := n) k 1))) ∧
      r ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (row (n := n) k (-1)))) ∧
      ∀ s t : Wedge.Signs n, star (row k 1 s) ⬝ᵥ row k (-1) t = (k:ℂ) := by
  have h : r ≤ m/2 := by omega
  refine ⟨m/2,m%2,?_,by omega,h.trans (rankRows _),h.trans (rankRows _),fun s t => cross s t⟩
  simp only [Paired,Fintype.card_sum,Fintype.card_fin]
  omega

end ConeStability.Flag
