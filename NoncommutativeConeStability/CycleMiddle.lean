import NoncommutativeConeStability.CycleCover

noncomputable section
namespace ConeStability.Diagonal.Cycle
open Finset

variable {a d u v w : V}

private theorem fifth {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (m : Fin 4) :
    m = i ∨ m = j ∨ m = k ∨ m = l := by
  have h : ({i,j,k,l} : Finset (Fin 4)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [ij,ik,il,jk,jl,kl]
  have p : m ∈ ({i,j,k,l} : Finset (Fin 4)) := h.symm ▸ mem_univ m
  simpa using p

private theorem expensive (bad : ¬ Plan a d u v w) {p q r : ℝ}
    (pa : ‖a‖ ≤ p) (pu : 1 ≤ p) (qd : ‖d‖ ≤ q) (qv : 2 ≤ q)
    (rv : 1 ≤ r) (cost : 2*p+2*q+r ≤ 7.973) :
    ∃ i, r < d i-w i := by
  have h : ¬ ∀ i, d i-w i ≤ r := fun e => bad (.regroup pa pu qd qv rv e cost)
  push_neg at h
  exact h

private theorem separate (h : Frame a d u v w) {r : ℝ} (hr : ‖d‖+1 ≤ 2*r)
    {i j : Fin 4} (x : r < d i-u i) (y : r < d j-v j) : i ≠ j := by
  intro e
  subst j
  have eq : a i+d i = u i+v i+w i := congrFun h.balance i
  have z : 0 ≤ a i := h.left i
  linarith only [x,y,hr,eq,z,coord d i,(coord w i).trans h.three]

theorem middleCriterion (h : Frame a d u v w) {p q r : ℝ}
    (pa : ‖a‖ ≤ p) (pu : 1 ≤ p) (qd : ‖d‖ ≤ q) (qv : 2 ≤ q)
    (hr : ‖d‖+1 ≤ 2*r) (ht : ‖d‖-0.988 ≤ r)
    (cost : 2*p+2*q+r ≤ 7.973) : Plan a d u v w := by
  apply Classical.byContradiction
  intro bad
  have rv : 1 ≤ r := by linarith only [hr,h.rows,h.high,norm_add_le a d,pa,cost,qv]
  obtain ⟨i,hi⟩ := expensive (show ¬ Plan a d v w u from fun e => bad (.rotate e))
    pa pu qd qv rv cost
  obtain ⟨j,hj⟩ := expensive (show ¬ Plan a d w u v from fun e => bad (.rotate (.rotate e)))
    pa pu qd qv rv cost
  obtain ⟨k,hk⟩ := expensive bad pa pu qd qv rv cost
  have ij := separate h hr hi hj
  have jk := separate h.rotate hr hj hk
  have ki := separate h.rotate.rotate hr hk hi
  obtain ⟨l,hl⟩ := peak (a+d) (add_nonneg h.left h.right)
  change a l+d l = _ at hl
  have el : a l+d l = u l+v l+w l := congrFun h.balance l
  have top : 0.988 < u l ∧ 0.988 < v l ∧ 0.988 < w l := by
    refine ⟨?_,?_,?_⟩ <;> linarith only [hl,el,h.high,(coord u l).trans h.one,
      (coord v l).trans h.two,(coord w l).trans h.three]
  have il : i ≠ l := by intro e; subst i; linarith only [top.1,hi,ht,coord d l]
  have jl : j ≠ l := by intro e; subst j; linarith only [top.2.1,hj,ht,coord d l]
  have kl : k ≠ l := by intro e; subst k; linarith only [top.2.2,hk,ht,coord d l]
  apply bad
  apply Plan.flip
  apply Plan.contained
  intro m
  rcases fifth ij ki.symm il jk jl kl m with rfl|rfl|rfl|rfl
  · have z : 0 ≤ u m := h.first m
    linarith only [hi,z,rv,(coord w m).trans h.three]
  · have z : 0 ≤ v m := h.second m
    linarith only [hj,z,rv,(coord w m).trans h.three]
  · linarith only [hk,rv]
  · linarith only [hl,h.high,coord a m,pa,(coord w m).trans h.three,cost,qv,rv]

theorem middleRow (h : Near a d u v w) (lo : 0.82 ≤ ‖a‖) (hi : ‖a‖ ≤ 1.31) :
    Plan a d u v w := by
  rcases le_total ‖a‖ 1 with e|e
  · apply middleCriterion h.frame (p := 1) (q := 3-‖a‖) (r := 2*‖a‖-0.027)
      e le_rfl <;> linarith only [e,lo,h.rows]
  apply middleCriterion h.frame (p := ‖a‖) (q := 2) (r := 3.973-2*‖a‖)
    le_rfl e <;> linarith only [e,hi,h.rows]

def OuterCover :=
  ∀ (i : Fin 75) (k : Fin 4) (a d u v w : V), 4 ≤ i.val →
    (‖a‖ < 0.82 ∨ 1.31 < ‖a‖) →
    Box a d u v w k (i.val/50 : ℝ) → Plan a d u v w

theorem ofOuterCover (cover : OuterCover) :
    ConeBound (fun x : Fin 4 → ℝ => 0 ≤ x) (7997/6000) := by
  apply ofCover
  intro a d u v w h
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,k,e,b⟩ := localization h bad
  apply bad
  rcases lt_or_ge ‖a‖ 0.82 with x|x
  · exact cover i k a d u v w e (.inl x) b
  rcases lt_or_ge 1.31 ‖a‖ with y|y
  · exact cover i k a d u v w e (.inr y) b
  exact middleRow h x y

end ConeStability.Diagonal.Cycle
