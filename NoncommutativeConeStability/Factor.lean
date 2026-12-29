import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic

/-! Perfect matching decompositions of regular bipartite multigraphs. -/

open Finset

namespace ConeStability.Ramanujan

variable {L R E : Type*} [DecidableEq L] [DecidableEq R]

/-- Multiplicity is counted on edge labels, not on pairs of vertices. -/
def FiberDegree (l : E → L) (s : Finset E) (d : ℕ) : Prop :=
  ∀ x, (s.filter fun e => l e = x).card = d

namespace FiberDegree

variable {l : E → L} {r : E → R} {s m : Finset E} {d : ℕ}

theorem count (h : FiberDegree l s d) (a : Finset L) :
    (s.filter fun e => l e ∈ a).card = a.card * d := by
  rw [← sum_card_fiberwise_eq_card_filter]
  exact sum_const_nat fun x _ => h x

theorem total [Fintype L] (h : FiberDegree l s d) :
    s.card = Fintype.card L * d := by
  simpa using h.count univ

theorem remove [DecidableEq E] (h : FiberDegree l s (d + 1)) (sub : m ⊆ s)
    (hm : FiberDegree l m 1) : FiberDegree l (s \ m) d := by
  intro x
  have eq : ((s \ m).filter fun e => l e = x) =
      (s.filter fun e => l e = x) \ (m.filter fun e => l e = x) := by
    ext e
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [eq, card_sdiff (filter_subset_filter _ sub), h x, hm x, Nat.add_sub_cancel]

omit [DecidableEq L] in
private theorem image_one [Fintype L] [DecidableEq E] (g : L → E)
    (f : E → R) (hf : Function.Bijective (fun x => f (g x))) :
    FiberDegree f (univ.image g) 1 := by
  intro y
  obtain ⟨x, hx⟩ := hf.2 y
  refine card_eq_one.mpr ⟨g x, ?_⟩
  ext e
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨he, heq⟩
    obtain ⟨z, _, rfl⟩ := mem_image.mp he
    exact congrArg g (hf.1 (heq.trans hx.symm))
  · rintro rfl
    exact ⟨mem_image_of_mem g (mem_univ _), hx⟩

variable [Fintype L] [Fintype R]

/-- Hall's condition follows by counting the labels out of a left set
and into its neighborhood. Each representative is lifted to an actual label. -/
theorem matching (hl : FiberDegree l s (d + 1)) (hr : FiberDegree r s (d + 1)) :
    ∃ m ⊆ s, FiberDegree l m 1 ∧ FiberDegree r m 1 := by
  classical
  let N (x : L) := (s.filter fun e => l e = x).image r
  have hall (a : Finset L) : a.card ≤ (a.biUnion N).card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
    rw [← hl.count a, ← hr.count (a.biUnion N)]
    apply card_le_card
    intro e he
    obtain ⟨hs, ha⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hs, mem_biUnion.mpr ⟨l e, ha,
      mem_image_of_mem r (mem_filter.mpr ⟨hs, rfl⟩)⟩⟩
  obtain ⟨f, inj, rep⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) (hl.total.symm.trans hr.total)⟩
  have lift (x : L) : ∃ e ∈ s, l e = x ∧ r e = f x := by
    obtain ⟨e, he, h⟩ := mem_image.mp (rep x)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, h⟩
  choose g hg left right using lift
  refine ⟨univ.image g, image_subset_iff.mpr (fun x _ => hg x), image_one g l ?_,
    image_one g r ?_⟩
  · rw [show (fun x => l (g x)) = id from funext left]
    exact Function.bijective_id
  · rw [funext right]
    exact bij

/-- A partition into perfect matchings, also for an empty edge set or degree zero. -/
theorem decompose (hl : FiberDegree l s d) (hr : FiberDegree r s d) :
    ∃ M : Fin d → Finset E,
      (∀ i, M i ⊆ s ∧ FiberDegree l (M i) 1 ∧ FiberDegree r (M i) 1) ∧
      ∀ e ∈ s, ∃! i, e ∈ M i := by
  classical
  induction d generalizing s with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun e he => ?_⟩
    have h := hl.total
    rw [Nat.mul_zero, card_eq_zero] at h
    simp [h] at he
  | succ d ih =>
    obtain ⟨m, sub, ml, mr⟩ := hl.matching hr
    obtain ⟨M, hM, part⟩ := ih (hl.remove sub ml) (hr.remove sub mr)
    refine ⟨Fin.cons m M, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨sub, ml, mr⟩
      | succ j =>
        rw [Fin.cons_succ]
        exact ⟨Subset.trans (hM j).1 sdiff_subset, (hM j).2⟩
    · intro e he
      by_cases hm : e ∈ m
      · refine ⟨0, hm, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          rw [Fin.cons_succ] at hi
          exact False.elim ((mem_sdiff.mp ((hM j).1 hi)).2 hm)
      · obtain ⟨j, hj, uniq⟩ := part e (mem_sdiff.mpr ⟨he, hm⟩)
        refine ⟨j.succ, by simpa only [Fin.cons_succ] using hj, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => exact False.elim (hm hi)
        | succ k =>
          rw [Fin.cons_succ] at hi
          exact congrArg Fin.succ (uniq k hi)

end FiberDegree

/-- König edge coloring for a finite regular bipartite multigraph.
The fiber of each color has exactly one edge at each vertex on either side. -/
theorem konig [Fintype L] [Fintype R] [Fintype E] {l : E → L} {r : E → R} {d : ℕ}
    (hl : FiberDegree l univ d) (hr : FiberDegree r univ d) :
    ∃ c : E → Fin d, ∀ i,
      FiberDegree l (univ.filter fun e => c e = i) 1 ∧
      FiberDegree r (univ.filter fun e => c e = i) 1 := by
  obtain ⟨M, hM, part⟩ := hl.decompose hr
  choose c hc using fun e => (part e (mem_univ e)).exists
  refine ⟨c, fun i => ?_⟩
  have eq : (univ.filter fun e => c e = i) = M i := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h ▸ hc e, fun h => (part e (mem_univ e)).unique (hc e) h⟩
  rw [eq]
  exact (hM i).2

section Unoriented

variable {V : Type*} [DecidableEq V] {a b : E → V} {P : V → Prop} [DecidablePred P]

/-- Select the endpoint on a prescribed side, independently on every edge. -/
private def onSide (h : ∀ e, P (a e) ↔ ¬ P (b e)) (e : E) : {v // P v} :=
  if ha : P (a e) then ⟨a e, ha⟩ else ⟨b e, by
    by_contra hb
    exact ha ((h e).mpr hb)⟩

omit [DecidableEq V] in
private theorem onSide_eq (h : ∀ e, P (a e) ↔ ¬ P (b e)) (e : E) (v : {v // P v}) :
    onSide h e = v ↔ a e = v.val ∨ b e = v.val := by
  rw [Subtype.ext_iff]
  unfold onSide
  split
  · rename_i ha
    have hb : b e ≠ v.val := fun eq => (h e).mp ha (eq.symm ▸ v.property)
    simp [hb]
  · rename_i ha
    have hn : a e ≠ v.val := fun eq => ha (eq.symm ▸ v.property)
    simp [hn]

variable [Fintype E]

private theorem side_degree {d : ℕ} (h : ∀ e, P (a e) ↔ ¬ P (b e))
    (deg : ∀ v, (univ.filter fun e => a e = v ∨ b e = v).card = d) :
    FiberDegree (onSide h) univ d := by
  intro v
  simpa only [onSide_eq] using deg v.val

omit [Fintype E] in
private theorem side_unique {s : Finset E} (h : ∀ e, P (a e) ↔ ¬ P (b e))
    (hs : FiberDegree (onSide h) s 1) (v : V) (hv : P v) :
    ∃! e, e ∈ s ∧ (a e = v ∨ b e = v) := by
  obtain ⟨e, he⟩ := card_eq_one.mp (hs ⟨v, hv⟩)
  have iff (f : E) : f ∈ s ∧ (a f = v ∨ b f = v) ↔ f = e := by
    simpa only [mem_filter, onSide_eq, mem_singleton] using
      (show f ∈ (s.filter fun i => onSide h i = ⟨v, hv⟩) ↔ f ∈ ({e} : Finset E) by rw [he])
  exact ⟨e, (iff e).mpr rfl, fun f => (iff f).mp⟩

omit [DecidablePred P] in
/-- A bipartition suffices even when the endpoints are supplied in arbitrary order. -/
theorem konigUnoriented [Fintype V] {d : ℕ} (h : ∀ e, P (a e) ↔ ¬ P (b e))
    (deg : ∀ v, (univ.filter fun e => a e = v ∨ b e = v).card = d) :
    ∃ c : E → Fin d, ∀ i v, ∃! e, c e = i ∧ (a e = v ∨ b e = v) := by
  classical
  have hn : ∀ e, (¬ P (a e)) ↔ ¬ ¬ P (b e) := fun e => not_congr (h e)
  obtain ⟨c, hc⟩ := konig (side_degree h deg) (side_degree (P := fun v => ¬ P v) hn deg)
  refine ⟨c, fun i v => ?_⟩
  by_cases hv : P v
  · simpa only [mem_filter, mem_univ, true_and] using side_unique h (hc i).1 v hv
  · simpa only [mem_filter, mem_univ, true_and] using
      side_unique (P := fun v => ¬ P v) hn (hc i).2 v hv

end Unoriented

end ConeStability.Ramanujan
