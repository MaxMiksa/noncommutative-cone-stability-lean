import NoncommutativeConeStability.Factor
import NoncommutativeConeStability.Shift

/-! From vertex signs and regularity to a partition of edge labels. -/

open Finset

namespace ConeStability.Ramanujan
open Center Expanders Effects

variable {V E : Type} [DecidableEq V] [Fintype E] {G : Graph V E} {d : ℕ}

/-- In a graph with opposite unit signs, counting edge labels incident at
a vertex gives the same degree as counting ends. -/
theorem factorDegree (p : Coloring G) (v : V) :
    (univ.filter fun e => G.src e = v ∨ G.dst e = v).card = (incident G v).card := by
  rw [card_eq_sum_ones, card_eq_sum_ones (incident G v)]
  simp only [incident, sum_filter, Fintype.sum_sum_type, endpoint,
    Sum.elim_inl, Sum.elim_inr, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hs : G.src e = v
  · have hd : G.dst e ≠ v := by
      intro h
      have op := p.opposite e
      rw [hs, h] at op
      have z : p.side v = 0 := by linarith
      simpa [z] using p.unit v
    simp [hs, hd]
  · simp [hs]

variable [Fintype V]

/-- Each edge has one color, and each vertex has exactly one incident edge
of each color. The original orientation and all parallel labels are retained. -/
theorem konigGraph (p : Coloring G) (reg : Regular G d) :
    ∃ c : E → Fin d, ∀ i v,
      ∃! e, c e = i ∧ (G.src e = v ∨ G.dst e = v) := by
  refine konigUnoriented (P := fun v => 0 < p.side v) ?_
    (fun v => (factorDegree p v).trans (reg v))
  intro e
  have nz : p.side (G.dst e) ≠ 0 := by
    intro h
    simpa [h] using p.unit (G.dst e)
  change 0 < p.side (G.src e) ↔ ¬ 0 < p.side (G.dst e)
  rw [p.opposite, neg_pos, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h nz⟩

/-- Keep the original vertex set and precisely the edges of the chosen colors. -/
def colorSubgraph (G : Graph V E) (c : E → Fin d) (s : Finset (Fin d)) :
    Graph V {e // c e ∈ s} :=
  ⟨fun e => G.src e.val, fun e => G.dst e.val⟩

/-- The colors may be grouped arbitrarily: every union of k classes is
k-regular. Singletons give disjoint spanning one-factors. -/
theorem konigFactors (p : Coloring G) (reg : Regular G d) :
    ∃ c : E → Fin d, ∀ s : Finset (Fin d), Regular (colorSubgraph G c s) s.card := by
  obtain ⟨c, hc⟩ := konigGraph p reg
  refine ⟨c, fun s v => ?_⟩
  let q : Coloring (colorSubgraph G c s) :=
    ⟨p.side, p.unit, fun e => p.opposite e.val⟩
  rw [← factorDegree q v]
  apply card_bij (fun e _ => c e.val)
  · exact fun e _ => e.property
  · intro e he f hf eq
    apply Subtype.ext
    exact (hc (c f.val) v).unique ⟨eq, (mem_filter.mp he).2⟩ ⟨rfl, (mem_filter.mp hf).2⟩
  · intro i hi
    obtain ⟨e, ⟨eq, hv⟩, _⟩ := hc i v
    exact ⟨⟨e, eq.symm ▸ hi⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, eq⟩

end ConeStability.Ramanujan
