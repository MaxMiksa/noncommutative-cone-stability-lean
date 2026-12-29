import NoncommutativeConeStability.Selection

noncomputable section
namespace ConeStability.Ramanujan

open Matrix Finset

variable {V E : Type} [Fintype V] [DecidableEq V]

private lemma edgeSum (G : Center.Graph V E) (s : E → ℝ) (l : Finset E) :
    (∑ e ∈ l, s e • edge (G.src e) (G.dst e)).IsHermitian ∧
    ∀ z : V → ℝ, dotProduct z ((∑ e ∈ l, s e • edge (G.src e) (G.dst e)) *ᵥ z) =
      2 * ∑ e ∈ l, s e * z (G.src e) * z (G.dst e) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp [isHermitian_zero]
  | @insert e l he ih =>
    rw [sum_insert he]
    constructor
    · apply IsHermitian.add _ ih.1
      rw [IsHermitian, conjTranspose_smul, star_trivial, (edge_symm _ _).eq]
    · intro z
      rw [add_mulVec, dotProduct_add, ih.2, smul_mulVec_assoc, dotProduct_smul,
        edge_dot, smul_eq_mul, sum_insert he]
      ring

/-- A signing with a uniform upper Rayleigh bound, without any bipartiteness
assumption on the starting multigraph. -/
theorem supply {d : ℕ} (hd : 3 ≤ d) : Supply d := by
  intro V E _ _ _ G loops deg
  classical
  let l := (univ : Finset E).toList
  let L := l.map (fun a => (G.src a, G.dst a))
  have hl : ∀ e ∈ L, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact loops a
  have hn : l.Nodup := nodup_toList _
  have hdeg : ∀ v, (L.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length ≤ d := by
    intro v
    unfold L
    rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup (hn.filter _),
      List.toFinset_filter]
    simpa [l, Function.comp_def] using deg v
  obtain ⟨s,hs,h⟩ := selectSigns G loops l hn 0 isHermitian_zero _
    (matching_bound hd L hl hdeg)
  rw [show l.toFinset = univ by simp [l], zero_add] at h
  refine ⟨s,hs,fun z => ?_⟩
  obtain ⟨hh,eq⟩ := edgeSum G s univ
  rw [← eq]
  exact positive_above _ hh h z

end ConeStability.Ramanujan
