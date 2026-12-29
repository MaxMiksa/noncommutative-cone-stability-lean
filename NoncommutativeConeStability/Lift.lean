import NoncommutativeConeStability.LiftGraph

noncomputable section
namespace ConeStability.Ramanujan
open Center Expanders Effects

/-- A labelled stage, keeping the colouring attached to the very graph
whose adjacency estimate is used at the next step. -/
structure Stage (d n : ℕ) where
  Edges : Type
  [finite : Fintype Edges]
  graph : Graph (Fin n) Edges
  color : Coloring graph
  regular : Regular graph d
  upper : AdjacencyUpper graph d

variable {d n : ℕ}

def Stage.label {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (p : Coloring G) (reg : Regular G d) (upper : AdjacencyUpper G d)
    (size : Fintype.card V = n) : Stage d n where
  Edges := E
  graph := rename G (Fintype.equivFinOfCardEq size)
  color := renameColor G (Fintype.equivFinOfCardEq size) p
  regular := renameRegular G _ reg
  upper := renameUpper G _ upper

def initial (d : ℕ) : Stage d (2 ^ 0 * (2 * d)) :=
  Stage.label (complete d) (completeColor d) (completeRegular d) (completeUpper d)
    (by simp [two_mul])

theorem Stage.double (T : Stage d n) (supply : Supply d) : Nonempty (Stage d (n * 2)) := by
  letI := T.finite
  obtain ⟨s, signs, good⟩ := supply _ _ T.graph (noLoops _ T.color) (incidentBound _ T.regular)
  exact ⟨Stage.label (twoLift T.graph s) (liftedColor _ s T.color)
    (liftedRegular _ T.regular s) (liftedUpper _ T.upper signs good) (by simp)⟩

theorem stages (supply : Supply d) (m : ℕ) : Nonempty (Stage d (2 ^ m * (2 * d))) := by
  induction m with
  | zero => exact ⟨initial d⟩
  | succ m ih =>
    obtain ⟨T⟩ := ih
    rw [pow_succ, mul_right_comm]
    exact T.double supply

theorem stageOfSupply (supply : Supply d) (m : ℕ) :
    ∃ (E : Type) (_ : Fintype E) (G : Graph (Fin (2 ^ m * (2 * d))) E)
      (p : Coloring G), Regular G d ∧ AdjacencyUpper G d ∧ TwoSided G p d := by
  obtain ⟨T⟩ := stages supply m
  letI := T.finite
  exact ⟨T.Edges, T.finite, T.graph, T.color, T.regular, T.upper,
    twoSidedOfUpper _ T.color T.upper⟩

theorem mssOfSupply {k : ℕ} (hk : 2 ≤ k) (supply : Supply (2 ^ k)) :
    ∃ M : MSS k, Nonempty (∀ i, Coloring (M.graph i)) := by
  let T := fun m => Classical.choice (stages supply m)
  letI : ∀ i, Fintype (T i).Edges := fun i => (T i).finite
  have large : ∀ N : ℕ, ∃ i : ℕ, N < 2 ^ i * (2 * 2 ^ k) := by
    intro N
    have h : 2 ^ 2 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) hk
    exact ⟨N, lt_of_lt_of_le N.lt_two_pow_self (Nat.le_mul_of_pos_right _ (by omega))⟩
  refine ⟨MSS.ofAdjacency (fun i => 2 ^ i * (2 * 2 ^ k)) large
    (fun i => (T i).Edges) (fun i => (T i).graph) (fun i => (T i).regular) ?_,
    ⟨fun i => (T i).color⟩⟩
  intro i
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (T i).upper

end ConeStability.Ramanujan
