import NoncommutativeConeStability.Lift

open Finset
noncomputable section
namespace ConeStability.Ramanujan
open Center Expanders Effects

variable {V W E : Type} {G : Graph V E}

/-- Forgetting edge orientations produces neither loops nor repeated edges. -/
def Simple (H : Graph V E) : Prop :=
  (∀ e, H.src e ≠ H.dst e) ∧
  ∀ e f, (H.src e = H.src f ∧ H.dst e = H.dst f) ∨
    (H.src e = H.dst f ∧ H.dst e = H.src f) → e = f

theorem completeSimple (d : ℕ) : Simple (complete d) := by
  refine ⟨noLoops _ (completeColor d), ?_⟩
  intro e f h
  simp [complete] at h
  exact Prod.ext h.1 h.2

theorem Simple.renameGraph (h : Simple G) (φ : V ≃ W) : Simple (rename G φ) := by
  refine ⟨fun e he => h.1 e (φ.injective he), ?_⟩
  intro e f he
  apply h.2
  simpa only [rename, φ.injective.eq_iff] using he

/-- Equal lifted edges project to equal base edges. Their source sheets then
agree, and reversed equality would force a loop in the base. -/
theorem Simple.lift (h : Simple G) (s : E → ℝ) : Simple (twoLift G s) := by
  refine ⟨fun a ha => h.1 a.1 (congrArg Prod.fst ha), ?_⟩
  intro a b hab
  rcases hab with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact Prod.ext (h.2 a.1 b.1 (.inl ⟨congrArg Prod.fst hs, congrArg Prod.fst ht⟩))
      (congrArg (Prod.snd : V × Bool → Bool) hs)
  · have he := h.2 a.1 b.1 (.inr ⟨congrArg Prod.fst hs, congrArg Prod.fst ht⟩)
    have loop : G.src a.1 = G.dst b.1 := congrArg Prod.fst hs
    rw [he] at loop
    exact (h.1 _ loop).elim

variable [Fintype V] [Fintype W]

def Balanced (p : Coloring G) (n : ℕ) : Prop :=
  (univ.filter fun v => p.side v = 1).card = n ∧
  (univ.filter fun v => p.side v = -1).card = n

private theorem countSide (p : Coloring G) (r : ℝ) :
    (univ.filter fun v => p.side v = r).card =
      ∑ v, if p.side v = r then (1 : ℕ) else 0 := by
  simp

theorem completeBalanced (d : ℕ) : Balanced (completeColor d) d := by
  rw [Balanced, countSide, countSide, Fintype.sum_sum_type, Fintype.sum_sum_type]
  norm_num [completeColor]

theorem Balanced.renameGraph {p : Coloring G} {n : ℕ} (h : Balanced p n) (φ : V ≃ W) :
    Balanced (renameColor G φ p) n := by
  have eq (r : ℝ) : (univ.filter fun v => (renameColor G φ p).side v = r).card =
      (univ.filter fun v => p.side v = r).card := by
    rw [countSide, countSide]
    exact φ.symm.sum_comp (fun v => if p.side v = r then (1 : ℕ) else 0)
  exact ⟨(eq 1).trans h.1, (eq (-1)).trans h.2⟩

theorem Balanced.lift {p : Coloring G} {n : ℕ} (h : Balanced p n) (s : E → ℝ) :
    Balanced (liftedColor G s p) (n * 2) := by
  have eq (r : ℝ) : (univ.filter fun v => (liftedColor G s p).side v = r).card =
      (univ.filter fun v => p.side v = r).card * 2 := by
    rw [countSide, countSide, Fintype.sum_prod_type, sum_mul]
    simp only [Fintype.sum_bool, liftedColor, mul_two]
  exact ⟨(eq 1).trans (congrArg (· * 2) h.1), (eq (-1)).trans (congrArg (· * 2) h.2)⟩

variable {d : ℕ}

theorem simpleStages (supply : Supply d) (m : ℕ) :
    ∃ T : Stage d (2 ^ m * (2 * d)), Simple T.graph ∧ Balanced T.color (2 ^ m * d) := by
  induction m with
  | zero =>
    refine ⟨initial d, (completeSimple d).renameGraph _, ?_⟩
    rw [show 2 ^ 0 * d = d by simp]
    exact (completeBalanced d).renameGraph _
  | succ m ih =>
    obtain ⟨T, hT, hp⟩ := ih
    letI := T.finite
    obtain ⟨s, signs, good⟩ := supply _ _ T.graph hT.1 (incidentBound _ T.regular)
    rw [pow_succ, mul_right_comm (2 ^ m) 2 (2 * d), mul_right_comm (2 ^ m) 2 d]
    exact ⟨Stage.label (twoLift T.graph s) (liftedColor _ s T.color)
      (liftedRegular _ T.regular s) (liftedUpper _ T.upper signs good) (by simp),
      (hT.lift s).renameGraph _, (hp.lift s).renameGraph _⟩

theorem simpleStageOfSupply (supply : Supply d) (m : ℕ) :
    ∃ (E : Type) (_ : Fintype E) (G : Graph (Fin (2 ^ m * (2 * d))) E)
      (p : Coloring G), Regular G d ∧ AdjacencyUpper G d ∧ TwoSided G p d ∧
        Simple G ∧ Balanced p (2 ^ m * d) := by
  obtain ⟨T, hT, hp⟩ := simpleStages supply m
  letI := T.finite
  exact ⟨T.Edges, T.finite, T.graph, T.color, T.regular, T.upper,
    twoSidedOfUpper _ T.color T.upper, hT, hp⟩

/-- A single unbounded family witnessing all the graph properties simultaneously. -/
theorem simpleMssOfSupply {k : ℕ} (hk : 2 ≤ k) (supply : Supply (2 ^ k)) :
    ∃ (M : MSS k) (p : ∀ i, Coloring (M.graph i)),
      ∀ i, M.order i = 2 ^ i * (2 * 2 ^ k) ∧ Simple (M.graph i) ∧
        Balanced (p i) (2 ^ i * 2 ^ k) ∧
        (letI := M.finite i
         AdjacencyUpper (M.graph i) (2 ^ k) ∧ TwoSided (M.graph i) (p i) (2 ^ k)) := by
  choose T hT hp using simpleStages supply
  letI : ∀ i, Fintype (T i).Edges := fun i => (T i).finite
  have large : ∀ N : ℕ, ∃ i : ℕ, N < 2 ^ i * (2 * 2 ^ k) := by
    intro N
    have h : 2 ^ 2 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) hk
    exact ⟨N, lt_of_lt_of_le N.lt_two_pow_self (Nat.le_mul_of_pos_right _ (by omega))⟩
  have spec (i : ℕ) : AdjacencyUpper (T i).graph (2 ^ k) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (T i).upper
  exact ⟨MSS.ofAdjacency (fun i => 2 ^ i * (2 * 2 ^ k)) large
    (fun i => (T i).Edges) (fun i => (T i).graph) (fun i => (T i).regular) spec,
    fun i => (T i).color, fun i =>
      ⟨rfl, hT i, hp i, spec i, twoSidedOfUpper _ (T i).color (spec i)⟩⟩

end ConeStability.Ramanujan
