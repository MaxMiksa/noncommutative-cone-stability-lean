import NoncommutativeConeStability.Supply
import NoncommutativeConeStability.LiftSimple
import NoncommutativeConeStability.FactorGraph
import NoncommutativeConeStability.FactorSpectrum

noncomputable section
namespace ConeStability.Ramanujan

open Center Expanders Effects

/-- A simple bipartite graph with the prescribed size on each side. The same
graph comes with the one-sided estimate, the absolute nontrivial spectral
bound, and a partition of its edges into perfect matchings. -/
theorem bipartite {d : ℕ} (hd : 3 ≤ d) (m : ℕ) :
    ∃ (E : Type) (_ : Fintype E) (G : Graph (Fin (2 ^ m * (2 * d))) E)
      (p : Coloring G), Regular G d ∧ Simple G ∧ Balanced p (2 ^ m * d) ∧
      AdjacencyUpper G d ∧ TwoSided G p d ∧
      (∀ μ z, RealEigenvector G μ z → μ ≠ (d : ℝ) → μ ≠ -(d : ℝ) →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1)) ∧
      (∃ c : E → Fin d, ∀ i v, ∃! e, c e = i ∧ (G.src e = v ∨ G.dst e = v)) := by
  obtain ⟨E,f,G,p,reg,upper,bound,simple,bal⟩ := simpleStageOfSupply (supply hd) m
  letI := f
  exact ⟨E,f,G,p,reg,simple,bal,upper,bound,
    fun _ _ => eigenvalue_bound p reg bound,konigGraph p reg⟩

/-- Dyadic degrees for the compression arguments. Both signs of the
nontrivial spectrum are controlled on every member of this family. -/
theorem mss {k : ℕ} (hk : 2 ≤ k) :
    ∃ (M : MSS k) (p : ∀ i, Coloring (M.graph i)),
      ∀ i, M.order i = 2 ^ i * (2 * 2 ^ k) ∧ Simple (M.graph i) ∧
        Balanced (p i) (2 ^ i * 2 ^ k) ∧
        (letI := M.finite i
         AdjacencyUpper (M.graph i) (2 ^ k) ∧ TwoSided (M.graph i) (p i) (2 ^ k)) :=
  simpleMssOfSupply hk (supply (le_trans (by decide : 3 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by decide) hk)))

end ConeStability.Ramanujan
