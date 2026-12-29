import NoncommutativeConeStability.Ramanujan
import NoncommutativeConeStability.UniformSigned

noncomputable section
namespace ConeStability.TraceBounds

open Effects Improved Expanders

section Nonunital
variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (T : ∀ n : ℕ, TraceBase (selfAdjoint A) (Fin n)) (s : ∀ n, regularity (T n))
include s

omit [PartialOrder A] [StarOrderedRing A] in
theorem real : RealBound (selfAdjoint A) (5*load 32) ∧ realK A < 17.710 := by
  obtain ⟨M,_⟩ := Ramanujan.mss (k := 5) (by decide)
  exact Improved.realBound M (fun i => T (M.order i)) (fun i => s (M.order i))

theorem positive : ConeBound (Positive (A := A)) (1+15/2*load 16) ∧ plusK A < 34.575 := by
  obtain ⟨M,_⟩ := Ramanujan.mss (k := 4) (by decide)
  exact Improved.positiveBound M (fun i => T (M.order i)) (fun i => s (M.order i))

theorem signed : Dyadic.SignedBound A (9*(1+load 8)+1) ∧
    best (Dyadic.SignedBound A) < 71.391 := by
  obtain ⟨M,p,_⟩ := Ramanujan.mss (k := 3) (by decide)
  exact Dyadic.signedBound M p (fun i => T (M.order i)) (fun i => s (M.order i))

end Nonunital

theorem state {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (T : ∀ n : ℕ, TraceBase (selfAdjoint A) (Fin n)) (s : ∀ n, regularity (T n)) :
    StateBound Effect (1 : selfAdjoint A) (29/2*(1+load 16)+5) ∧
    best (StateBound Effect (1 : selfAdjoint A)) < 84.412 := by
  obtain ⟨M,_⟩ := Ramanujan.mss (k := 4) (by decide)
  exact Dyadic.stateBound M (fun i => T (M.order i)) (fun i => s (M.order i))

end ConeStability.TraceBounds
