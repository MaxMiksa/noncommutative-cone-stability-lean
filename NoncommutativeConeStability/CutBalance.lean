import NoncommutativeConeStability.CutSplit

noncomputable section
namespace ConeStability.Flag
open Matrix Wedge Finset Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m s r : ℕ}

theorem balance (h : Flat (@proj m r) ((r:ℝ)/m) r) :
    let t := (r:ℝ)/m
    (1-t) • (∑ i, proj r i) = t • (∑ j : Signs m, (1-proj r j)) := by
  dsimp only
  rw [sum_sub_distrib,h.total,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    ← sub_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem sameLeaves [Nonempty (Slice m r)] (h : Flat (@proj m r) ((r:ℝ)/m) r)
    {F : Block m r → ℝ} (f : Certificate (tests h) F) (i j : Signs m) :
    F (proj r i) = F (proj r j) ∧ F (1-proj r i) = F (1-proj r j) :=
  ⟨f.same (h.unit _).1 (h.unit _).1 ((h.unit _).2.trans (h.unit _).2.symm)
    (fun _ lo hi => (full h _ lo hi).trans (full h _ lo hi).symm),
    f.same (h.complement _).1 (h.complement _).1
      ((h.complement _).2.trans (h.complement _).2.symm)
      (fun k _ _ => symmetry h i j k)⟩

theorem jointEstimate [Nonempty (Slice m (s+s))] (hs : 2 ≤ s) (hm : 4*(s+s) ≤ m)
    (h : Flat (@proj m (s+s)) (((s+s:ℕ):ℝ)/m) (s+s))
    {F : Block m (s+s) → ℝ} (f : Certificate (tests h) F)
    (pair : ∃ q p, Pair (tests h) q p) (i j : Signs m) :
    let t := ((s+s:ℕ):ℝ)/m
    let A := F (proj (s+s) i)
    let B := F (1-proj (s+s) j)
    |A| ≤ 3 ∧ |B| ≤ 1 ∧ |(1-t)*A-t*B| ≤ 3-2*t ∧ 3-2*t < 3 := by
  obtain ⟨q,p,a⟩ := pair
  obtain ⟨v,y,z,b,c,d⟩ := positiveSplit hs hm h
  exact exterior hs hm f a v ⟨y,z,b,c,d⟩ (completion (by omega) hm) i j

end ConeStability.Flag
