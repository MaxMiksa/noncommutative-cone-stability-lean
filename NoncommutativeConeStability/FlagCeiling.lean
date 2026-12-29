import NoncommutativeConeStability.FlagPaired
import NoncommutativeConeStability.CutBalance

noncomputable section
namespace ConeStability.Flag
open Matrix Wedge Finset Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m s r : ℕ}

/-- The function may depend arbitrarily on the norm and on the full
sequence of joint variational statistics. No regularity is required. -/
theorem ceiling (hs : 2 ≤ s) (hm : 4*(s+s) ≤ m)
    {F : Block m (s+s) → ℝ}
    (hom : ∀ {t : ℝ} {x : Block m (s+s)}, 0 ≤ t → x.PosSemidef → F (t • x) = t * F x)
    (defect : ∀ {x y : Block m (s+s)}, x.PosSemidef → y.PosSemidef →
      |F (x+y)-F x-F y| ≤ ‖x+y‖)
    (data : ∀ {x y : Block m (s+s)}, x.PosSemidef → y.PosSemidef → ‖x‖ = ‖y‖ →
      (∀ k, 1 ≤ k → k ≤ s+s →
        sSup (floors (proj (s+s)) x k) = sSup (floors (proj (s+s)) y k)) → F x = F y)
    (i j : Signs m) :
    let p := ((s+s:ℕ):ℝ)/m
    let A := F (proj (s+s) i)
    let B := F (1-proj (s+s) j)
    (1-p) • (∑ u, proj (s+s) u) = p • (∑ u : Signs m, (1-proj (s+s) u)) ∧
    (∀ u, F (proj (s+s) u) = A ∧ F (1-proj (s+s) u) = B) ∧
    |A| ≤ 3 ∧ |B| ≤ 1 ∧ |(1-p)*A-p*B| ≤ 3-2*p ∧ 3-2*p < 3 := by
  obtain ⟨S,_,size⟩ := exists_subset_card_eq (s := (univ : Index m)) (n := s+s)
    (by rw [card_univ,Fintype.card_fin]; omega)
  letI : Nonempty (Slice m (s+s)) := ⟨⟨S,size⟩⟩
  have h := exteriorFlat (m := m) (r := s+s) (by omega) (by omega)
  have f : Certificate (tests h) F := ⟨hom,defect,data⟩
  exact ⟨balance h,fun u => ⟨(sameLeaves h f u i).1,(sameLeaves h f u j).2⟩,
    jointEstimate hs hm h f (paired hs hm h) i j⟩

end ConeStability.Flag
