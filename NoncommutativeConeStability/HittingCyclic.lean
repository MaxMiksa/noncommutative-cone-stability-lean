import NoncommutativeConeStability.HittingRegular
import NoncommutativeConeStability.IncidenceResults

noncomputable section
namespace ConeStability.Hitting
open Incidence

private theorem cyclicBound {d : ℕ} [NeZero d] (S : Finset ℕ)
    (pairs : ∀ i j, ∃ z, i ∈ cyclic d S z ∧ j ∈ cyclic d S z)
    (lines : ∀ i, (support (cyclic d S) i).card = 4)
    (rows : ∀ z, (cyclic d S z).card = 4)
    (δ t : ℝ) (hd : 0 ≤ δ) (hs : (2+δ)*(2+δ-1) ≤ 1+(2+δ))
    (budget : δ * (d * (1/4 : ℝ)) ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ 1 ∧ (2+δ)*t ≤ 1 ∧ 2*t + δ*(4 * t) ≤ 1)
    (hp : 0 ≤ (d : ℝ) - (1-t)*4)
    {K : ℝ} (hk : ClassicalBound (Fin d) K) :
    (d * ((d : ℝ) - (1-t)*4)) * (2+δ-K) ≤ (d * (4 : ℝ)) * (1+K) := by
  have u := regular pairs pairs lines lines rows rows δ (1/4) t hd hs (by norm_num)
    (by simpa using budget) (by norm_num) (by simpa using ht) (by simpa using hp) hk
  simpa using u

theorem elevenBound {d : ℕ} (hd : 11 ≤ d) : 3194/2541 ≤ diagonalK d := by
  refine le_trans ?_ (diagonalMonotone hd)
  apply best_lower (Nat.cast_nonneg _) (diagonalFinite 11)
  intro K hk
  have u := cyclicBound (d := 11) {0,6,9,10} (by decide) (by decide) (by decide)
    (4/11) (11/38) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num at u
  linarith only [u]

theorem twelveBound {d : ℕ} (hd : 12 ≤ d) : 131/99 ≤ diagonalK d := by
  refine le_trans ?_ (diagonalMonotone hd)
  apply best_lower (Nat.cast_nonneg _) (diagonalFinite 12)
  intro K hk
  have u := cyclicBound (d := 12) {0,6,8,11} (by decide) (by decide) (by decide)
    (4/12) (12/40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num at u
  linarith only [u]

theorem thirteenBound {d : ℕ} (hd : 13 ≤ d) : 5358/3887 ≤ diagonalK d := by
  refine le_trans ?_ (diagonalMonotone hd)
  apply best_lower (Nat.cast_nonneg _) (diagonalFinite 13)
  intro K hk
  have u := cyclicBound (d := 13) {0,7,9,12} (by decide) (by decide) (by decide)
    (4/13) (13/42) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num at u
  linarith only [u]

end ConeStability.Hitting
