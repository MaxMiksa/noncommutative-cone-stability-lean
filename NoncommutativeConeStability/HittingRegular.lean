import NoncommutativeConeStability.HittingBalance

noncomputable section
namespace ConeStability.Hitting
open Finset Incidence

variable {α I J : Type} [Fintype α] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty α]

theorem regular {D : α → Finset I} {B : α → Finset J} {r s a b : ℕ}
    (pairs : ∀ i j, ∃ z, i ∈ D z ∧ j ∈ D z)
    (hit : ∀ i j, ∃ z, i ∈ D z ∧ j ∈ B z)
    (lines : ∀ i, (support D i).card = r) (sets : ∀ j, (support B j).card = s)
    (left : ∀ z, (D z).card = a) (right : ∀ z, (B z).card = b)
    (δ w t : ℝ) (hd : 0 ≤ δ) (hs : (2+δ)*(2+δ-1) ≤ 1+(2+δ))
    (hw : 0 ≤ w) (budget : δ * (Fintype.card α * w) ≤ 1) (cover : 1 ≤ r * w)
    (ht : 0 ≤ t ∧ t ≤ 1 ∧ (2+δ)*t ≤ 1 ∧ 2*t + δ*(s * t) ≤ 1)
    (hp : 0 ≤ (Fintype.card J : ℝ) - (1-t)*b)
    {K : ℝ} (hk : ClassicalBound α K) :
    (Fintype.card I * ((Fintype.card J : ℝ) - (1-t)*b)) * (2+δ-K) ≤
      (Fintype.card J * (a : ℝ)) * (1+K) := by
  let p := (Fintype.card J : ℝ) - (1-t)*b
  have balance : ∑ i, p • block D i ≤ ∑ j, (a : ℝ) • other B (1-t) j := by
    have l : ∑ i, block D i = (a : ℝ) • (1 : α → ℝ) := by
      funext z
      simp [sum_apply,block,sum_boole,left]
    have r : ∑ j, block B j = (b : ℝ) • (1 : α → ℝ) := by
      funext z
      simp [sum_apply,block,sum_boole,right]
    rw [← smul_sum,← smul_sum,l]
    simp only [other,sum_sub_distrib,sum_const,card_univ,← smul_sum,r,smul_smul]
    intro z
    simp [p]
    linarith
  have u := weighted (ofPairs pairs) hd hs (w := fun _ => w) (fun _ => hw)
    (by simpa using budget) (fun i => by simpa [lines] using cover)
    hit (fun _ => t) (fun j => by simpa [sets] using ht)
    (fun _ => p) (fun _ => (a : ℝ)) (fun _ => hp) (fun _ => Nat.cast_nonneg _)
    balance hk
  simpa only [sum_const,card_univ,nsmul_eq_mul,p] using u

end ConeStability.Hitting
