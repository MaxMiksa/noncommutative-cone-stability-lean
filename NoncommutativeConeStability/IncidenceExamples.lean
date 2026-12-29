import NoncommutativeConeStability.IncidenceProjective
import NoncommutativeConeStability.IncidenceField
import NoncommutativeConeStability.IncidenceTriple

noncomputable section
namespace ConeStability.Incidence
open Projective

theorem planeBound (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : Fintype.card F ^ 2 + Fintype.card F + 1 ≤ d) :
    6 * (Fintype.card F : ℝ)^2 /
      (3*(Fintype.card F : ℝ)^2 + 4*Fintype.card F + 4) ≤ diagonalK d := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have h1 : 1 ≤ q^2 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q^3 := Nat.one_le_pow _ _ (by omega)
  have card : Fintype.card (Point F 2) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    apply le_trans _ hd
    apply le_of_mul_le_mul_right _ (show 0 < q-1 by omega)
    apply (pointBound F 2).trans
    change q^3-1 ≤ (q^2+q+1)*(q-1)
    rw [Nat.mul_sub,Nat.mul_one]
    have u : (q^2+q+1)*q = q^3+q^2+q := by ring
    omega
  obtain ⟨x,_⟩ := meet F 2 ∅ (by simp)
  haveI : Nonempty (Point F 2) := ⟨x⟩
  haveI : Nonempty (Label F 2) := ⟨⟨1,one_ne_zero⟩⟩
  apply best_lower (Nat.cast_nonneg _) (diagonalFinite d)
  intro K hk
  have v := pairBound (meet F 2) (regular F 2) (dimension card hk)
  rw [count] at v
  change 2 * (↑(q^3-1 : ℕ) - (↑(q^2-1 : ℕ) : ℝ)) / (↑(q^3-1 : ℕ) + (↑(q^2-1 : ℕ) : ℝ)/3) ≤ K at v
  rw [Nat.cast_sub h2,Nat.cast_sub h1] at v
  push_cast at v
  have p : 1 < (q : ℝ) := by exact_mod_cast hq
  have t : 0 < (q : ℝ)-1 := by linarith
  have w : 0 < (q : ℝ)^3 - 1 + ((q : ℝ)^2 - 1)/3 := by
    have h : 0 < ((q : ℝ)-1)*(3*(q : ℝ)^2+4*q+4) := by positivity
    linarith only [h]
  rw [div_le_iff₀ w] at v
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ t
  change (↑q-1)*(6*(q : ℝ)^2) ≤ (↑q-1)*(K*(3*(q : ℝ)^2+4*q+4))
  linarith only [v]

theorem thirteenBound {d : ℕ} (hd : 13 ≤ d) :
    54/43 ≤ diagonalK d ∧ diagonalK d ≤ matrixK d := by
  let D := cyclic 13 {0,1,3,9}
  have h2 : Meets D 2 := by
    apply ofPairs
    unfold D
    decide
  have reg : ∀ a, (D a).card = 4 := by unfold D; decide
  refine ⟨best_lower (Nat.cast_nonneg _) (diagonalFinite d) ?_,compare d⟩
  intro K hk
  have u := pairBound h2 reg (dimension (by simpa using hd) hk)
  norm_num at u
  exact u

theorem beyondTwoByTwo {d : ℕ} (hd : 19 ≤ d) : matrixK 2 < diagonalK d :=
  lt_of_le_of_lt orderTwo.2.2.2 (lt_of_lt_of_le (by norm_num) (nineteenBound hd).1)

theorem tripleEight {d : ℕ} (hd : 585 ≤ d) :
    (2+ (Real.sqrt 2-1)) * 3584 / (4095 + (Real.sqrt 2-1)*511) ≤ diagonalK d := by
  have card : Fintype.card (Point Eight 3) ≤ Fintype.card (Fin d) := by
    have h := pointBound Eight 3
    rw [Eight.size] at h
    rw [Fintype.card_fin]
    omega
  obtain ⟨x,_⟩ := meet Eight 3 ∅ (by simp)
  haveI : Nonempty (Point Eight 3) := ⟨x⟩
  haveI : Nonempty (Label Eight 3) := ⟨⟨1,one_ne_zero⟩⟩
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hu := Real.sqrt_nonneg 2
  have ha : 0 ≤ Real.sqrt 2 - 1 := by nlinarith only [hs,hu]
  have hb : Real.sqrt 2 - 1 ≤ 1/2 := by nlinarith only [hs,hu]
  have he : (Real.sqrt 2 - 1)^2 + 2*(Real.sqrt 2 - 1) = 1 := by linarith only [hs]
  apply best_lower (Nat.cast_nonneg _) (diagonalFinite d)
  intro K hk
  have h := tripleBound (meet Eight 3) ha hb he (regular Eight 3) (dimension card hk)
  rw [count,Eight.size] at h
  norm_num at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

theorem aboveTwo {d : ℕ} (hd : 585 ≤ d) : 2.008 < diagonalK d ∧ diagonalK d ≤ matrixK d := by
  refine ⟨lt_of_lt_of_le ?_ (tripleEight hd),compare d⟩
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hu := Real.sqrt_nonneg 2
  have h : 1.4142 < Real.sqrt 2 := by nlinarith only [hs,hu]
  rw [lt_div_iff₀ (by linarith)]
  linarith

end ConeStability.Incidence
