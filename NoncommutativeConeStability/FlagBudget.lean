import NoncommutativeConeStability.WedgeExterior

namespace ConeStability.Flag
open Finset

private theorem adjacent (m k : ℕ) :
    (k+1)*m.choose (k+1) = (m-k)*m.choose k := by
  by_cases h : k ≤ m
  · have e := Nat.succ_mul_choose_eq m k
    rw [Nat.choose_succ_succ] at e
    rw [Nat.sub_mul,← Nat.add_right_cancel_iff (n := k*m.choose k)]
    rw [Nat.sub_add_cancel (Nat.mul_le_mul_right _ h)]
    simp only [Nat.succ_eq_add_one] at e
    nlinarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k+1),Nat.choose_eq_zero_of_lt (by omega : m < k)]
    simp

theorem dimensionLower {m r : ℕ} (hr : 4 ≤ r) (hm : 4*r ≤ m) :
    m*m + 3 < m.choose r := by
  have mono : m.choose 4 ≤ m.choose r := by
    induction r,hr using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      apply (ih (by omega)).trans
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+1)
      rw [adjacent]
      exact Nat.mul_le_mul_right _ (by omega)
  apply lt_of_lt_of_le _ mono
  have e : 24*m.choose 4 = m*(m-1)*(m-2)*(m-3) := by
    calc
      _ = (4*m.choose 4)*6 := by ring
      _ = (m-3)*((3*m.choose 3)*2) := by rw [adjacent m 3]; ring
      _ = (m-3)*((m-2)*(2*m.choose 2)) := by rw [adjacent m 2]; ring
      _ = _ := by rw [adjacent m 1,Nat.choose_one_right]; ring
  have h : 16 ≤ m := by omega
  have g : 24*(m*m+3) < m*(m-1)*(m-2)*(m-3) := by
    have z : m-1+1 = m := by omega
    have t : 24*(m*m+3) < m*(m-1)*14*13 := by
      nlinarith [congrArg (fun n : ℕ => m*n) z, Nat.mul_le_mul_left m h]
    exact t.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
  omega

theorem probabilityBudget {m r : ℕ} (hr : 4 ≤ r) (hm : 4*r ≤ m) :
    (2:ℝ)^(m*r+1)*(5/8)^(m.choose r-3) < 1 := by
  have d := dimensionLower hr hm
  have l : 2*(m*r+1) ≤ m.choose r-3 := by
    have h := Nat.mul_le_mul_left m hm
    rw [← mul_assoc,mul_comm m 4,mul_assoc] at h
    have pos : 0 < m*r := Nat.mul_pos (by omega) (by omega)
    omega
  calc
    _ ≤ (2:ℝ)^(m*r+1)*(5/8)^(2*(m*r+1)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) l)
        (by positivity)
    _ = ((2:ℝ)*(5/8)^2)^(m*r+1) := by rw [pow_mul,mul_pow]
    _ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- No independence across tests or columns is required. -/
theorem simultaneous {m r : ℕ} (hr : 4 ≤ r) (hm : 4*r ≤ m)
    {I Ω : Type} [Fintype I] (count : Fintype.card I ≤ 2^(m*r))
    (bad : I → Fin 2 → Set Ω) (μ : Set Ω → ℝ)
    (unit : μ Set.univ = 1)
    (union : μ (⋃ i, ⋃ j, bad i j) ≤ ∑ i, ∑ j, μ (bad i j))
    (tail : ∀ i j, μ (bad i j) ≤ (5/8)^(m.choose r-3)) :
    ∃ w, ∀ i j, w ∉ bad i j := by
  by_contra! h
  have eq : (⋃ i, ⋃ j, bad i j) = Set.univ := by
    ext w
    simpa using h w
  rw [eq,unit] at union
  have bound := union.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => tail i j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at bound
  have c : (Fintype.card I : ℝ) ≤ 2^(m*r) := by exact_mod_cast count
  have b := probabilityBudget hr hm
  rw [pow_succ,mul_assoc] at b
  exact (not_lt.mpr (bound.trans (mul_le_mul_of_nonneg_right c (by positivity)))) b

end ConeStability.Flag
