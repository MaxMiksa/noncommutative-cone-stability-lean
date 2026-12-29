import NoncommutativeConeStability.Splitting

noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports

variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def Averaged (P : X → ℝ → ℝ → Prop) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧
    ∀ (x : Fin n → X) (g K : Fin n → ℝ), (∀ i, P (x i) (g i) (K i)) →
    ∑ i, x i = 0 → |∑ i, g i| ≤ ∑ i, K i

theorem weighted {P : X → ℝ → ℝ → Prop} (avg : Averaged P)
    {D : ℝ} (pad : P 0 0 D) (pd : 0 ≤ D) [Fintype I]
    (x : I → X) (g w K : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, 0 ≤ K i)
    (total : ∑ i, w i = 1) (zero : ∑ i, x i = 0)
    (valid : ∀ i (t : ℝ), 0 ≤ t → t * w i ≤ 1 → P (t • x i) (t * g i) (K i)) :
    |∑ i, g i| ≤ ∑ i, w i * K i := by
  classical
  by_contra! bad
  let m := Fintype.card I
  let Q := |∑ i, g i| - ∑ i, w i * K i
  have hQ : 0 < Q := sub_pos.mpr bad
  obtain ⟨N,hN⟩ := exists_nat_gt (((∑ i, K i) + m * D) / Q)
  obtain ⟨n,hn,h⟩ := avg (N+m)
  let k := n-m
  have hk : N < k := by unfold k; omega
  have pk : 0 < (k:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
  let a := fun i => ⌊(k:ℝ)*w i⌋₊ + 1
  have pa (i) : (0:ℝ) < a i := by exact_mod_cast Nat.succ_pos _
  have upper (i) : (a i:ℝ) ≤ k*w i + 1 := by
    simp only [a,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (mul_nonneg pk.le (hw i))) le_rfl
  have lower (i) : (k:ℝ)*w i ≤ a i := by
    simp only [a,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  let J := Σ i, Fin (a i)
  have size : k ≤ Fintype.card J ∧ Fintype.card J ≤ n := by
    simp only [J,Fintype.card_sigma,Fintype.card_fin]
    have l := sum_le_sum (s := univ) (fun i _ => lower i)
    have u := sum_le_sum (s := univ) (fun i _ => upper i)
    rw [← mul_sum,total,mul_one] at l
    rw [sum_add_distrib,← mul_sum,total,mul_one,sum_const,card_univ,nsmul_eq_mul,mul_one] at u
    constructor
    · exact_mod_cast l
    · have a' : ∑ i, a i ≤ k+m := by exact_mod_cast u
      omega
  let W := J ⊕ Fin (n-Fintype.card J)
  let e : Fin n ≃ W := Fintype.equivOfCardEq (by simp [W,Nat.add_sub_of_le size.2])
  let t := fun i => (k:ℝ)/(a i:ℝ)
  let y : W → X := Sum.elim (fun j => t j.1 • x j.1) (fun _ => 0)
  let z : W → ℝ := Sum.elim (fun j => t j.1 * g j.1) (fun _ => 0)
  let c : W → ℝ := Sum.elim (fun j => K j.1) (fun _ => D)
  have ok (j) : P (y j) (z j) (c j) := by
    rcases j with j|j
    · apply valid j.1 _ (div_nonneg pk.le (pa j.1).le)
      rw [div_mul_eq_mul_div, div_le_iff₀ (pa _),one_mul]
      exact lower _
    · exact pad
  have eq : ∑ j, y j = 0 := by
    simp only [W,y,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero,
      J,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul,t,mul_div_cancel₀ _ (pa _).ne',← smul_sum,zero,smul_zero]
  have b := h (y ∘ e) (z ∘ e) (c ∘ e) (fun i => ok (e i)) ((e.sum_comp y).trans eq)
  change |∑ i, z (e i)| ≤ ∑ i, c (e i) at b
  rw [e.sum_comp z,e.sum_comp c] at b
  simp only [W,z,c,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero,
    J,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,t,← mul_assoc,
    mul_div_cancel₀ _ (pa _).ne',← mul_sum,abs_mul,abs_of_pos pk] at b
  have cap := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_right (upper i) (hK i))
  simp only [add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum] at cap
  have rem : n-Fintype.card J ≤ m := by omega
  have left := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr rem) pd
  have lt := (div_lt_iff₀ hQ).mp (hN.trans (Nat.cast_lt.mpr hk))
  unfold Q at lt
  simp only [J] at left
  linarith only [cap,b,lt,left]

end ConeStability.Ports
