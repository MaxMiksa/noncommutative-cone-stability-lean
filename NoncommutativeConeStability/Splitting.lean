import NoncommutativeConeStability.Relations
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp

open Finset
namespace ConeStability

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The unused vertices of an order n graph carry zero loads. -/
def VertexEstimate (C : X → Prop) (F : X → ℝ) (D : ℝ) : Prop :=
  ∀ m N : ℕ, ∃ k : ℕ, N < k ∧
    ∀ (V : Type) [Fintype V], Fintype.card V ≤ k+m →
      ∀ (x : V → X) (s : V → ℝ), (∀ i, C (x i)) →
        (∀ i, ‖s i • x i‖ ≤ 1) → ∑ i, s i • x i = 0 →
          |∑ i, s i * F (x i)| ≤ ((k:ℝ)+m)*D

theorem splitRelation {C : X → Prop} {F : X → ℝ} {D : ℝ}
    (h : VertexEstimate C F D) (_hD : 0 ≤ D)
    (h0 : ∀ x, C x → x = 0 → F x = 0)
    {I : Type} [Fintype I] (x : I → X) (s : I → ℝ)
    (hx : ∀ i, C (x i)) (hs : ∑ i, s i • x i = 0) :
    |∑ i, s i * F (x i)| ≤ D * ∑ i, ‖s i • x i‖ := by
  classical
  let L := ∑ i, ‖s i • x i‖
  let W := ∑ i, s i * F (x i)
  have hl : 0 ≤ L := sum_nonneg fun _ _ => norm_nonneg _
  rcases hl.eq_or_lt with hz|hp
  · have he : W = 0 := by
      apply sum_eq_zero
      intro i hi
      have hi' := (sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg (s i • x i))).mp hz.symm i hi
      rcases smul_eq_zero.mp (norm_eq_zero.mp hi') with he|he
      · simp [he]
      · rw [h0 _ (hx i) he, mul_zero]
    change |W| ≤ D * L
    rw [he, ← hz, mul_zero, abs_zero]
  change |W| ≤ D * L
  by_contra! bad
  let m := Fintype.card I
  obtain ⟨N,hN⟩ := exists_nat_gt ((m:ℝ)*D*L / (|W| - D*L))
  obtain ⟨k,hk,hv⟩ := h m N
  have pk : (0:ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt hk
  let a := (k:ℝ)/L
  have pa : 0 < a := div_pos pk hp
  let n := fun i => ⌊a*‖s i • x i‖⌋₊ + 1
  have pn (i) : (0:ℝ) < n i := by exact_mod_cast Nat.succ_pos _
  have size : Fintype.card (Σ i, Fin (n i)) ≤ k + m := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    have e : (∑ i, (n i : ℝ)) ≤ (k:ℝ)+m := calc
      _ ≤ ∑ i, (a * ‖s i • x i‖ + 1) := by
        apply sum_le_sum
        intro i _
        simp only [n, Nat.cast_add, Nat.cast_one]
        exact add_le_add (Nat.floor_le (mul_nonneg pa.le (norm_nonneg (s i • x i)))) le_rfl
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
        exact congrArg (· + (m:ℝ)) (div_mul_cancel₀ _ hp.ne')
    exact_mod_cast e
  let c := fun i => (a / (n i : ℝ)) * s i
  have small (i) : ‖c i • x i‖ ≤ 1 := by
    unfold c
    rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos pa (pn i)),
      div_mul_eq_mul_div, div_le_iff₀ (pn i), one_mul]
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have eq : ∑ v : Σ i, Fin (n i), c v.1 • x v.1 = 0 := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i, a • (s i • x i) := by
        apply sum_congr rfl
        intro i _
        simp only [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, c, ← mul_assoc, mul_div_cancel₀ _ (pn i).ne']
      _ = 0 := by rw [← smul_sum, hs, smul_zero]
  have est := hv _ size (fun v => x v.1) (fun v => c v.1) (fun v => hx v.1)
    (fun v => small v.1) eq
  have val : (∑ v : Σ i, Fin (n i), c v.1 * F (x v.1)) = a * W := by
    rw [Fintype.sum_sigma]
    unfold W
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, c, ← mul_assoc,
      mul_div_cancel₀ _ (pn i).ne']
  rw [val, abs_mul, abs_of_pos pa] at est
  have le := mul_le_mul_of_nonneg_right est hp.le
  have e : a*L = k := div_mul_cancel₀ _ hp.ne'
  have lt := (div_lt_iff₀ (sub_pos.mpr bad)).mp (hN.trans (Nat.cast_lt.mpr hk))
  nlinarith only [le, lt, congrArg (fun t : ℝ => t*|W|) e]

theorem vertexApproximation {C : X → Prop} {F : X → ℝ} {D : ℝ}
    (h : VertexEstimate C F D) (hD : 0 ≤ D)
    (h0 : ∀ x, C x → x = 0 → F x = 0) :
    ∃ l : X →ₗ[ℝ] ℝ, ∀ x, C x → |F x - l x| ≤ D * ‖x‖ := by
  let u : Subtype C → X := Subtype.val
  obtain ⟨l, hl⟩ := (relationCriterion u (fun x => F (u x)) (fun x => D*‖u x‖)
    (fun _ => mul_nonneg hD (norm_nonneg _))).mpr (by
      intro c hc
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, cost, smul_eq_mul] at hc ⊢
      have t := splitRelation h hD h0 (fun i : c.support => u i.val)
        (fun i => c i.val) (fun i => i.val.property) (by rw [Finset.univ_eq_attach, Finset.sum_attach c.support (fun i => c i • u i)]; exact hc)
      simp only [Finset.univ_eq_attach, norm_smul, Real.norm_eq_abs] at t
      rw [Finset.sum_attach c.support (fun i => c i * F (u i)),
        Finset.sum_attach c.support (fun i => |c i| * ‖u i‖), Finset.mul_sum] at t
      exact t.trans_eq (sum_congr rfl fun i _ => by ring))
  exact ⟨l, fun x hx => hl ⟨x,hx⟩⟩

end ConeStability
