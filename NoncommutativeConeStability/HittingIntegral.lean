import NoncommutativeConeStability.HittingBalance

noncomputable section
namespace ConeStability.Hitting
open Finset Incidence

variable {α I J : Type} [Fintype α] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty α]

omit [Fintype α] [Nonempty I] [Nonempty α] in
private theorem sumBlock (D : α → Finset I) (p : I → ℕ) (z : α) :
    (∑ i, (p i : ℝ) • block D i) z = ↑(∑ i ∈ D z, p i) := by
  simp [sum_apply,block,← sum_filter]

omit [Fintype α] [Nonempty α] [Nonempty I] in
private theorem domination (D : α → Finset I) (B : α → Finset J)
    (p : I → ℕ) (q : J → ℕ) (L R : ℕ) (hl : 0 < L)
    (balance : ∀ z, L * (∑ i ∈ D z, p i) + R * (∑ j ∈ B z, q j) ≤ L * ∑ j, q j) :
    ∑ i, (p i : ℝ) • block D i ≤ ∑ j, (q j : ℝ) • other B ((R : ℝ)/L) j := by
  have hq : ∑ j, (q j : ℝ) • other B ((R : ℝ)/L) j =
      (∑ j, (q j : ℝ)) • (1 : α → ℝ) -
        ((R : ℝ)/L) • ∑ j, (q j : ℝ) • block B j := by
    funext z
    simp only [other,sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.one_apply,
      mul_sub,mul_one,sum_sub_distrib,mul_sum,mul_left_comm ((R : ℝ)/L)]
  intro z
  rw [sumBlock,hq,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
    Pi.smul_apply,smul_eq_mul,sumBlock]
  have pos : (0 : ℝ) < L := by exact_mod_cast hl
  rw [div_mul_eq_mul_div,le_sub_iff_add_le]
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ pos]
  have u : (L : ℝ) * ↑(∑ i ∈ D z, p i) + R * ↑(∑ j ∈ B z, q j) ≤
      L * ∑ j, (q j : ℝ) := by exact_mod_cast balance z
  linarith only [u]

theorem integral {D : α → Finset I} {B : α → Finset J} {s : ℕ}
    (pairs : ∀ i j, ∃ z, i ∈ D z ∧ j ∈ D z)
    (hit : ∀ i j, ∃ z, i ∈ D z ∧ j ∈ B z)
    (sets : ∀ j, (support B j).card = s)
    (w : α → ℕ) (p : I → ℕ) (q : J → ℕ)
    (W P Q L R k : ℕ) (hw : ∑ z, w z = W) (hp : ∑ i, p i = P) (hq : ∑ j, q j = Q)
    (cover : ∀ i, k ≤ ∑ z ∈ support D i, w z)
    (balance : ∀ z, L * (∑ i ∈ D z, p i) + R * (∑ j ∈ B z, q j) ≤ L * ∑ j, q j)
    (hl : 0 < L) (hk : 0 < k) (δ t : ℝ) (eq : 1-t = (R : ℝ)/L)
    (hd : 0 ≤ δ) (hs : (2+δ)*(2+δ-1) ≤ 1+(2+δ))
    (budget : δ * (W / (k : ℝ)) ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ 1 ∧ (2+δ)*t ≤ 1 ∧ 2*t + δ*(s * t) ≤ 1)
    {K : ℝ} (bound : ClassicalBound α K) :
    P * (2+δ-K) ≤ Q * (1+K) := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have cov (i : I) : 1 ≤ ∑ z ∈ support D i, (w z : ℝ)/k := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,le_div_iff₀ kp,one_mul]
    exact_mod_cast cover i
  have u := weighted (ofPairs pairs) hd hs (w := fun z => (w z : ℝ)/k)
    (fun z => div_nonneg (Nat.cast_nonneg _) kp.le)
    (by simpa only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,hw] using budget)
    cov hit (fun _ => t) (fun j => by simpa [sets] using ht)
    (fun i => (p i : ℝ)) (fun j => (q j : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (by simpa only [eq] using domination D B p q L R hl balance) bound
  simpa only [← Nat.cast_sum,hp,hq] using u

end ConeStability.Hitting
