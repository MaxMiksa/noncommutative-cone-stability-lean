import NoncommutativeConeStability.Capacity
noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports
open Center Expanders Improved
variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable [Fintype V] [Fintype I] [DecidableEq V]

omit [Fintype V] in
theorem reverseMerge {G : Graph V I} (reg : Regular G 24)
    {B δ : ℝ} (hd : 0 ≤ δ) (F : X → ℝ) (odd : ∀ y, F (-y) = - F y)
    (add : ∀ x y, |F (x+y) - F x - F y| ≤ δ * (‖x‖ + ‖y‖))
    (J : I → X) (cap : ∀ e, ‖J e‖ ≤ B)
    (x : V → X) (div : divergence G J = x) (hn : ∀ v, ‖x v‖ ≤ 1) (v : V) :
    |F (x v) - ∑ i ∈ incident G v, F (oriented J i)| ≤ (1 + 96 * B) * δ := by
  classical
  obtain ⟨s,sub,hs⟩ := exists_subset_card_eq (s := incident G v) (n := 8)
    (by rw [reg v]; decide)
  have ht : (incident G v \ s).card = 16 := by rw [card_sdiff sub, reg v, hs]
  have small (a : I ⊕ I) : ‖oriented J a‖ ≤ B := by
    cases a with
    | inl e => exact cap e
    | inr e => simpa [oriented] using cap e
  have l := binaryFan (oriented J) 3 s hs (fun i _ => small i)
  have r := binaryFan (oriented J) 4 _ ht (fun i _ => small i)
  have z := add (x v) (-(∑ i ∈ s, oriented J i))
  have eq : x v + -(∑ i ∈ s, oriented J i) = ∑ i ∈ incident G v \ s, oriented J i := by
    rw [← div, ← incidenceSum, ← sub_eq_add_neg, sum_sdiff_eq_sub sub]
  rw [eq, odd, norm_neg] at z
  have bound := mul_le_mul_of_nonneg_left (add_le_add (hn v) l.bound) hd
  have a := l.realTree hd add
  have b := r.realTree hd add
  rw [← sum_sdiff sub (f := fun i => F (oriented J i))]
  norm_num at a b bound
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp z,abs_le.mp a,abs_le.mp b,bound]

theorem capFlow {G : Graph V I} (T : TraceBase X V) (s : regularity T)
    (o : V) {r : ℕ} (hr : 2 < (r : ℝ)) (reg : Regular G r) (spec : AdjacencyUpper G r)
    (x : V → X) (hn : ∀ v, ‖x v‖ ≤ 1) (hx : ∑ v, x v = 0)
    {η : ℝ} (he : 0 < η) :
    ∃ J : I → X, divergence G J = x ∧ ∀ e, ‖J e‖ < (load r + η) / r := by
  have hp : 0 < (r : ℝ) := by linarith
  obtain ⟨J,h,cap⟩ := flow G T s o (mul_pos hp (positiveGap hr))
    (div_pos (half_pos he) hp) (scalarGap G (by exact_mod_cast hp) reg spec) x hx hn
  refine ⟨J,h,fun e => (cap e).trans_lt ?_⟩
  rw [mul_comm (r : ℝ) (gap r), ← div_div, ← add_div]
  exact div_lt_div_of_pos_right (add_lt_add_left (half_lt_self he) _) hp

theorem reverseSum {G : Graph V I} (reg : Regular G 24) (spec : AdjacencyUpper G 24)
    (T : TraceBase X V) (s : regularity T) (o : V)
    {δ : ℝ} (hd : 0 ≤ δ) (F : X → ℝ) (odd : ∀ y, F (-y) = - F y)
    (add : ∀ x y, |F (x+y) - F x - F y| ≤ δ * (‖x‖ + ‖y‖))
    (x : V → X) (hn : ∀ v, ‖x v‖ ≤ 1) (hx : ∑ v, x v = 0) :
    |∑ v, F (x v)| ≤ Fintype.card V * ((1 + 4 * load 24) * δ) := by
  apply le_of_forall_pos_le_add
  intro ε he
  let A := (Fintype.card V : ℝ) * (4 * δ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hp : 0 < A+1 := by positivity
  obtain ⟨J,div,cap⟩ := capFlow T s o (by norm_num : 2 < ((24:ℕ):ℝ)) reg
    (by simpa using spec) x hn hx (div_pos he hp)
  have b := (abs_sum_le_sum_abs _ univ).trans
    (sum_le_sum (fun v _ => reverseMerge reg hd F odd add J (fun e => (cap e).le) x div hn v))
  rw [sum_sub_distrib, oddCancellation G J F odd, sub_zero, sum_const, card_univ,
    nsmul_eq_mul] at b
  push_cast at b
  have d := mul_div_cancel₀ ε hp.ne'
  have q := div_pos he hp
  unfold A at d q b
  linarith only [b,d,q]

end ConeStability.Ports
