import NoncommutativeConeStability.TripleTree
import NoncommutativeConeStability.TripleVertex

noncomputable section
namespace ConeStability.Triple
open Effects Finset Expanders Center

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop} {u : X} {v : X → ℝ} {ε : ℝ}
variable {I : Type} [DecidableEq I] {B R T : ℝ}

def port (u : X) (B T : ℝ) (y : X) := (8*T⁻¹) • (B • u + y)

theorem portCost (a : ConeData C E) (o : OrderUnit C u) (h : Input E u v ε)
    (hr : 1 ≤ R) (ht : R+1 ≤ T) (hb : 36*B = R) (hs : 48*B ≤ T)
    (s : Finset I) (size : s.card = 36) (y : I → X)
    (cap : ∀ i ∈ s, ‖y i‖ ≤ B) {z : X} (eq : ∑ i ∈ s, y i = z) (hz : ‖z‖ ≤ 1) :
    |v (translate u R T z) - (∑ i ∈ s, v (port u B T (y i)))/8| ≤ 25/2*ε := by
  have pt : 0 < T := by linarith
  have pb : 0 ≤ B := by linarith
  have leaf (i : I) (hi : i ∈ s) :
      C (port u B T (y i)) ∧ ‖port u B T (y i)‖ ≤ 1/3 := by
    have pos : 0 ≤ 8*T⁻¹ := by positivity
    refine ⟨a.scale _ _ pos ((o.ball _ _).mp (cap i hi)).1,?_⟩
    have b : ‖B • u‖ = B := by rw [norm_smul,Real.norm_of_nonneg pb,o.norm,mul_one]
    rw [port,norm_smul,Real.norm_of_nonneg pos,mul_assoc,← div_eq_inv_mul]
    rw [← mul_div_assoc,div_le_iff₀ pt]
    linarith [norm_add_le (B • u) (y i),cap i hi]
  have root : (8:ℝ)⁻¹ • ∑ i ∈ s, port u B T (y i) = translate u R T z := by
    simp only [port,← Finset.smul_sum,sum_add_distrib,sum_const,size,eq,translate]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul,inv_mul_cancel_left₀
      (by norm_num : (8:ℝ) ≠ 0)]
    rw [Nat.cast_ofNat,mul_comm B,hb]
  have d := tree a h.defect (fun i => port u B T (y i)) s size leaf
    (by rw [root]; exact member a o hr ht hz)
  rwa [root] at d

/-- The two evaluations of a port give an odd function of the oriented current. -/
def imbalance (v : X → ℝ) (u : X) (B T : ℝ) (y : X) :=
  v (port u B T y) - v (port u B T (-y))

theorem localCost (a : ConeData C E) (o : OrderUnit C u) (h : Input E u v ε)
    (hr : 1 ≤ R) (ht : R+1 ≤ T) (hb : 36*B = R) (hs : 48*B ≤ T)
    (s : Finset I) (size : s.card = 36) (y : I → X)
    (cap : ∀ i ∈ s, ‖y i‖ ≤ B) {x M : X} (hx : E x) (hm : E M)
    (eq : ∑ i ∈ s, y i = x-M) :
    v x ≤ ‖M‖ + (16*T+3)*ε + T/16*(∑ i ∈ s, imbalance v u B T (y i)) := by
  have p := portCost a o h hr ht hb hs s size y cap eq (diff_le_one a o hx hm)
  have n := portCost a o h hr ht hb hs s size (fun i => -y i)
    (fun i hi => by rw [norm_neg]; exact cap i hi)
    (by rw [sum_neg_distrib,eq,neg_sub]) (diff_le_one a o hm hx)
  have k := sub_le_sub (abs_le.mp p).2 (abs_le.mp n).1
  simp only [imbalance,sum_sub_distrib]
  linarith only [vertex a o h hr ht hm hx,
    mul_le_mul_of_nonneg_left k (show 0 ≤ T by linarith)]

theorem sumCost {V F : Type} [Fintype V] [Fintype F] [DecidableEq V]
    (a : ConeData C E) (o : OrderUnit C u) (h : Input E u v ε)
    (hr : 1 ≤ R) (ht : R+1 ≤ T) (hb : 36*B = R) (hs : 48*B ≤ T)
    (G : Graph V F) (reg : Regular G 36) (x : V → X) (hx : ∀ i, E (x i))
    {M : X} (hm : E M) (avg : (Fintype.card V : ℝ) • M = ∑ i, x i)
    (J : F → X) (cap : ∀ i, ‖J i‖ ≤ B) (eq : divergence G J = fun i => x i - M) :
    ∑ i, v (x i) ≤ ‖∑ i, x i‖ + (Fintype.card V : ℝ)*((16*T+3)*ε) := by
  classical
  have bound (i : F ⊕ F) : ‖oriented J i‖ ≤ B := by
    cases i with
    | inl j => exact cap j
    | inr j => simpa [oriented] using cap j
  have p (i : V) := localCost a o h hr ht hb hs (incident G i) (reg i)
    (oriented J) (fun j _ => bound j) (hx i) hm ((incidenceSum G J i).trans (congrFun eq i))
  have cancel := oddCancellation G J (imbalance v u B T) (by
    intro z
    simp [imbalance])
  have k := sum_le_sum (s := univ) (fun i _ => p i)
  rw [sum_add_distrib,← mul_sum,cancel,mul_zero,add_zero,
    sum_const,card_univ,nsmul_eq_mul,mul_add] at k
  rw [← avg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact k

end ConeStability.Triple
