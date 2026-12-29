import NoncommutativeConeStability.Splitting
import NoncommutativeConeStability.Bridges
import NoncommutativeConeStability.Constants

open Filter Topology
namespace ConeStability
open Finset
variable {X : Type} [NormedAddCommGroup X]

/-- An ordered binary grouping of all outgoing edge loads.
The final index sums an arbitrary observable over its leaves. -/
inductive Fan : ℕ → ℝ → X → ((X → ℝ) → ℝ) → Prop
  | leaf {B : ℝ} {x : X} (hx : ‖x‖ ≤ B) : Fan 0 B x (fun f => f x)
  | join {k : ℕ} {B : ℝ} {x y : X} {a b : (X → ℝ) → ℝ}
      (l : Fan k (B/2) x a) (r : Fan k (B/2) y b) :
      Fan (k+1) B (x+y) (fun f => a f + b f)

theorem Fan.bound {k B x a} (h : Fan (X := X) k B x a) : ‖x‖ ≤ B := by
  induction h with
  | leaf hx => exact hx
  | @join _ _ x y _ _ _ _ l r => linarith [norm_add_le x y]

theorem Fan.realTree {k B x a} (h : Fan (X := X) k B x a)
    {F : X → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (add : ∀ x y, |F (x+y) - F x - F y| ≤ δ * (‖x‖+‖y‖)) :
    |F x - a F| ≤ k*δ*B := by
  induction h with
  | leaf => simp
  | @join n R x y u v l r il ir =>
    have e := mul_le_mul_of_nonneg_left (add_le_add l.bound r.bound) hd
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp il, abs_le.mp ir, abs_le.mp (add x y)]

/-- Regular graphs of unbounded order with exact divergence, expressed at
the vertices. Antisymmetry is encoded by cancellation of every odd test. -/
def FlowSupply (X : Type) [NormedAddCommGroup X] (depth : ℕ) (R : ℝ) : Prop :=
  ∀ m N : ℕ, ∃ k : ℕ, N < k ∧
    ∀ (V : Type) [Fintype V], Fintype.card V = k+m →
    ∀ x : V → X, (∀ v, ‖x v‖ ≤ 1) → ∑ v, x v = 0 →
    ∀ η : ℝ, 0 < η → ∃ a : V → (X → ℝ) → ℝ,
      (∀ v, Fan depth (R+η) (x v) (a v)) ∧
      ∀ f : X → ℝ, (∀ y, f (-y) = -f y) → ∑ v, a v f = 0

variable [NormedSpace ℝ X]

theorem transport {C : X → Prop} {F f : X → ℝ} {depth : ℕ} {R D L : ℝ}
    (supply : FlowSupply X depth R) (odd : ∀ x, f (-x) = -f x)
    (localCost : ∀ (η : ℝ), 0 < η → ∀ x (t : ℝ) a, C x → ‖t • x‖ ≤ 1 →
      Fan depth (R+η) (t • x) a → |t * F x - a f| ≤ D + L * η)
    (emptyCost : ∀ (η : ℝ), 0 < η → ∀ a, Fan depth (R+η) (0:X) a →
      |0 - a f| ≤ D + L * η) : VertexEstimate C F D := by
  classical
  intro m N
  obtain ⟨k,hk,h⟩ := supply m N
  refine ⟨k,hk,?_⟩
  intro V _ hv x t hx ht hz
  let W := V ⊕ Fin (k+m-Fintype.card V)
  let y : W → X := Sum.elim (fun i => t i • x i) (fun _ => 0)
  let g : W → ℝ := Sum.elim (fun i => t i * F (x i)) (fun _ => 0)
  have hw : Fintype.card W = k+m := by
    simp [W, Nat.add_sub_of_le hv]
  have hy : ∀ i, ‖y i‖ ≤ 1 := by
    rintro (i|i)
    · exact ht i
    · simp [y]
  have he : ∑ i, y i = 0 := by simp [W, y, Fintype.sum_sum_type, hz]
  have estimate (η : ℝ) (hp : 0 < η) :
      |∑ i, t i * F (x i)| ≤ ((k:ℝ)+m)*(D+L*η) := by
    obtain ⟨a,ha,ho⟩ := h W hw y hy he η hp
    have b : ∀ i, |g i - a i f| ≤ D + L * η := by
      rintro (i|i)
      · exact localCost η hp _ _ _ (hx i) (ht i) (ha (.inl i))
      · exact emptyCost η hp _ (ha (.inr i))
    have q := (Finset.abs_sum_le_sum_abs (fun i => g i - a i f) univ).trans
      (Finset.sum_le_sum (fun i _ => b i))
    rw [sum_sub_distrib, ho f odd, sub_zero, sum_const, card_univ, hw, nsmul_eq_mul,
      Nat.cast_add] at q
    simpa [W, g, Fintype.sum_sum_type] using q
  have ct : Continuous (fun η : ℝ => ((k:ℝ)+m)*(D+L*η)) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))
  have lim := (ct.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  simp only [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun η hp => estimate η hp)

theorem selfAdjointCompression (supply : FlowSupply X 5 (radius 32)) :
    RealBound X (5 * radius 32) := by
  intro F δ hd hom add
  have hz : F 0 = 0 := by simpa using hom 0 0
  have odd : ∀ x, F (-x) = -F x := by intro x; simpa using hom (-1) x
  have hv : VertexEstimate (fun _ => True) F (5 * radius 32 * δ) := by
    apply transport (L := 5 * δ) supply odd
    · intro η _ x t a _ _ ha
      rw [← hom]
      exact (ha.realTree hd add).trans (by push_cast; linarith)
    · intro η _ a ha
      rw [← hz]
      exact (ha.realTree hd add).trans (by push_cast; linarith)
  have hp : 0 ≤ radius 32 := div_nonneg (by norm_num) radiusThirtyTwo.1.le
  obtain ⟨l,hl⟩ := vertexApproximation hv (by positivity) (by rintro x _ rfl; exact hz)
  exact ⟨l,fun x => hl x trivial⟩

end ConeStability
