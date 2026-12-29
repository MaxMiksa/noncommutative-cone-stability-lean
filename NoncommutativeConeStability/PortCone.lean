import NoncommutativeConeStability.BalancedPorts
import NoncommutativeConeStability.PortTransfer
import NoncommutativeConeStability.WeightedLoad

noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports
open Center Expanders Effects Improved
variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {F : selfAdjoint A → ℝ} {δ c h R u : ℝ}

def price (c h : ℝ) := ((6*c+h)/7)*load 16

/-- Interval version of the dual variation inequality. -/
def IntervalCenter (A : Type) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ {V I : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I] (G : Graph V I),
    Regular G 16 → Gap G ℝ (16 * gap 16) → ∀ c h u : ℝ, 0 < c → 0 < h → h ≤ c →
    0 < u → ∀ U : selfAdjoint A, Positive U → ‖U‖ ≤ u →
    ∀ x : V → selfAdjoint A, ∑ v, x v = 0 →
    (∀ v, Positive (x v + h • U) ∧ Positive (c • U - x v)) →
    ∀ φ : V → selfAdjoint A →L[ℝ] ℝ,
    ∑ v, φ v (x v) ≤ (price c h * u / 16) * Center.variation G φ

structure Sample (F : selfAdjoint A → ℝ) (δ c h R : ℝ) (U x : selfAdjoint A)
    (g K : ℝ) : Prop where
  low : Positive (x + h • U)
  high : Positive (c • U - x)
  compare : ∀ (P N : selfAdjoint A) (T : ℝ), R ≤ T → Positive P → Positive N →
    ‖P‖ ≤ T → ‖N‖ ≤ T → P - N = x →
    |g - (F P - F N)| ≤ K + 2*(T-R)*δ - 6*R*δ

def Merge (F : selfAdjoint A → ℝ) (δ : ℝ) : Prop :=
  ∀ x y, Positive x → Positive y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖

theorem costs (hd : 0 ≤ δ) (add : Merge F δ) {k : ℕ} {b : ℝ}
    (x : I → selfAdjoint A) (s : Finset I) (hs : s.card = 2^k)
    (hx : ∀ i, Positive (x i) ∧ ‖x i‖ ≤ b) :
    Positive (∑ i ∈ s, x i) ∧ ‖∑ i ∈ s, x i‖ ≤ (2:ℝ)^k*b ∧
    |F (∑ i ∈ s, x i) - ∑ i ∈ s, F (x i)| ≤ k * δ * ((2:ℝ)^k*b) := by
  classical
  have hp := coneSum positiveData s x (fun i => (hx i).1)
  have bn := (binaryFan x k s hs (fun i _ => (hx i).2)).bound
  refine ⟨hp,bn,?_⟩
  clear hp
  induction k generalizing s with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp (hs.trans (pow_zero _))
    simp
  | succ k ih =>
    rw [pow_succ,mul_two] at hs
    obtain ⟨t,sub,ht⟩ := exists_subset_card_eq (s := s) (n := 2^k) (by omega)
    have hr : (s \ t).card = 2^k := by rw [card_sdiff sub];omega
    have a := ih _ hr
      (binaryFan x k _ hr (fun i _ => (hx i).2)).bound
    have b := ih _ ht
      (binaryFan x k _ ht (fun i _ => (hx i).2)).bound
    have q := add _ _ (coneSum positiveData (s \ t) x (fun i => (hx i).1))
      (coneSum positiveData t x (fun i => (hx i).1))
    rw [sum_sdiff sub] at q
    have h := q.trans (mul_le_mul_of_nonneg_left bn hd)
    rw [← sum_sdiff sub (f := fun i => F (x i))]
    push_cast
    rw [pow_succ] at h ⊢
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h,abs_le.mp a,abs_le.mp b]

omit [StarOrderedRing A] in
theorem vertexCost
    {U x : selfAdjoint A} {g K b T : ℝ} (a : Sample F δ c h R U x g K) (hb : |b|=1)
    (ht : R ≤ T) {P N : selfAdjoint A} {p n : ℝ}
    (pos : Positive P ∧ ‖P‖ ≤ T ∧ |F P - p| ≤ 3*δ*T)
    (neg : Positive N ∧ ‖N‖ ≤ T ∧ |F N - n| ≤ 3*δ*T) (eq : P - N = b • x) :
    |g - b*(p-n)| ≤ K+8*(T-R)*δ := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with e|e
  · rw [e,one_smul] at eq
    rw [e,one_mul]
    have q := a.compare P N T ht pos.1 neg.1 pos.2.1 neg.2.1 eq
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp pos.2.2,abs_le.mp neg.2.2,abs_le.mp q]
  · rw [e,neg_one_smul] at eq
    rw [e,neg_one_mul]
    have q := a.compare N P T ht neg.1 pos.1 neg.2.1 pos.2.1 (by rw [← neg_sub,eq,neg_neg])
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp pos.2.2,abs_le.mp neg.2.2,abs_le.mp q]

end ConeStability.Ports
