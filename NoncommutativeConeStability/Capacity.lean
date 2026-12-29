import NoncommutativeConeStability.SharpRoot
import NoncommutativeConeStability.ConeTransport
import NoncommutativeConeStability.Expanders

open Finset Filter Topology
noncomputable section
namespace ConeStability.Improved
open Center Center.Spectral Expanders

def factor : ℝ := 4 / Real.sqrt 3
def load (r : ℝ) := factor / gap r

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem load_pos {r : ℝ} (h : 2 < r) : 0 < load r := div_pos factor_pos (positiveGap h)

section Layers
variable {V E H D X : Type*} [Fintype V] [Fintype E]
  [NormedAddCommGroup X] [NormedAddCommGroup H] [NormedAddCommGroup D] [NormedSpace ℝ D]

def smooth (T : Layer V X H D) : Prop :=
  letI := T.ring
  letI := T.star
  Operations T.laws

theorem limitRoot (T : Layer V X H D) (s : smooth T) (x y : D) :
    ‖T.root x - T.root y‖ ^ 2 ≤ factor * ‖T.inc (x-y)‖ := by
  letI := T.ring
  letI := T.star
  exact le_of_tendsto_of_tendsto (T.rootLimit x y) ((T.normLimit x y).const_mul factor)
    (Eventually.of_forall fun n => sharpRoot s (T.cut x n) (T.cut y n))

variable (G : Graph V E)

theorem sharpFiniteCenter (T : Layer V X H D) (s : smooth T) {k : ℝ} (hk : 0 < k)
    (gap : Gap G H k) (x : V → D) :
    ∃ c : X, ∑ v, ‖T.inc (x v) - c‖ ≤ factor / k * Center.variation G (T.inc ∘ x) := by
  obtain ⟨c, hc⟩ := meanZero T.toPower x
  change ∑ v, T.root (x v - c) = 0 at hc
  refine ⟨T.inc c, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm]
  have h := gap (fun v => T.root (x v - c)) hc
  simp only [T.square, map_sub] at h
  refine h.trans ?_
  unfold Center.variation
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  simpa only [Function.comp_apply, sub_sub_sub_cancel_right, map_sub] using
    limitRoot T s (x (G.src e) - c) (x (G.dst e) - c)

theorem sharpCenter (T : Layer V X H D) (s : smooth T) {k : ℝ} (hk : 0 < k)
    (gap : Gap G H k) : CenterBound G X (factor / k) := by
  intro x L hL
  choose y hy using fun v => approximate T.dense (x v)
  refine centerLimit G x (fun n v => T.inc (y v n)) hy fun n => ?_
  obtain ⟨c, hc⟩ := sharpFiniteCenter G T s hk gap (fun v => y v n)
  refine le_trans (sub_le_iff_le_add'.mpr ((hL c).trans ?_)) hc
  rw [← sum_add_distrib]
  exact sum_le_sum fun v _ => norm_sub_le_norm_sub_add_norm_sub _ _ _


end Layers

variable {V E X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype V]

def regularity (T : TraceBase X V) : Prop :=
  letI := T.layerGroup
  letI := T.hilbertGroup
  letI := T.domainGroup
  letI := T.domainSpace
  ∀ p n, smooth (T.power p n)

section Flow
variable [Fintype E] [DecidableEq V]

theorem flow (G : Graph V E) (T : TraceBase X V) (s : regularity T) (o : V)
    {k η : ℝ} (hk : 0 < k) (hη : 0 < η) (hg : Gap G ℝ k)
    (x : V → X) (hx : ∑ v, x v = 0) (hn : ∀ v, ‖x v‖ ≤ 1) :
    ∃ J : E → X, divergence G J = x ∧ ∀ e, ‖J e‖ ≤ factor / k + η := by
  letI := T.cornerGroup
  letI := T.ambientGroup
  letI := T.layerGroup
  letI := T.hilbertGroup
  letI := T.hilbertSpace
  letI := T.domainGroup
  letI := T.domainSpace
  refine exactDivergence G o (gapConnected G hk hg o) (div_pos factor_pos hk) hη
    (supportTransfer G T.j T.iso T.supported fun p => ?_) x hx hn
  exact hjxTransfer G (T.tower p) fun n =>
    sharpCenter G (T.power p n) (s p n) hk (hilbertGap G hg (T.hilbert p n))

theorem sharpBudget {r η : ℝ} (hr : 0 < r) :
    r * (factor / (r * gap r) + η / r) = load r + η := by
  rw [mul_add, mul_div_cancel₀ _ hr.ne', mul_comm r (gap r), ← div_div,
    mul_div_cancel₀ _ hr.ne']
  rfl

theorem sharpFans (G : Graph V E) (T : TraceBase X V) (s : regularity T) (o : V)
    {depth : ℕ} (hd : 2 ≤ depth) (reg : Regular G (2 ^ depth))
    (hg : Gap G ℝ (2 ^ depth * gap (2 ^ depth)))
    (x : V → X) (hn : ∀ v, ‖x v‖ ≤ 1) (hx : ∑ v, x v = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ a : V → (X → ℝ) → ℝ,
      (∀ v, Fan depth (load (2 ^ depth) + η) (x v) (a v)) ∧
      ∀ f : X → ℝ, (∀ y, f (-y) = -f y) → ∑ v, a v f = 0 := by
  have hr : 0 < (2 : ℝ) ^ depth := by positivity
  obtain ⟨J, hJ, cap⟩ := flow G T s o (mul_pos hr (degreeGap hd)) (div_pos hη hr) hg x hx hn
  simpa only [sharpBudget hr] using groupEdges G reg J cap x hJ


end Flow

theorem flowSupply {depth : ℕ} (hd : 2 ≤ depth) (M : MSS depth)
    (T : ∀ i, TraceBase X (Fin (M.order i))) (s : ∀ i, regularity (T i)) :
    FlowSupply X depth (load (2 ^ depth)) := by
  intro m N
  obtain ⟨i, hi⟩ := M.unbounded (N + m)
  refine ⟨M.order i - m, Nat.lt_sub_iff_add_lt.mpr hi, ?_⟩
  intro V _ size x hn hx η hη
  letI := M.finite
  let e : Fin (M.order i) ≃ V :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, size, Nat.sub_add_cancel (by omega)])
  let o : Fin (M.order i) := ⟨0, by omega⟩
  obtain ⟨a, ha, hc⟩ := sharpFans (M.graph i) (T i) (s i) o hd (M.regular i) (M.scalar i)
    (x ∘ e) (fun v => hn (e v)) ((e.sum_comp x).trans hx) hη
  exact relabel e x a ha hc

theorem selfAdjointCompression (supply : FlowSupply X 5 (load 32)) :
    RealBound X (5 * load 32) := by
  intro F δ hd hom add
  have hz : F 0 = 0 := by simpa using hom 0 0
  have odd : ∀ x, F (-x) = -F x := by intro x; simpa using hom (-1) x
  have hv : VertexEstimate (fun _ => True) F (5 * load 32 * δ) := by
    apply transport (L := 5 * δ) supply odd
    · intro η _ x t a _ _ ha
      rw [← hom]
      exact (ha.realTree hd add).trans (by push_cast; linarith)
    · intro η _ a ha
      rw [← hz]
      exact (ha.realTree hd add).trans (by push_cast; linarith)
  have hp : 0 ≤ load 32 := (load_pos (by norm_num)).le
  obtain ⟨l,hl⟩ := vertexApproximation hv (by positivity) (by rintro x _ rfl; exact hz)
  exact ⟨l,fun x => hl x trivial⟩


variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem coneCompression (supply : FlowSupply (selfAdjoint A) 4 (load 16)) :
    ConeBound (Positive (A := A)) (1 + 15/2*load 16) := by
  intro F δ hd hom add
  have hzero : Positive (0 : (selfAdjoint A)) := le_rfl
  have hz : F 0 = 0 := by simpa using hom 0 0 le_rfl hzero
  have localBound : ∀ (η : ℝ), 0 < η → ∀ x (t : ℝ) a, Positive x → ‖t • x‖ ≤ 1 →
      Fan 4 (load 16+η) (t • x) a →
      |t * F x - a (signedValue F)| ≤ (1 + 15/2*load 16)*δ + (15/2*δ)*η := by
    intro η _ x t a hx ht ha
    obtain ⟨p,n,hp,hn,he,b,_,cost⟩ := splitFan hd add ha
    norm_num only [Nat.cast_ofNat, show ¬ (4:ℕ)=0 by decide, if_false, add_zero] at cost
    have pos (s : ℝ) (hs : 0 ≤ s) : Positive (s • x) := smul_nonneg hs (show 0 ≤ x.val from hx)
    rcases le_total 0 t with h|h
    · have r := orderedCost hd add hp hn (pos _ h) he b ht
      rw [hom _ _ h hx] at r
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (t * F x - (F p - F n)),
        neg_le_abs (t * F x - (F p - F n)), abs_le.mp cost]
    · have e : n-p = (-t) • x := by rw [neg_smul, ← he, neg_sub]
      have r := orderedCost (R := load 16 + η) hd add hn hp (pos _ (neg_nonneg.mpr h)) e
        (by rwa [add_comm]) (by rwa [neg_smul, norm_neg])
      rw [hom _ _ (neg_nonneg.mpr h) hx] at r
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (-t * F x - (F n - F p)),
        neg_le_abs (-t * F x - (F n - F p)), abs_le.mp cost]
  have hv := transport supply (signedOdd F) localBound (by
    intro η hη a ha
    simpa using localBound η hη 0 0 a hzero (by simp) (by simpa using ha))
  have hg : 0 < load 16 := load_pos (by norm_num)
  exact vertexApproximation hv (by positivity) (by rintro x _ rfl; exact hz)

end ConeStability.Improved
