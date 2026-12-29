import NoncommutativeConeStability.Spectral
import NoncommutativeConeStability.Transport

open Finset
noncomputable section
namespace ConeStability.Expanders
open Center

variable {V E X : Type} [NormedAddCommGroup X]

/-- Group a finite family without imposing an order on the edges. -/
theorem binaryFan {I : Type} [DecidableEq I] {B : ℝ} (x : I → X)
    (depth : ℕ) (s : Finset I) (size : s.card = 2 ^ depth)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ B) :
    Fan depth ((2 : ℝ) ^ depth * B) (∑ i ∈ s, x i)
      (fun f => ∑ i ∈ s, f (x i)) := by
  induction depth generalizing s with
  | zero =>
    rw [pow_zero, card_eq_one] at size
    obtain ⟨i, rfl⟩ := size
    simpa using Fan.leaf (hx i (mem_singleton_self _))
  | succ k ih =>
    rw [pow_succ, mul_two] at size
    obtain ⟨t, sub, ht⟩ := exists_subset_card_eq
      (s := s) (n := 2 ^ k) (by omega)
    have hu : (s \ t).card = 2 ^ k := by
      rw [card_sdiff sub, size, ht, Nat.add_sub_cancel]
    have left := ih (s \ t) hu (fun i hi => hx i (mem_sdiff.mp hi).1)
    have right := ih t ht (fun i hi => hx i (sub hi))
    have half : (2 : ℝ) ^ (k + 1) * B / 2 = 2 ^ k * B := by rw [pow_succ]; ring
    rw [← half] at left right
    have both := Fan.join left right
    simpa only [sum_sdiff sub] using both

def endpoint (G : Graph V E) : E ⊕ E → V := Sum.elim G.src G.dst

def oriented (J : E → X) : E ⊕ E → X := Sum.elim J (fun e => -J e)

variable [Fintype E] [DecidableEq V]

def incident (G : Graph V E) (v : V) : Finset (E ⊕ E) :=
  univ.filter (fun a => endpoint G a = v)

def Regular (G : Graph V E) (r : ℕ) : Prop := ∀ v, (incident G v).card = r

variable [NormedSpace ℝ X]

theorem incidenceSum (G : Graph V E) (J : E → X) (v : V) :
    ∑ a ∈ incident G v, oriented J a = divergence G J v := by
  simp only [incident, sum_filter, Fintype.sum_sum_type, endpoint, oriented, Sum.elim_inl,
    Sum.elim_inr, divergence, LinearMap.coe_mk, AddHom.coe_mk, sum_apply,
    Pi.sub_apply, spike, ContinuousLinearMap.single_apply, Pi.single_apply, sum_sub_distrib]
  simp [eq_comm, sub_eq_add_neg, ← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  split <;> simp

variable [Fintype V]

omit [NormedSpace ℝ X] in
theorem oddCancellation (G : Graph V E) (J : E → X)
    (f : X → ℝ) (hf : ∀ x, f (-x) = -f x) :
    ∑ v, ∑ a ∈ incident G v, f (oriented J a) = 0 := by
  simp only [incident, sum_filter]
  rw [sum_comm]
  simp [Fintype.sum_sum_type, oriented, hf]

theorem groupEdges (G : Graph V E) {depth : ℕ} (reg : Regular G (2 ^ depth))
    (J : E → X) {B : ℝ} (cap : ∀ e, ‖J e‖ ≤ B) (x : V → X)
    (hx : divergence G J = x) :
    ∃ a : V → (X → ℝ) → ℝ,
      (∀ v, Fan depth (2 ^ depth * B) (x v) (a v)) ∧
      ∀ f : X → ℝ, (∀ y, f (-y) = -f y) → ∑ v, a v f = 0 := by
  classical
  refine ⟨fun v f => ∑ i ∈ incident G v, f (oriented J i), fun v => ?_, oddCancellation G J⟩
  rw [← hx, ← incidenceSum]
  apply binaryFan _ _ _ (reg v)
  rintro (e|e) _
  · exact cap e
  · simpa [oriented] using cap e

/-- Regular graphs can be supplied at any larger order, not necessarily at
every order. The edges are counted once and carry an arbitrary orientation. -/
structure MSS (depth : ℕ) where
  order : ℕ → ℕ
  unbounded : ∀ N, ∃ i, N < order i
  Edges : ℕ → Type
  [finite : ∀ i, Fintype (Edges i)]
  graph : ∀ i, Graph (Fin (order i)) (Edges i)
  regular : ∀ i, Regular (graph i) (2 ^ depth)
  scalar : ∀ i, Gap (graph i) ℝ (2 ^ depth * gap (2 ^ depth))

/-- The trace data have no graph parameter or flow assumption. -/
structure TraceBase (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype V] where
  corner : (V → X →L[ℝ] ℝ) → Type*
  ambient : (V → X →L[ℝ] ℝ) → Type*
  layer : (V → X →L[ℝ] ℝ) → ℕ → Type*
  hilbert : (V → X →L[ℝ] ℝ) → ℕ → Type*
  domain : (V → X →L[ℝ] ℝ) → ℕ → Type*
  [cornerGroup : ∀ p, NormedAddCommGroup (corner p)]
  [ambientGroup : ∀ p, NormedAddCommGroup (ambient p)]
  [layerGroup : ∀ p n, NormedAddCommGroup (layer p n)]
  [hilbertGroup : ∀ p n, NormedAddCommGroup (hilbert p n)]
  [hilbertSpace : ∀ p n, InnerProductSpace ℝ (hilbert p n)]
  [domainGroup : ∀ p n, NormedAddCommGroup (domain p n)]
  [domainSpace : ∀ p n, NormedSpace ℝ (domain p n)]
  j : ∀ p, corner p → X →L[ℝ] ℝ
  iso : ∀ p, Isometry (j p)
  supported : ∀ p v, p v ∈ Set.range (j p)
  tower : ∀ p, HJX (corner p) (ambient p) (layer p)
  power : ∀ p n, Spectral.Layer V (layer p n) (hilbert p n) (domain p n)

theorem positiveGap {r : ℝ} (hr : 2 < r) : 0 < gap r := by
  have hp : 0 < r := by linarith
  have hu : 2 * Real.sqrt (r - 1) < r := by
    nlinarith [Real.sq_sqrt (show 0 ≤ r - 1 by linarith),
      sq_pos_of_pos (show 0 < r - 2 by linarith), Real.sqrt_nonneg (r - 1)]
  exact sub_pos.mpr ((div_lt_iff₀ hp).mpr (by simpa using hu))

theorem degreeGap {depth : ℕ} (hd : 2 ≤ depth) : 0 < gap (2 ^ depth) := by
  have h : (2 : ℕ) ^ 2 ≤ 2 ^ depth := Nat.pow_le_pow_right (by decide) hd
  have h' : (2 : ℝ) ^ 2 ≤ 2 ^ depth := by exact_mod_cast h
  exact positiveGap (by linarith)

theorem budget {r η : ℝ} (hr : 0 < r) :
    r * (4 / (r * gap r) + η / r) = radius r + η := by
  rw [mul_add, mul_div_cancel₀ _ hr.ne', mul_comm r (gap r), ← div_div,
    mul_div_cancel₀ _ hr.ne']
  rfl

theorem localFans (G : Graph V E) (T : TraceBase X V) (o : V)
    {depth : ℕ} (hd : 2 ≤ depth) (reg : Regular G (2 ^ depth))
    (hg : Gap G ℝ (2 ^ depth * gap (2 ^ depth)))
    (x : V → X) (hn : ∀ v, ‖x v‖ ≤ 1) (hx : ∑ v, x v = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ a : V → (X → ℝ) → ℝ,
      (∀ v, Fan depth (radius (2 ^ depth) + η) (x v) (a v)) ∧
      ∀ f : X → ℝ, (∀ y, f (-y) = -f y) → ∑ v, a v f = 0 := by
  letI := T.cornerGroup
  letI := T.ambientGroup
  letI := T.layerGroup
  letI := T.hilbertGroup
  letI := T.hilbertSpace
  letI := T.domainGroup
  letI := T.domainSpace
  have hr : 0 < (2 : ℝ) ^ depth := by positivity
  obtain ⟨J, hJ, cap⟩ := supportedTraceFlow G o (mul_pos hr (degreeGap hd))
    (div_pos hη hr) hg T.j T.iso T.supported T.tower (fun p n => (T.power p n).toPower) x hx hn
  simpa only [budget hr] using groupEdges G reg J cap x hJ

omit [NormedSpace ℝ X] [DecidableEq V] in
/-- Transport the entire fan, including its observable, by a relabelling.
No graph structure is required on the target vertex type. -/
theorem relabel {I : Type} [Fintype I] (e : I ≃ V)
    {depth : ℕ} {R : ℝ} (x : V → X) (a : I → (X → ℝ) → ℝ)
    (ha : ∀ i, Fan depth R (x (e i)) (a i))
    (hc : ∀ f : X → ℝ, (∀ y, f (-y) = -f y) → ∑ i, a i f = 0) :
    ∃ b : V → (X → ℝ) → ℝ,
      (∀ v, Fan depth R (x v) (b v)) ∧
      ∀ f : X → ℝ, (∀ y, f (-y) = -f y) → ∑ v, b v f = 0 := by
  refine ⟨a ∘ e.symm, fun v => ?_, fun f hf => ?_⟩
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ha (e.symm v)
  · exact (e.symm.sum_comp (fun i => a i f)).trans (hc f hf)

theorem flowSupply {depth : ℕ} (hd : 2 ≤ depth) (M : MSS depth)
    (T : ∀ i, TraceBase X (Fin (M.order i))) :
    FlowSupply X depth (radius (2 ^ depth)) := by
  intro m N
  obtain ⟨i, hi⟩ := M.unbounded (N + m)
  refine ⟨M.order i - m, Nat.lt_sub_iff_add_lt.mpr hi, ?_⟩
  intro V _ size x hn hx η hη
  letI := M.finite
  let e : Fin (M.order i) ≃ V :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, size, Nat.sub_add_cancel (by omega)])
  let o : Fin (M.order i) := ⟨0, by omega⟩
  obtain ⟨a, ha, hc⟩ := localFans (M.graph i) (T i) o hd (M.regular i) (M.scalar i)
    (x ∘ e) (fun v => hn (e v)) ((e.sum_comp x).trans hx) hη
  exact relabel e x a ha hc

/-- The two incidences are counted even for a loop. -/
theorem degreeSum (G : Graph V E) {r : ℕ} (h : Regular G r) (f : V → ℝ) :
    (∑ e, f (G.src e)) + (∑ e, f (G.dst e)) = r * ∑ v, f v := by
  have eq : ∑ v, ∑ _a ∈ incident G v, f v = (r : ℝ) * ∑ v, f v := by
    simp only [sum_const, show ∀ v, (incident G v).card = r from h, nsmul_eq_mul, mul_sum]
  rw [← eq]
  simp only [incident, sum_filter]
  rw [sum_comm]
  simp [Fintype.sum_sum_type, endpoint]

/-- The unnormalised graph Laplacian quadratic form. -/
theorem graphEnergy (G : Graph V E) {r : ℕ} (h : Regular G r) (z : V → ℝ) :
    ∑ e, ‖z (G.src e) - z (G.dst e)‖ ^ 2 =
      r * (∑ v, ‖z v‖ ^ 2) - 2 * ∑ e, z (G.src e) * z (G.dst e) := by
  rw [← degreeSum G h (fun v => ‖z v‖ ^ 2), ← sum_add_distrib, mul_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Only an upper bound on the adjacency form on constants' orthogonal
complement is needed. A bipartite negative eigenvalue is harmless. -/
def AdjacencyUpper (G : Graph V E) (r : ℝ) : Prop :=
  ∀ z : V → ℝ, ∑ v, z v = 0 →
    2 * ∑ e, z (G.src e) * z (G.dst e) ≤
      2 * Real.sqrt (r - 1) * ∑ v, ‖z v‖ ^ 2

theorem scalarGap (G : Graph V E) {r : ℕ} (hr : 0 < r) (h : Regular G r)
    (spec : AdjacencyUpper G r) : Gap G ℝ (r * gap r) := by
  intro z hz
  have hp : (r : ℝ) ≠ 0 := by positivity
  rw [graphEnergy G h, gap, mul_sub, mul_one, mul_div_cancel₀ _ hp, sub_mul]
  exact sub_le_sub_left (spec z hz) _

/-- Constructor using a one-sided Ramanujan adjacency estimate. -/
def MSS.ofAdjacency {depth : ℕ} (order : ℕ → ℕ)
    (unbounded : ∀ N, ∃ i, N < order i) (Edges : ℕ → Type)
    [∀ i, Fintype (Edges i)] (graph : ∀ i, Graph (Fin (order i)) (Edges i))
    (regular : ∀ i, Regular (graph i) (2 ^ depth))
    (spec : ∀ i, AdjacencyUpper (graph i) (2 ^ depth)) : MSS depth where
  order := order
  unbounded := unbounded
  Edges := Edges
  graph := graph
  regular := regular
  scalar := by
    intro i
    have hs : AdjacencyUpper (graph i) ((2 ^ depth : ℕ) : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using spec i
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      scalarGap (graph i) (by positivity : 0 < (2 : ℕ) ^ depth) (regular i) hs

theorem degreeSixteen (M : MSS 4) (T : ∀ i, TraceBase X (Fin (M.order i))) :
    FlowSupply X 4 (radius 16) := by
  simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using flowSupply (by decide) M T

theorem degreeThirtyTwo (M : MSS 5) (T : ∀ i, TraceBase X (Fin (M.order i))) :
    FlowSupply X 5 (radius 32) := by
  simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using flowSupply (by decide) M T

theorem realCompression (M : MSS 5) (T : ∀ i, TraceBase X (Fin (M.order i))) :
    ∃ K : ℝ, K < 30.675 ∧ RealBound X K :=
  ⟨5 * radius 32, realConstant, selfAdjointCompression (degreeThirtyTwo M T)⟩

end ConeStability.Expanders
