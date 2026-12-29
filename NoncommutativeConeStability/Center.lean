import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Filter Topology
noncomputable section
namespace ConeStability.Center

variable {V E X H Y : Type*} [Fintype V] [Fintype E]
  [NormedAddCommGroup X] [NormedAddCommGroup H] [NormedAddCommGroup Y]


section PositiveRoot
variable {R : Type*} [Ring R]

/-- Sign and Jordan data for the difference of two positive operators.
The inequalities are trace positivity and the dual test against a contraction. -/
structure SignTest (τ : R →+ ℝ) (U W : R) (delta : ℝ) where
  sign : R
  pos : R
  neg : R
  jordan : pos - neg = U - W
  right : (U - W) * sign = pos + neg
  left : sign * (U - W) = pos + neg
  cyclic : ∀ a b, τ (a * b) = τ (b * a)
  posNeg : 0 ≤ τ (pos * W)
  negPos : 0 ≤ τ (neg * U)
  dual : τ (sign * (U * U - W * W)) ≤ delta

theorem positiveRoot {τ : R →+ ℝ} {U W : R} {d : ℝ}
    (t : SignTest τ U W d) : τ ((U - W) * (U - W)) ≤ d := by
  have sq : U * U - W * W = U * (U - W) + (U - W) * W := by
    rw [mul_sub, sub_mul, sub_add_sub_cancel]
  have lo : τ ((t.pos - t.neg) * (U - W)) ≤
      τ ((t.pos + t.neg) * U) + τ ((t.pos + t.neg) * W) := by
    simp only [sub_mul, mul_sub, add_mul, map_add, map_sub]
    linarith [t.posNeg, t.negPos]
  rw [t.jordan] at lo
  refine lo.trans ?_
  have h := t.dual
  rw [sq, mul_add, map_add, ← mul_assoc, t.cyclic (t.sign * U) (U - W),
    ← mul_assoc, t.right, ← mul_assoc, t.left] at h
  exact h

/-- Compression data before applying the positive square-root inequality. -/
structure CornerData (R : Type*) [Ring R] (cost diagonal leak opposite : ℝ) where
  trace : R →+ ℝ
  a : R
  b : R
  squareError : ℝ
  off : ℝ
  signTest : SignTest trace a b squareError
  traceNorm : R → ℝ
  subadd : ∀ u v, traceNorm (u + v) ≤ traceNorm u + traceNorm v
  main : R
  wrongSign : R
  crossing : R
  identity : a * a - b * b = main + wrongSign + crossing
  value : squareError = traceNorm (a * a - b * b)
  mainNorm : traceNorm main = diagonal
  wrongNorm : traceNorm wrongSign = opposite
  crossingNorm : traceNorm crossing = off
  full : R
  distance : cost = trace ((a - full) * (a - full))
  supported : trace (a * full) = trace (a * b)
  blocks : trace (full * full) = trace (b * b) + off + leak
  remainder : R
  outside : leak = off + trace (remainder * remainder)
  squarePos : 0 ≤ trace (remainder * remainder)

end PositiveRoot

/-- Data from compressing one spectral sign against the other operator. -/
structure Compression (cost diagonal leak opposite : ℝ) where
  corner : ℝ
  off : ℝ
  split : cost = corner + leak + off
  rootTest : corner ≤ diagonal + opposite + off
  contraction : off ≤ leak

def CornerData.compress {R : Type*} [Ring R] {s d a b : ℝ} (h : CornerData R s d a b) :
    Compression s d a b where
  corner := h.trace ((h.a - h.b) * (h.a - h.b))
  off := h.off
  split := by
    refine h.distance.trans ?_
    simp only [sub_mul, mul_sub, map_sub]
    rw [h.signTest.cyclic h.full h.a, h.signTest.cyclic h.b h.a, h.supported, h.blocks]
    ring
  rootTest := by
    refine (positiveRoot h.signTest).trans ?_
    rw [h.value, h.identity]
    have ht := h.subadd (h.main + h.wrongSign) h.crossing
    have hh := h.subadd h.main h.wrongSign
    linarith [h.mainNorm, h.wrongNorm, h.crossingNorm]
  contraction := by linarith [h.outside, h.squarePos]

theorem Compression.bound {s d a b : ℝ} (h : Compression s d a b) :
    s ≤ d + b + 3 * a := by
  linarith [h.split, h.rootTest, h.contraction]

structure Blocks (same delta : ℝ) where
  pos : ℝ
  neg : ℝ
  left : ℝ
  right : ℝ
  alpha : ℝ
  beta : ℝ
  split : same = pos + neg
  algebra : Type*
  [ringInst : Ring algebra]
  positive : CornerData algebra pos left alpha beta
  negative : CornerData algebra neg right beta alpha
  normOne : algebra → ℝ
  triangle : ∀ u v, normOne (u + v) ≤ normOne u + normOne v
  diff : algebra
  reflected : algebra
  original : normOne diff = delta
  invariant : normOne reflected = delta
  diagonalSum : normOne (diff + reflected) = 2 * (left + right)

theorem Blocks.bound {s d : ℝ} (h : Blocks s d) :
    s ≤ d + 4 * (h.alpha + h.beta) := by
  have pinch := h.triangle h.diff h.reflected
  rw [h.diagonalSum, h.original, h.invariant] at pinch
  letI := h.ringInst
  linarith [h.split, h.positive.compress.bound, h.negative.compress.bound]

structure MixedPair (s a b : ℝ) where
  space : Type*
  [add : NormedAddCommGroup space]
  [ip : InnerProductSpace ℝ space]
  u : space
  v : space
  first : ‖u‖ ^ 2 = a
  second : ‖v‖ ^ 2 = b
  product : s = 2 * @inner ℝ _ _ u v

theorem MixedPair.bound {s a b : ℝ} (h : MixedPair s a b) : s ≤ a + b := by
  letI := h.add
  letI := h.ip
  have hsq := norm_sub_sq_real h.u h.v
  linarith [h.product, h.first, h.second, sq_nonneg ‖h.u - h.v‖]


/-- Trace evaluations on the two spectral projections. -/
structure ProjectionTest (a b c d delta : ℝ) where
  algebra : Type*
  [add : AddCommGroup algebra]
  e : algebra →+ ℝ
  h : algebra →+ ℝ
  xp : algebra
  xn : algebra
  yp : algebra
  yn : algebra
  eNeg : e xn = 0
  hNeg : h yn = 0
  first : a = h yp - e yp
  second : b = e yn
  third : c = e xp - h xp
  fourth : d = h xn
  dual : (e - h) ((xp - xn) - (yp - yn)) ≤ delta

theorem ProjectionTest.bound {a b c d δ : ℝ} (t : ProjectionTest a b c d δ) :
    a + b + c + d ≤ δ := by
  letI := t.add
  have ht := t.dual
  simp only [AddMonoidHom.sub_apply, map_sub, t.eNeg, t.hNeg] at ht
  linarith [t.first, t.second, t.third, t.fourth]

structure TraceTests (signedSq delta : ℝ) where
  same : ℝ
  forward : Blocks same delta
  backward : Blocks same delta
  mixed₁ : ℝ
  mixed₂ : ℝ
  expand : signedSq = same + mixed₁ + mixed₂
  test : ProjectionTest forward.alpha forward.beta backward.alpha backward.beta delta
  young₁ : MixedPair mixed₁ backward.alpha forward.beta
  young₂ : MixedPair mixed₂ forward.alpha backward.beta

theorem signedRootEstimate {s d : ℝ} (h : TraceTests s d) : s ≤ 4 * d := by
  linarith [h.forward.bound, h.backward.bound, h.expand, h.test.bound, h.young₁.bound, h.young₂.bound]

structure Graph (V E : Type*) where
  src : E → V
  dst : E → V

variable (G : Graph V E)

def variation (x : V → X) : ℝ := ∑ e, ‖x (G.src e) - x (G.dst e)‖

/-- Lower-bound formulation of the infimum, without attainment. -/
def CenterBound (X : Type*) [NormedAddCommGroup X] (b : ℝ) : Prop :=
  ∀ (x : V → X) (L : ℝ), (∀ c, L ≤ ∑ v, ‖x v - c‖) → L ≤ b * variation G x

def Gap (H : Type*) [NormedAddCommGroup H] (k : ℝ) : Prop :=
  ∀ z : V → H, ∑ v, z v = 0 →
    k * ∑ v, ‖z v‖ ^ 2 ≤ ∑ e, ‖z (G.src e) - z (G.dst e)‖ ^ 2

theorem hilbertGap {k : ℝ} (h : Gap G ℝ k) (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Gap G F k := by
  intro x hx
  let S := Submodule.span ℝ (Set.range x)
  letI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let y : V → S := fun v => ⟨x v, Submodule.subset_span (Set.mem_range_self v)⟩
  have hy : ∑ v, y v = 0 := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_zero, y] using hx
  let B := stdOrthonormalBasis ℝ S
  have ht := sum_le_sum (s := univ) fun i _ =>
    h (fun v => @inner ℝ _ _ (B i) (y v)) (by rw [← inner_sum, hy, inner_zero_right])
  simp only [← mul_sum, ← inner_sub_right] at ht
  conv_lhs at ht => rhs; rw [sum_comm]
  conv_rhs at ht => rw [sum_comm]
  simp only [B.sum_sq_norm_inner] at ht
  simpa only [Submodule.coe_norm, Submodule.coe_sub, y] using ht

/-- Passing the bounded trace tests to the limit of spectral truncations. -/
structure Truncations (s d : ℝ) where
  sq : ℕ → ℝ
  delta : ℕ → ℝ
  tests : ∀ n, TraceTests (sq n) (delta n)
  sqLimit : Tendsto sq atTop (𝓝 s)
  normLimit : Tendsto delta atTop (𝓝 d)

theorem rootLimit {s d : ℝ} (t : Truncations s d) : s ≤ 4 * d :=
  le_of_tendsto_of_tendsto t.sqLimit (t.normLimit.const_mul 4)
    (Eventually.of_forall fun n => signedRootEstimate (t.tests n))

/-- The trace power and its directional derivatives on a dense domain.
The pairing incorporates the factor three halves. -/
structure TracePower (V X H D : Type*) [Fintype V] [NormedAddCommGroup X]
    [NormedAddCommGroup H] [NormedAddCommGroup D] [NormedSpace ℝ D] where
  inc : D →+ X
  dense : DenseRange inc
  root : D → H
  power : D → ℝ
  bounded : Set D
  pairing : bounded → H →+ ℝ
  separates : ∀ z, (∀ u, pairing u z = 0) → z = 0
  derivative : ∀ x (u : bounded), HasDerivAt (fun t : ℝ => power (x + t • (u : D))) (pairing u (root x)) 0
  minimum : ∀ x : V → D, ∃ c : D, ∀ d : D,
    ∑ v, power (x v - c) ≤ ∑ v, power (x v - d)
  square : ∀ x, ‖root x‖ ^ 2 = ‖inc x‖
  tests : ∀ x y, Truncations (‖root x - root y‖ ^ 2) ‖inc (x - y)‖

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem meanZero (T : TracePower V X H D) (x : V → D) :
    ∃ c, ∑ v, T.root (x v - c) = 0 := by
  obtain ⟨c, hc⟩ := T.minimum x
  refine ⟨c, T.separates _ fun u => ?_⟩
  rw [map_sum]
  have hm : IsLocalMin (fun t : ℝ => ∑ v, T.power (x v - c + t • (u : D))) 0 := by
    apply Eventually.of_forall
    intro t
    simpa only [zero_smul, add_zero, sub_sub_eq_add_sub, sub_add_eq_add_sub] using
      hc (c - t • (u : D))
  exact hm.hasDerivAt_eq_zero (HasDerivAt.sum fun v _ => T.derivative (x v - c) u)

theorem finiteTraceCenter (T : TracePower V X H D) {k : ℝ} (hk : 0 < k)
    (gap : Gap G H k) (x : V → D) :
    ∃ c : X, ∑ v, ‖T.inc (x v) - c‖ ≤ 4 / k * variation G (T.inc ∘ x) := by
  obtain ⟨c, hc⟩ := meanZero T x
  refine ⟨T.inc c, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm]
  have h := gap (fun v => T.root (x v - c)) hc
  simp only [T.square, map_sub] at h
  refine h.trans ?_
  unfold variation
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  simpa only [Function.comp_apply, sub_sub_sub_cancel_right, map_sub] using
    rootLimit (T.tests (x (G.src e) - c) (x (G.dst e) - c))

/-- Limit argument used both for truncations and for increasing trace layers. -/
theorem centerLimit {b L : ℝ} (x : V → X) (y : ℕ → V → X)
    (hy : ∀ v, Tendsto (fun n => y n v) atTop (𝓝 (x v)))
    (h : ∀ n, L - ∑ v, ‖x v - y n v‖ ≤ b * variation G (y n)) :
    L ≤ b * variation G x := by
  have herr : Tendsto (fun n => ∑ v, ‖x v - y n v‖) atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum (f := fun v n => ‖x v - y n v‖)
      (a := fun v => ‖x v - x v‖) univ fun v _ => (tendsto_const_nhds.sub (hy v)).norm)
  have hed : Tendsto (fun n => variation G (y n)) atTop (𝓝 (variation G x)) :=
    tendsto_finset_sum univ fun e _ => ((hy (G.src e)).sub (hy (G.dst e))).norm
  simpa using le_of_tendsto_of_tendsto (tendsto_const_nhds.sub herr)
    (tendsto_const_nhds.mul hed) (Eventually.of_forall h)

theorem approximate {A : Type*} {f : A → X} (h : DenseRange f) (x : X) :
    ∃ y : ℕ → A, Tendsto (fun n => f (y n)) atTop (𝓝 x) := by
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp (h x)
  choose y hy using hz
  exact ⟨y, by simpa only [hy] using ht⟩

theorem traceBound (T : TracePower V X H D) {k : ℝ} (hk : 0 < k)
    (gap : Gap G H k) : CenterBound G X (4 / k) := by
  intro x L hL
  choose y hy using fun v => approximate T.dense (x v)
  refine centerLimit G x (fun n v => T.inc (y v n)) hy fun n => ?_
  obtain ⟨c, hc⟩ := finiteTraceCenter G T hk gap (fun v => y v n)
  refine le_trans (sub_le_iff_le_add'.mpr ((hL c).trans ?_)) hc
  rw [← sum_add_distrib]
  exact sum_le_sum fun v _ => norm_sub_le_norm_sub_add_norm_sub _ _ _

variable {Z : ℕ → Type*} [∀ n, NormedAddCommGroup (Z n)]

/-- Isometric layers and a contractive retraction on Hermitian parts. -/
structure HJX (X Y : Type*) (Z : ℕ → Type*) [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [∀ n, NormedAddCommGroup (Z n)] where
  embed : X → Y
  iso : Isometry embed
  retract : Y → X
  left : Function.LeftInverse retract embed
  contract : ∀ y z, dist (retract y) (retract z) ≤ dist y z
  layer : ∀ n, Z n → Y
  isometric : ∀ n, Isometry (layer n)
  nested : ∀ m n, m ≤ n → Set.range (layer m) ⊆ Set.range (layer n)
  dense : DenseRange (fun z : Σ n, Z n => layer z.1 z.2)

omit [Fintype V] in
theorem variationIsometry {j : X → Y} (hj : Isometry j) (x : V → X) :
    variation G (j ∘ x) = variation G x := by
  simp only [variation, Function.comp_apply, ← dist_eq_norm, hj.dist_eq]

theorem hjxTransfer (T : HJX X Y Z) {b : ℝ}
    (layers : ∀ n, CenterBound G (Z n) b) : CenterBound G X b := by
  intro x L hL
  choose z hz using fun v => approximate T.dense (T.embed (x v))
  let y := fun n v => T.layer (z v n).1 (z v n).2
  rw [← variationIsometry G T.iso x]
  refine centerLimit G (T.embed ∘ x) y hz fun n => ?_
  let m := univ.sup (fun v => (z v n).1)
  have common (v : V) : y n v ∈ Set.range (T.layer m) :=
    T.nested _ m (le_sup (f := fun v => (z v n).1) (mem_univ v)) ⟨(z v n).2, rfl⟩
  choose w hw using common
  have eq : T.layer m ∘ w = y n := funext hw
  rw [← eq, variationIsometry G (T.isometric m)]
  apply layers m
  intro c
  rw [sub_le_iff_le_add', ← sum_add_distrib]
  refine (hL (T.retract (T.layer m c))).trans (sum_le_sum fun v _ => ?_)
  simp only [Function.comp_apply, ← dist_eq_norm]
  calc
    _ = dist (T.retract (T.embed (x v))) (T.retract (T.layer m c)) := by rw [T.left _]
    _ ≤ _ := T.contract _ _
    _ ≤ _ := by
      simpa only [(T.isometric m).dist_eq] using
        dist_triangle (T.embed (x v)) (T.layer m (w v)) (T.layer m c)

/-- The supporting corner is allowed to depend on the whole finite family. -/
theorem supportTransfer {b : ℝ} {S : (V → X) → Type*}
    [∀ x, NormedAddCommGroup (S x)]
    (j : ∀ x, S x → X) (iso : ∀ x, Isometry (j x))
    (supported : ∀ (x : V → X) v, x v ∈ Set.range (j x))
    (bound : ∀ x, CenterBound G (S x) b) : CenterBound G X b := by
  intro x L hL
  choose y hy using supported x
  have eq : j x ∘ y = x := funext hy
  rw [← eq, variationIsometry G (iso x)]
  apply bound x
  intro c
  have h := hL (j x c)
  refine h.trans (sum_le_sum fun v _ => ?_)
  rw [← hy v, ← dist_eq_norm, (iso x).dist_eq, dist_eq_norm]

variable [NormedSpace ℝ X]

theorem supportApprox (f : X →L[ℝ] ℝ) {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∃ x, ‖x‖ ≤ b ∧ b * ‖f‖ ≤ f x + ε := by
  by_contra! h
  have h0 := h 0 (by simpa using hb.le)
  rw [map_zero, zero_add] at h0
  have hu : ‖f‖ ≤ (b * ‖f‖ - ε) / b := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg (sub_nonneg.mpr h0.le) hb.le)
    intro x hx
    have hp := h (b • x) (by rw [norm_smul, Real.norm_of_nonneg hb.le, hx, mul_one])
    have hn := h (-(b • x)) (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hb.le, hx, mul_one])
    rw [map_neg, map_smul, smul_eq_mul] at hn
    rw [map_smul, smul_eq_mul] at hp
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · rw [neg_le, le_div_iff₀ hb]
      nlinarith
    · rw [le_div_iff₀ hb]
      nlinarith
  rw [le_div_iff₀ hb] at hu
  nlinarith

theorem edgeSupport (f : E → X →L[ℝ] ℝ) {b u : ℝ} (hb : 0 < b)
    (h : ∀ J : E → X, (∀ e, ‖J e‖ ≤ b) → ∑ e, f e (J e) ≤ u) :
    b * ∑ e, ‖f e‖ ≤ u := by
  apply le_of_forall_pos_le_add
  intro ε he
  let n : ℝ := Fintype.card E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hp : 0 < n + 1 := by linarith
  let t := ε / (n + 1)
  have ht : 0 < t := div_pos he hp
  choose J hJ hsup using fun e => supportApprox (f e) hb ht
  rw [mul_sum]
  refine (sum_le_sum (s := univ) (fun e _ => hsup e)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  apply add_le_add (h J hJ)
  change n * t ≤ ε
  have hh : t * (n + 1) = ε := div_mul_cancel₀ ε hp.ne'
  nlinarith

variable [DecidableEq V]

def spike (v : V) : X →L[ℝ] (V → X) :=
  ContinuousLinearMap.single ℝ (fun _ : V => X) v

theorem reconstruct (x : V → X) : ∑ v, spike v (x v) = x := by
  ext v
  simp only [sum_apply, spike, ContinuousLinearMap.single_apply, sum_pi_single,
    mem_univ, if_true]

def divergence : (E → X) →ₗ[ℝ] (V → X) where
  toFun J := ∑ e, (spike (G.src e) (J e) - spike (G.dst e) (J e))
  map_add' J K := by
    simp only [Pi.add_apply, map_add, add_sub_add_comm, sum_add_distrib]
  map_smul' a J := by
    simp only [Pi.smul_apply, map_smul, ← smul_sub, RingHom.id_apply, smul_sum]

theorem divergenceZero (J : E → X) : ∑ v, divergence G J v = 0 := by
  change ∑ v, (∑ e, (spike (G.src e) (J e) - spike (G.dst e) (J e))) v = 0
  simp only [sum_apply, Pi.sub_apply, spike, ContinuousLinearMap.single_apply, Pi.single_apply]
  rw [sum_comm]
  simp [sum_sub_distrib]

omit [DecidableEq V] in
theorem dualEstimate {b : ℝ} (h : CenterBound G (X →L[ℝ] ℝ) b) (x : V → X)
    (hx : ∑ v, x v = 0) (hn : ∀ v, ‖x v‖ ≤ 1) (φ : V → X →L[ℝ] ℝ) :
    ∑ v, φ v (x v) ≤ b * variation G φ := by
  apply h
  intro c
  have hc : ∑ v, c (x v) = 0 := by rw [← map_sum, hx, map_zero]
  rw [← sub_zero (∑ v, φ v (x v)), ← hc, ← sum_sub_distrib]
  apply sum_le_sum
  intro v _
  calc
    _ ≤ ‖(φ v - c) (x v)‖ := le_abs_self _
    _ ≤ ‖φ v - c‖ * ‖x v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (hn v)

def feasible (b : ℝ) : Set (V → X) :=
  (divergence G) '' {J : E → X | ∀ e, ‖J e‖ ≤ b}

omit [Fintype V] in
theorem feasibleConvex (b : ℝ) : Convex ℝ (feasible (X := X) G b) := by
  apply Convex.linear_image
  intro J hJ K hK a c ha hc hac e
  simp only [Pi.add_apply, Pi.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
  calc
    _ ≤ a * b + c * b := add_le_add (mul_le_mul_of_nonneg_left (hJ e) ha)
      (mul_le_mul_of_nonneg_left (hK e) hc)
    _ = b := by rw [← add_mul, hac, one_mul]

theorem closureFlow {b : ℝ} (hb : 0 < b) (h : CenterBound G (X →L[ℝ] ℝ) b)
    (x : V → X) (hx : ∑ v, x v = 0) (hn : ∀ v, ‖x v‖ ≤ 1) :
    x ∈ closure (feasible G b) := by
  by_contra bad
  obtain ⟨f, u, hu, hlt⟩ := geometric_hahn_banach_closed_point
    (feasibleConvex G b).closure isClosed_closure bad
  let φ := fun v => f.comp (spike v)
  have eq : ∑ v, φ v (x v) = f x := by
    simp only [φ, ContinuousLinearMap.comp_apply, ← map_sum, reconstruct]
  have hφ := dualEstimate G h x hx hn φ
  rw [eq] at hφ
  apply (not_le.mpr hlt) (hφ.trans _)
  apply edgeSupport (fun e => φ (G.src e) - φ (G.dst e)) hb
  intro J hJ
  have hu' := (hu (divergence G J) (subset_closure ⟨J, hJ, rfl⟩)).le
  change f (∑ e, (spike (G.src e) (J e) - spike (G.dst e) (J e))) ≤ u at hu'
  simpa only [map_sum, map_sub, ContinuousLinearMap.sub_apply, φ,
    ContinuousLinearMap.comp_apply] using hu'

/-- Connectivity expressed by propagation from a root along unoriented edges. -/
def Connected (o : V) : Prop :=
  ∀ P : V → Prop, P o → (∀ e, P (G.src e) ↔ P (G.dst e)) → ∀ v, P v

omit [Fintype V] in
theorem edgeFlow (e : E) (x : X) :
    ∃ J : E → X, divergence G J = spike (G.src e) x - spike (G.dst e) x ∧
      ∀ i, ‖J i‖ ≤ ‖x‖ := by
  classical
  refine ⟨fun i => if i = e then x else 0, ?_, ?_⟩
  · simp [divergence, apply_ite]
  · intro i
    by_cases hi : i = e <;> simp [hi]

omit [Fintype V] in
theorem routeToRoot (o : V) (conn : Connected G o) (v : V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : X, ∃ J : E → X,
      divergence G J = spike v x - spike o x ∧ ∀ e, ‖J e‖ ≤ K * ‖x‖ := by
  apply conn (fun w => ∃ K : ℝ, 0 ≤ K ∧ ∀ x : X, ∃ J : E → X,
      divergence G J = spike w x - spike o x ∧ ∀ e, ‖J e‖ ≤ K * ‖x‖)
  · exact ⟨0, le_rfl, fun x => ⟨0, by simp, fun e => by simp⟩⟩
  intro e
  constructor
  · rintro ⟨K, hk, route⟩
    refine ⟨K + 1, by linarith, fun x => ?_⟩
    obtain ⟨J, hJ, bJ⟩ := route x
    obtain ⟨A, hA, bA⟩ := edgeFlow G e x
    refine ⟨J - A, ?_, fun i => ?_⟩
    · rw [map_sub, hJ, hA, sub_sub_sub_cancel_left]
    · rw [Pi.sub_apply, add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (bJ i) (bA i))
  · rintro ⟨K, hk, route⟩
    refine ⟨K + 1, by linarith, fun x => ?_⟩
    obtain ⟨J, hJ, bJ⟩ := route x
    obtain ⟨A, hA, bA⟩ := edgeFlow G e x
    refine ⟨J + A, ?_, fun i => ?_⟩
    · rw [map_add, hJ, hA, add_comm, sub_add_sub_cancel]
    · rw [Pi.add_apply, add_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add (bJ i) (bA i))

theorem boundedRepair (o : V) (conn : Connected G o) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : V → X, ∑ v, x v = 0 →
      ∃ J : E → X, divergence G J = x ∧ ∀ e, ‖J e‖ ≤ C * ‖x‖ := by
  choose K hk routes using routeToRoot (X := X) G o conn
  refine ⟨∑ v, K v, sum_nonneg fun v _ => hk v, fun x hx => ?_⟩
  choose J hJ bJ using fun v => routes v (x v)
  refine ⟨∑ v, J v, ?_, fun e => ?_⟩
  · simp only [map_sum, hJ, sum_sub_distrib, reconstruct]
    rw [← map_sum, hx, map_zero, sub_zero]
  · rw [sum_apply, sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun v _ =>
      (bJ v e).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x v) (hk v)))

theorem exactDivergence (o : V) (conn : Connected G o) {b η : ℝ}
    (hb : 0 < b) (hη : 0 < η) (h : CenterBound G (X →L[ℝ] ℝ) b)
    (x : V → X) (hx : ∑ v, x v = 0) (hn : ∀ v, ‖x v‖ ≤ 1) :
    ∃ J : E → X, divergence G J = x ∧ ∀ e, ‖J e‖ ≤ b + η := by
  obtain ⟨C, hc, repair⟩ := boundedRepair (X := X) G o conn
  have hp : 0 < C + 1 := by linarith
  obtain ⟨_, ⟨J, hJ, rfl⟩, ht⟩ := Metric.mem_closure_iff.mp (closureFlow G hb h x hx hn)
    (η / (C + 1)) (div_pos hη hp)
  rw [dist_eq_norm, lt_div_iff₀ hp] at ht
  obtain ⟨A, hA, bA⟩ := repair (x - divergence G J) (by
    simp only [Pi.sub_apply, sum_sub_distrib, hx, divergenceZero, sub_zero])
  refine ⟨J + A, by rw [map_add, hA, add_comm, sub_add_cancel], fun e => ?_⟩
  rw [Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hJ e) ((bA e).trans
    (by nlinarith [norm_nonneg (x - divergence G J)])))

omit [DecidableEq V] in
theorem gapConnected {k : ℝ} (hk : 0 < k) (gap : Gap G ℝ k) (o : V) :
    Connected G o := by
  classical
  intro P ho step v
  letI : Nonempty V := ⟨o⟩
  let f := fun i => if P i then (1 : ℝ) else 0
  let c := (∑ i, f i) / (Fintype.card V : ℝ)
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz : ∑ i, (f i - c) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      show (Fintype.card V : ℝ) * c = ∑ i, f i from mul_div_cancel₀ _ hn, sub_self]
  have hg := gap (fun i => f i - c) hz
  have he (e : E) : f (G.src e) = f (G.dst e) := by simp only [f, step e]
  simp only [he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero] at hg
  have hu (i : V) : f i = c := by
    have hs := single_le_sum (f := fun j => ‖f j - c‖ ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    have hi : ‖f i - c‖ ^ 2 ≤ 0 := by
      by_contra! hp
      exact (not_lt.mpr hg) (mul_pos hk (hp.trans_le hs))
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (f i - c)]))
  simpa [f, ho] using (hu v).trans (hu o).symm


theorem traceFlow (o : V)
    (T : HJX (X →L[ℝ] ℝ) Y Z) {k η : ℝ} (hk : 0 < k) (hη : 0 < η)
    {W A : ℕ → Type*} [∀ n, NormedAddCommGroup (W n)] [∀ n, InnerProductSpace ℝ (W n)]
    [∀ n, NormedAddCommGroup (A n)] [∀ n, NormedSpace ℝ (A n)]
    (power : ∀ n, TracePower V (Z n) (W n) (A n)) (gap : Gap G ℝ k)
    (x : V → X) (hx : ∑ v, x v = 0) (hn : ∀ v, ‖x v‖ ≤ 1) :
    ∃ J : E → X, divergence G J = x ∧ ∀ e, ‖J e‖ ≤ 4 / k + η :=
  exactDivergence G o (gapConnected G hk gap o) (div_pos (by norm_num) hk) hη
    (hjxTransfer G T fun n => traceBound G (power n) hk (hilbertGap G gap (W n))) x hx hn


/-- General case: each finite dual family is lifted from its own supporting corner. -/
theorem supportedTraceFlow (o : V) {k η : ℝ} (hk : 0 < k) (hη : 0 < η)
    (gap : Gap G ℝ k)
    {S B : (V → X →L[ℝ] ℝ) → Type*}
    [∀ p, NormedAddCommGroup (S p)] [∀ p, NormedAddCommGroup (B p)]
    {L W A : (V → X →L[ℝ] ℝ) → ℕ → Type*}
    [∀ p n, NormedAddCommGroup (L p n)]
    [∀ p n, NormedAddCommGroup (W p n)] [∀ p n, InnerProductSpace ℝ (W p n)]
    [∀ p n, NormedAddCommGroup (A p n)] [∀ p n, NormedSpace ℝ (A p n)]
    (j : ∀ p, S p → (X →L[ℝ] ℝ)) (iso : ∀ p, Isometry (j p))
    (supported : ∀ (p : V → X →L[ℝ] ℝ) v, p v ∈ Set.range (j p))
    (tower : ∀ p, HJX (S p) (B p) (L p))
    (power : ∀ p n, TracePower V (L p n) (W p n) (A p n))
    (x : V → X) (hx : ∑ v, x v = 0) (hn : ∀ v, ‖x v‖ ≤ 1) :
    ∃ J : E → X, divergence G J = x ∧ ∀ e, ‖J e‖ ≤ 4 / k + η := by
  refine exactDivergence G o (gapConnected G hk gap o) (div_pos (by norm_num) hk) hη
    (supportTransfer G j iso supported fun p => ?_) x hx hn
  exact hjxTransfer G (tower p) fun n =>
    traceBound G (power p n) hk (hilbertGap G gap (W p n))

end ConeStability.Center
