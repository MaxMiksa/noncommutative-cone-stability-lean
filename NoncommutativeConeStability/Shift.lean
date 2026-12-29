import NoncommutativeConeStability.Expanders
import NoncommutativeConeStability.EffectTrees
import NoncommutativeConeStability.Signed

open Finset
noncomputable section
namespace ConeStability.Effects
open Center Expanders

variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop}

/-- Only one-sided domination of a finite family in the open ball is needed. -/
def CommonDominant (C : X → Prop) : Prop :=
  ∀ (I : Type) [Fintype I] (J : I → X) (B : ℝ), 0 < B →
    (∀ i, ‖J i‖ < B) → ∃ H, C H ∧ ‖H‖ ≤ B ∧ ∀ i, C (H + J i)

theorem commonOfUnit {u : X} (hu : C u) (hn : ‖u‖ ≤ 1)
    (d : ConeData C E) (order : ∀ x : X, ‖x‖ ≤ 1 → C (u + x)) :
    CommonDominant C := by
  intro I _ J B hp hJ
  refine ⟨B • u, d.scale B u hp.le hu, ?_, fun i => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hp.le]
    exact mul_le_of_le_one_right hp.le hn
  · have small : ‖B⁻¹ • J i‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le]
      exact (inv_mul_le_iff₀ hp).mpr (by simpa using (hJ i).le)
    simpa only [smul_add, smul_inv_smul₀ hp.ne'] using
      d.scale B _ hp.le (order _ small)

/-- A balanced mean with a prescribed total scaling, including its observable. -/
theorem averageGroup [DecidableEq I] (x : I → X) (n : ℕ) (s : Finset I)
    (hs : s.card = 2 ^ n) (c : ℝ)
    (leaves : ∀ i ∈ s, E ((2 ^ n * c) • x i)) :
    Average E n (c • ∑ i ∈ s, x i)
      (fun f => (∑ i ∈ s, f ((2 ^ n * c) • x i)) / 2 ^ n) := by
  induction n generalizing s c with
  | zero =>
    rw [pow_zero, card_eq_one] at hs
    obtain ⟨i, rfl⟩ := hs
    simpa using Average.leaf (leaves i (mem_singleton_self _))
  | succ n ih =>
    rw [pow_succ, mul_two] at hs
    obtain ⟨t, sub, ht⟩ := exists_subset_card_eq (s := s) (n := 2 ^ n) (by omega)
    have hq : (s \ t).card = 2 ^ n := by rw [card_sdiff sub, hs, ht, Nat.add_sub_cancel]
    have eq : (2 : ℝ) ^ (n + 1) * c = 2 ^ n * (2 * c) := by rw [pow_succ, mul_assoc]
    rw [eq] at leaves
    have l := ih (s \ t) hq (2 * c) (fun i hi => leaves i (mem_sdiff.mp hi).1)
    have r := ih t ht (2 * c) (fun i hi => leaves i (sub hi))
    have both := Average.pair l r
    rw [← smul_add, sum_sdiff sub, smul_smul, inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)] at both
    rw [eq, pow_succ]
    simpa only [← add_div, sum_sdiff sub, div_div] using both

theorem rootGroup [DecidableEq I] (x : I → X) (s : Finset I) (hs : s.card = 16)
    (c : ℝ) (leaves : ∀ i ∈ s, E (((8:ℝ) * c) • x i))
    (root : E (c • ∑ i ∈ s, x i)) :
    Root E 3 (c • ∑ i ∈ s, x i)
      (fun f => (∑ i ∈ s, f (((8:ℝ) * c) • x i)) / 8) := by
  obtain ⟨t, sub, ht⟩ := exists_subset_card_eq (s := s) (n := 8) (by omega)
  have hq : (s \ t).card = 8 := by rw [card_sdiff sub, hs, ht]
  have half (a : Finset I) (ha : a.card = 8) (suba : a ⊆ s) :
      Average E 3 (c • ∑ i ∈ a, x i) (fun f => (∑ i ∈ a, f (((8:ℝ) * c) • x i)) / 8) := by
    have h := averageGroup (E := E) x 3 a ha c (fun i hi => by
      rw [show (2:ℝ) ^ 3 = 8 by norm_num]
      exact leaves i (suba hi))
    simpa only [show (2:ℝ) ^ 3 = 8 by norm_num] using h
  refine ⟨root, _, _, _, _, half _ hq sdiff_subset, half _ ht sub, ?_, fun f => ?_⟩
  · rw [← smul_add, sum_sdiff sub]
  · rw [← add_div, sum_sdiff sub]

/-- Signs for an arbitrary orientation of a bipartite graph. -/
structure Coloring (G : Graph V I) where
  side : V → ℝ
  unit : ∀ v, |side v| = 1
  opposite : ∀ i, side (G.src i) = -side (G.dst i)

variable {G : Graph V I}

def port (p : Coloring G) (H : X) (J : I → X) (a : I ⊕ I) : X :=
  H + p.side (endpoint G a) • oriented J a

theorem samePort (p : Coloring G) (H : X) (J : I → X) (i : I) :
    port p H J (.inl i) = port p H J (.inr i) := by
  simp only [port, endpoint, oriented, Sum.elim_inl, Sum.elim_inr, p.opposite i,
    neg_smul, smul_neg]

variable [Fintype I] [DecidableEq V]

theorem sumPorts (p : Coloring G) (H : X) (J : I → X) (reg : Regular G 16) (v : V) :
    ∑ a ∈ incident G v, port p H J a =
      (16 : ℝ) • H + p.side v • divergence G J v := by
  have h (a : I ⊕ I) (ha : a ∈ incident G v) :
      port p H J a = H + p.side v • oriented J a := by
    rw [port, (mem_filter.mp ha).2]
  rw [sum_congr rfl h, sum_add_distrib, sum_const, reg v, ← smul_sum, incidenceSum]
  norm_cast

variable [Fintype V]

theorem balanced (p : Coloring G) (reg : Regular G 16) : ∑ v, p.side v = 0 := by
  have h := degreeSum G reg p.side
  simp only [p.opposite, sum_neg_distrib, neg_add_cancel] at h
  norm_num at h
  linarith

theorem cancelPorts (p : Coloring G) (H : X) (J : I → X) (f : X → ℝ) :
    ∑ v, p.side v * (∑ a ∈ incident G v, f (port p H J a)) = 0 := by
  simp only [incident, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true, Fintype.sum_sum_type, endpoint,
    Sum.elim_inl, Sum.elim_inr, samePort p H J, p.opposite, neg_mul, sum_neg_distrib,
    neg_add_cancel]

omit [Fintype I] in
theorem coneSum (d : ConeData C E) (s : Finset I) (x : I → X)
    (h : ∀ i, C (x i)) : C (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact d.add _ _ (h i) ih

omit [Fintype V] in
theorem portRoot (d : ConeData C E) (p : Coloring G) (reg : Regular G 16)
    {B T : ℝ} (ht : 0 < T) (eq : T = 1 + 16 * B)
    (H : X) (hH : ‖H‖ ≤ B) (J : I → X) (cap : ∀ i, ‖J i‖ ≤ B)
    (pos : ∀ a, C (port p H J a)) (x : V → X) (hn : ∀ v, ‖x v‖ ≤ 1)
    (div : divergence G J = x) (v : V) :
    Root E 3 (T⁻¹ • ((16 : ℝ) • H) + p.side v • (T⁻¹ • x v))
      (fun f => (∑ a ∈ incident G v, f (((8:ℝ) * T⁻¹) • port p H J a)) / 8) := by
  classical
  rw [smul_comm (p.side v) T⁻¹, ← smul_add, ← div, ← sumPorts p H J reg v]
  apply rootGroup _ _ (reg v)
  · intro a _
    have he : ‖oriented J a‖ ≤ B := by
      cases a with
      | inl i => exact cap i
      | inr i => simpa [oriented] using cap i
    have hp : ‖port p H J a‖ ≤ B + B := by
      refine (norm_add_le _ _).trans (add_le_add hH ?_)
      rw [norm_smul, Real.norm_eq_abs, p.unit, one_mul]
      exact he
    rw [mul_comm (8:ℝ), mul_smul]
    apply scaled_member d (d.scale 8 _ (by norm_num) (pos a)) ht
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
    linarith
  · apply scaled_member d (coneSum d _ _ pos) ht
    rw [sumPorts p H J reg v, div]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 16),
      Real.norm_eq_abs, p.unit, one_mul]
    linarith [hn v]

/-- A common translate of the edge family produces two identical copies
of each leaf and opposite weights at its two endpoints. -/
theorem shiftedFans (d : ConeData C E) (dom : CommonDominant C)
    (p : Coloring G) (reg : Regular G 16) {B T : ℝ} (hb : 0 < B)
    (eq : T = 1 + 16 * B) (J : I → X) (cap : ∀ i, ‖J i‖ < B)
    (x : V → X) (hn : ∀ v, ‖x v‖ ≤ 1) (div : divergence G J = x) :
    ∃ (z : X) (a : V → (X → ℝ) → ℝ), E z ∧
      (∀ v, Root E 3 (z + p.side v • (T⁻¹ • x v)) (a v)) ∧
      ∀ f, ∑ v, p.side v * a v f = 0 := by
  have ht : 0 < T := by linarith
  let D := fun a => p.side (endpoint G a) • oriented J a
  have small (a : I ⊕ I) : ‖D a‖ < B := by
    dsimp only [D]
    rw [norm_smul, Real.norm_eq_abs, p.unit, one_mul]
    cases a with
    | inl i => exact cap i
    | inr i => simpa [oriented] using cap i
  obtain ⟨H, ch, bh, pos⟩ := dom _ D B hb small
  let a := fun v (f : X → ℝ) =>
    (∑ i ∈ incident G v, f (((8:ℝ) * T⁻¹) • port p H J i)) / 8
  refine ⟨T⁻¹ • ((16 : ℝ) • H), a, ?_,
    portRoot d p reg ht eq H bh J (fun i => (cap i).le) pos x hn div, fun f => ?_⟩
  · apply scaled_member d (d.scale 16 H (by norm_num) ch) ht
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 16)]
    linarith
  · dsimp only [a]
    simp only [← mul_div_assoc, ← sum_div]
    rw [cancelPorts p H J (fun y => f (((8:ℝ) * T⁻¹) • y)), zero_div]

theorem localShift (d : ConeData C E) (dom : CommonDominant C)
    (p : Coloring G) (reg : Regular G 16) (hg : Gap G ℝ (16 * gap 16))
    (base : TraceBase X V) (o : V)
    (x : V → X) (hn : ∀ v, ‖x v‖ ≤ 1) (hx : ∑ v, x v = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (z : X) (a : V → (X → ℝ) → ℝ), E z ∧
      (∀ v, Root E 3 (z + p.side v • ((scale 16 + η)⁻¹ • x v)) (a v)) ∧
      ∀ f, ∑ v, p.side v * a v f = 0 := by
  letI := base.cornerGroup
  letI := base.ambientGroup
  letI := base.layerGroup
  letI := base.hilbertGroup
  letI := base.hilbertSpace
  letI := base.domainGroup
  letI := base.domainSpace
  have hp := radiusSixteen.1
  obtain ⟨J, div, cap⟩ := supportedTraceFlow G o (mul_pos (by norm_num : (0 : ℝ) < 16) hp)
    (by linarith : 0 < η / 32) hg base.j base.iso base.supported base.tower
      (fun p n => (base.power p n).toPower) x hx hn
  have hr : 0 < radius 16 := div_pos (by norm_num) hp
  let B := (radius 16 + η) / 16
  have hb : 0 < B := by dsimp [B]; linarith
  have eq : scale 16 + η = 1 + 16 * B := by unfold scale B; ring
  refine shiftedFans d dom p reg hb eq J ?_ x hn div
  intro i
  refine (cap i).trans_lt ?_
  rw [mul_comm (16:ℝ) (gap 16), ← div_div]
  change radius 16 / 16 + η / 32 < (radius 16 + η) / 16
  linarith

/-- A bipartite scalar spectral family and trace data suffice; no
translated currents or simultaneous averages are assumed. -/
theorem shiftSupply (d : ConeData C E) (dom : CommonDominant C) (M : MSS 4)
    (color : ∀ i, Coloring (M.graph i))
    (base : ∀ i, TraceBase X (Fin (M.order i))) :
    ShiftSupply E (scale 16) := by
  intro m N
  obtain ⟨i, hi⟩ := M.unbounded (N + m)
  refine ⟨M.order i - m, Nat.lt_sub_iff_add_lt.mpr hi, ?_⟩
  intro U _ size x hn hx η hη
  letI := M.finite
  let e : Fin (M.order i) ≃ U :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, size, Nat.sub_add_cancel (by omega)])
  let o : Fin (M.order i) := ⟨0, by omega⟩
  have reg : Regular (M.graph i) 16 := M.regular i
  have spec : Gap (M.graph i) ℝ (16 * gap 16) := by
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using M.scalar i
  obtain ⟨z, a, hz, ha, hc⟩ := localShift d dom (color i) reg spec (base i) o
    (x ∘ e) (fun v => hn (e v)) ((e.sum_comp x).trans hx) hη
  refine ⟨z, (color i).side ∘ e.symm, a ∘ e.symm, hz,
    fun v => (color i).unit (e.symm v), ?_, fun v => ?_, fun f => ?_⟩
  · exact (e.symm.sum_comp (color i).side).trans (balanced (color i) reg)
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ha (e.symm v)
  · exact (e.symm.sum_comp (fun v => (color i).side v * a v f)).trans (hc f)



section Algebra
variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The positive part of the self-adjoint unit ball. -/
def contractive (x : selfAdjoint A) : Prop := Positive x ∧ ‖x‖ ≤ 1

theorem positiveData : ConeData (Positive (A := A)) contractive where
  zero := le_rfl
  add _ _ := pos_add
  scale _ x ht hx := smul_nonneg ht (show 0 ≤ x.val from hx)
  mono _ _ := norm_left
  effects _ := Iff.rfl

theorem positiveCommon
    (directed : DirectedOn (· ≤ ·) ({x : A | 0 ≤ x} ∩ Metric.ball 0 1)) :
    CommonDominant (Positive (A := A)) := by
  intro F _ J B hp cap
  let y : F → A := fun i => B⁻¹ • (down (J i)).val
  let s : Set A := {x : A | 0 ≤ x} ∩ Metric.ball 0 1
  have hmem (i : F) : y i ∈ s := by
    refine ⟨smul_nonneg (inv_pos.mpr hp).le (show 0 ≤ (down (J i)).val from down_pos _), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_lt_iff₀ hp, mul_one]
    exact lt_of_le_of_lt (CStarAlgebra.norm_negPart_le (J i).val) (cap i)
  have finite (t : Finset F) : ∃ a ∈ s, ∀ i ∈ t, y i ≤ a := by
    classical
    induction t using Finset.induction_on with
    | empty => exact ⟨0, ⟨le_rfl, by simp⟩, by simp⟩
    | @insert i t _ ih =>
      obtain ⟨a, ha, h⟩ := ih
      obtain ⟨b, hb, hab, hib⟩ := directed a ha (y i) (hmem i)
      refine ⟨b, hb, fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact hib
      · exact (h j hj).trans hab
  obtain ⟨a, ⟨ha, hn⟩, hl⟩ := finite univ
  change 0 ≤ a at ha
  rw [Metric.mem_ball, dist_zero_right] at hn
  let u : selfAdjoint A := ⟨a, ha.isSelfAdjoint⟩
  refine ⟨B • u, positiveData.scale B _ hp.le ha, ?_, fun i => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hp.le]
    exact mul_le_of_le_one_right hp.le hn.le
  · have he : (down (J i)).val ≤ B • a := by
      have h := smul_le_smul_of_nonneg_left (hl i (mem_univ i)) hp.le
      simpa only [y, smul_inv_smul₀ hp.ne'] using h
    have hh : Positive (B • u - down (J i)) := sub_nonneg.mpr he
    have eq : B • u + J i = (B • u - down (J i)) + up (J i) := by
      conv_lhs => rw [← ConeStability.split (J i)]
      abel
    rw [eq]
    exact pos_add hh (up_pos _)

open Unitization NNReal CStarAlgebra

/- The resolvent argument follows Jireh Loreaux's approximate-unit proof
in Mathlib (2024, Apache License 2.0). We only need a finite upper bound. -/
private def squeeze (t : ℝ≥0) := 1 - (1 + t)⁻¹

private theorem squeezeMono {a b : A} (ha : 0 ≤ a) (hab : a ≤ b) :
    cfcₙ squeeze a ≤ cfcₙ squeeze b := by
  have hb := ha.trans hab
  unfold squeeze
  rw [← inr_le_iff .., nnreal_cfcₙ_eq_cfc_inr a _, nnreal_cfcₙ_eq_cfc_inr b _]
  rw [← inr_le_iff a b (.of_nonneg ha) (.of_nonneg hb)] at hab
  rw [← inr_nonneg_iff] at ha hb
  have resolvent (c : A⁺¹) (hc : 0 ≤ c) :
      cfc (fun x : ℝ≥0 => 1 - (1 + x)⁻¹) c = 1 - cfc (·⁻¹ : ℝ≥0 → ℝ≥0) (1 + c) := by
    rw [cfc_tsub _ _ _ (fun x _ => by simp) (hg := by fun_prop (disch := intro _ _; positivity)),
      cfc_const_one ℝ≥0 c, cfc_comp' (·⁻¹) (1 + ·) c ?_, cfc_add ..,
      cfc_const_one ℝ≥0 c, cfc_id' ℝ≥0 c]
    exact continuousOn_id.inv₀ (Set.forall_mem_image.mpr fun x _ => by dsimp only [id]; positivity)
  rw [resolvent _ ha, resolvent _ hb]
  apply sub_le_sub_left
  rw [← CFC.rpow_neg_one_eq_cfc_inv, ← CFC.rpow_neg_one_eq_cfc_inv]
  exact rpow_neg_one_le_rpow_neg_one (add_nonneg zero_le_one ha)
    (by gcongr) (isUnit_of_le isUnit_one zero_le_one (le_add_of_nonneg_right ha))

private def stretch (t : ℝ≥0) := t * (1 - t)⁻¹

private theorem squeezeStretch {t : ℝ≥0} (ht : t < 1) : squeeze (stretch t) = t := by
  have hp : 1 - t ≠ 0 := (tsub_pos_of_lt ht).ne'
  have h : 1 + t * (1 - t)⁻¹ = (1 - t)⁻¹ := by
    calc
      _ = (1 - t) * (1 - t)⁻¹ + t * (1 - t)⁻¹ := by rw [mul_inv_cancel₀ hp]
      _ = _ := by rw [← add_mul, tsub_add_cancel_of_le ht.le, one_mul]
  rw [squeeze, stretch, h, inv_inv, tsub_tsub_cancel_of_le ht.le]

private theorem liftContraction {a : A} (ha : 0 ≤ a) (hn : ‖a‖ < 1) :
    cfcₙ squeeze (cfcₙ stretch a) = a := by
  have small (t : ℝ≥0) (ht : t ∈ quasispectrum ℝ≥0 a) : t < 1 :=
    lt_of_le_of_lt (le_nnnorm_of_mem_quasispectrum ht) hn
  have hf : ContinuousOn stretch (quasispectrum ℝ≥0 a) := by
    have nonzero (t : ℝ≥0) (ht : t ∈ quasispectrum ℝ≥0 a) : 1 - t ≠ 0 :=
      (tsub_pos_of_lt (small t ht)).ne'
    unfold stretch
    fun_prop (disch := assumption)
  have hg : ContinuousOn squeeze (stretch '' quasispectrum ℝ≥0 a) := by
    unfold squeeze
    fun_prop (disch := intro _ _; positivity)
  rw [← cfcₙ_comp squeeze stretch a hg (by simp [squeeze, tsub_self]) hf (by simp [stretch]) ha]
  exact (cfcₙ_congr (g := id) (fun t ht => squeezeStretch (small t ht))).trans (cfcₙ_id ℝ≥0 a)

theorem directedPositiveBall :
    DirectedOn (· ≤ ·) ({x : A | 0 ≤ x} ∩ Metric.ball 0 1) := by
  rintro a ⟨(ha : 0 ≤ a), na⟩ b ⟨(hb : 0 ≤ b), nb⟩
  rw [Metric.mem_ball, dist_zero_right] at na nb
  let z := cfcₙ stretch a + cfcₙ stretch b
  have pa : 0 ≤ cfcₙ stretch a := cfcₙ_nonneg_of_predicate
  have pb : 0 ≤ cfcₙ stretch b := cfcₙ_nonneg_of_predicate
  refine ⟨cfcₙ squeeze z, ⟨cfcₙ_nonneg_of_predicate, ?_⟩, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    unfold squeeze
    exact nnnorm_cfcₙ_nnreal_lt fun x _ => tsub_lt_self zero_lt_one (by positivity)
  · exact (liftContraction ha na).symm.le.trans (squeezeMono pa (le_add_of_nonneg_right pb))
  · exact (liftContraction hb nb).symm.le.trans (squeezeMono pb (le_add_of_nonneg_left pa))

theorem nonunitalDominant : CommonDominant (Positive (A := A)) :=
  positiveCommon directedPositiveBall

theorem nonunitalShiftSupply (M : MSS 4) (color : ∀ i, Coloring (M.graph i))
    (base : ∀ i, TraceBase (selfAdjoint A) (Fin (M.order i))) :
    ShiftSupply (contractive (A := A)) (scale 16) :=
  shiftSupply positiveData nonunitalDominant M color base

theorem positiveGenerating : Generating (Positive (A := A)) := by
  intro x
  exact ⟨up x, down x, up_pos x, down_pos x, CStarAlgebra.norm_posPart_le x.val,
    CStarAlgebra.norm_negPart_le x.val, (ConeStability.split x).symm⟩

/-- A continuous signed approximation on the effect ball, without a unit. -/
theorem nonunitalSignedCompression (M : MSS 4) (color : ∀ i, Coloring (M.graph i))
    (base : ∀ i, TraceBase (selfAdjoint A) (Fin (M.order i)))
    {v : selfAdjoint A → ℝ} {ε B : ℝ} (hd : Defect contractive v ε)
    (he : 0 ≤ ε) (hb : ∀ x, contractive x → |v x| ≤ B) :
    ∃ φ : selfAdjoint A →ₗ[ℝ] ℝ, Continuous φ ∧ ∀ x, contractive x →
      |v x - φ x| ≤ (15 * scale 16 + 1) * ε :=
  signedCompression positiveData positiveGenerating (nonunitalShiftSupply M color base) hd he hb

theorem signedExplicit (M : MSS 4) (color : ∀ i, Coloring (M.graph i))
    (base : ∀ i, TraceBase (selfAdjoint A) (Fin (M.order i))) :
    ∃ K : ℝ, K < 132.307 ∧ ∀ (v : selfAdjoint A → ℝ) (ε B : ℝ),
      Defect contractive v ε → 0 ≤ ε → (∀ x, contractive x → |v x| ≤ B) →
      ∃ φ : selfAdjoint A →ₗ[ℝ] ℝ, Continuous φ ∧ ∀ x, contractive x →
        |v x - φ x| ≤ K * ε :=
  ⟨15 * scale 16 + 1, signedConstant, fun _ _ _ hd he hb =>
    nonunitalSignedCompression M color base hd he hb⟩

end Algebra
end ConeStability.Effects
