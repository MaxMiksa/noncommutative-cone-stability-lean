import NoncommutativeConeStability.Dyadic
import NoncommutativeConeStability.Budgets

noncomputable section
open Finset
namespace ConeStability.Dyadic
open Center Expanders Effects Improved

variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop} {j : ℕ}

theorem splitGroup [DecidableEq I] (x : I → X) (s : Finset I) (hs : s.card = 2^(j+2))
    (c : ℝ) (leaves : ∀ i ∈ s, E (((2:ℝ)^(j+1) * c) • x i))
    (top : E (c • ∑ i ∈ s, x i)) :
    Root E (j+1) (c • ∑ i ∈ s, x i)
      (fun f => (∑ i ∈ s, f (((2:ℝ)^(j+1) * c) • x i)) / 2^(j+1)) := by
  rw [pow_succ,mul_two] at hs
  obtain ⟨t, sub, ht⟩ := exists_subset_card_eq (s := s) (n := 2^(j+1)) (by omega)
  have hq : (s \ t).card = 2^(j+1) := by rw [card_sdiff sub, hs, ht, Nat.add_sub_cancel]
  refine ⟨top,_,_,_,_, averageGroup x _ _ hq c (fun i hi => leaves i (mem_sdiff.mp hi).1),
    averageGroup x _ _ ht c (fun i hi => leaves i (sub hi)), ?_, fun f => ?_⟩
  · rw [← smul_add, sum_sdiff sub]
  · rw [← add_div, sum_sdiff sub]

variable {G : Graph V I} [Fintype I] [DecidableEq V]

theorem sumPort (p : Coloring G) (H : X) (J : I → X) (reg : Regular G (2^(j+2))) (v : V) :
    ∑ a ∈ incident G v, port p H J a =
      ((2:ℝ)^(j+2)) • H + p.side v • divergence G J v := by
  have h (a : I ⊕ I) (ha : a ∈ incident G v) :
      port p H J a = H + p.side v • oriented J a := by
    rw [port, (mem_filter.mp ha).2]
  rw [sum_congr rfl h, sum_add_distrib, sum_const, reg v, ← smul_sum, incidenceSum]
  rw [← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow,Nat.cast_ofNat]

variable [Fintype V]

theorem totalSide (p : Coloring G) (reg : Regular G (2^(j+2))) : ∑ v, p.side v = 0 := by
  have h := degreeSum G reg p.side
  simp only [p.opposite, sum_neg_distrib, neg_add_cancel] at h
  push_cast at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

omit [Fintype V] in
theorem portGroup (d : ConeData C E) (p : Coloring G) (reg : Regular G (2^(j+2)))
    {B T : ℝ} (ht : 0 < T) (eq : T = 1 + 2^(j+2) * B)
    (H : X) (hH : ‖H‖ ≤ B) (J : I → X) (cap : ∀ i, ‖J i‖ ≤ B)
    (pos : ∀ a, C (port p H J a)) (x : V → X) (hn : ∀ v, ‖x v‖ ≤ 1)
    (div : divergence G J = x) (v : V) :
    Root E (j+1) (T⁻¹ • (((2:ℝ)^(j+2)) • H) + p.side v • (T⁻¹ • x v))
      (fun f => (∑ a ∈ incident G v, f ((((2:ℝ)^(j+1)) * T⁻¹) • port p H J a)) / 2^(j+1)) := by
  classical
  rw [smul_comm (p.side v) T⁻¹, ← smul_add, ← div, ← sumPort p H J reg v]
  apply splitGroup _ _ (reg v)
  · intro a _
    have he : ‖oriented J a‖ ≤ B := by
      cases a with
      | inl i => exact cap i
      | inr i => simpa [oriented] using cap i
    have hp : ‖port p H J a‖ ≤ B + B := by
      refine (norm_add_le _ _).trans (add_le_add hH ?_)
      rw [norm_smul, Real.norm_eq_abs, p.unit, one_mul]
      exact he
    rw [mul_comm ((2:ℝ)^(j+1)), mul_smul]
    apply scaled_member d (d.scale (2^(j+1)) _ (by positivity) (pos a)) ht
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2^(j+1))]
    rw [pow_succ] at eq
    linarith [mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 2^(j+1))]
  · apply scaled_member d (coneSum d _ _ pos) ht
    rw [sumPort p H J reg v, div]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2^(j+2)),
      Real.norm_eq_abs, p.unit, one_mul]
    linarith [hn v,mul_le_mul_of_nonneg_left hH (by positivity : (0:ℝ) ≤ 2^(j+2))]

/-- A common translate of the edge family produces two identical copies
of each leaf and opposite weights at its two endpoints. -/
theorem translateFans (d : ConeData C E) (dom : CommonDominant C)
    (p : Coloring G) (reg : Regular G (2^(j+2))) {B T : ℝ} (hb : 0 < B)
    (eq : T = 1 + 2^(j+2) * B) (J : I → X) (cap : ∀ i, ‖J i‖ < B)
    (x : V → X) (hn : ∀ v, ‖x v‖ ≤ 1) (div : divergence G J = x) :
    ∃ (z : X) (a : V → (X → ℝ) → ℝ), E z ∧
      (∀ v, Root E (j+1) (z + p.side v • (T⁻¹ • x v)) (a v)) ∧
      ∀ f, ∑ v, p.side v * a v f = 0 := by
  have ht : 0 < T := by rw [eq]; positivity
  let D := fun a => p.side (endpoint G a) • oriented J a
  have small (a : I ⊕ I) : ‖D a‖ < B := by
    dsimp only [D]
    rw [norm_smul, Real.norm_eq_abs, p.unit, one_mul]
    cases a with
    | inl i => exact cap i
    | inr i => simpa [oriented] using cap i
  obtain ⟨H, ch, bh, pos⟩ := dom _ D B hb small
  let a := fun v (f : X → ℝ) =>
    (∑ i ∈ incident G v, f ((((2:ℝ)^(j+1)) * T⁻¹) • port p H J i)) / 2^(j+1)
  refine ⟨T⁻¹ • (((2:ℝ)^(j+2)) • H), a, ?_,
    portGroup d p reg ht eq H bh J (fun i => (cap i).le) pos x hn div, fun f => ?_⟩
  · apply scaled_member d (d.scale (2^(j+2)) H (by positivity) ch) ht
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2^(j+2))]
    linarith [mul_le_mul_of_nonneg_left bh (by positivity : (0:ℝ) ≤ 2^(j+2))]
  · dsimp only [a]
    simp only [← mul_div_assoc, ← sum_div]
    rw [cancelPorts p H J (fun y => f ((((2:ℝ)^(j+1)) * T⁻¹) • y)), zero_div]

theorem localTranslation (d : ConeData C E) (dom : CommonDominant C)
    (p : Coloring G) (reg : Regular G (2^(j+2)))
    (hg : Gap G ℝ (2^(j+2) * gap (2^(j+2))))
    (base : TraceBase X V) (sm : regularity base) (o : V)
    (x : V → X) (hn : ∀ v, ‖x v‖ ≤ 1) (hx : ∑ v, x v = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (z : X) (a : V → (X → ℝ) → ℝ), E z ∧
      (∀ v, Root E (j+1) (z + p.side v • ((1 + load (2^(j+2)) + η)⁻¹ • x v)) (a v)) ∧
      ∀ f, ∑ v, p.side v * a v f = 0 := by
  let r : ℝ := 2^(j+2)
  have hp : 0 < gap r := degreeGap (depth := j+2) (by omega)
  have pos : 0 < r := by unfold r; positivity
  obtain ⟨J, div, cap⟩ := flow G base sm o (mul_pos pos hp)
    (div_pos (half_pos hη) pos) hg x hx hn
  have hr : 0 < load r := div_pos factor_pos hp
  let B := (load r + η) / r
  have hb : 0 < B := by unfold B; positivity
  have eq : 1 + load r + η = 1 + r * B := by unfold B; rw [mul_div_cancel₀ _ pos.ne',add_assoc]
  refine translateFans d dom p reg hb eq J ?_ x hn div
  intro i
  refine (cap i).trans_lt ?_
  rw [mul_comm r (gap r), ← div_div,← add_div]
  exact div_lt_div_of_pos_right (by change load r + η/2 < load r + η; linarith) pos

theorem supply (d : ConeData C E) (dom : CommonDominant C) (M : MSS (j+2))
    (color : ∀ i, Coloring (M.graph i))
    (base : ∀ i, TraceBase X (Fin (M.order i))) (sm : ∀ i, regularity (base i)) :
    Supply j E (1+load (2^(j+2))) := by
  intro m N
  obtain ⟨i, hi⟩ := M.unbounded (N + m)
  refine ⟨M.order i - m, Nat.lt_sub_iff_add_lt.mpr hi, ?_⟩
  intro U _ size x hn hx η hη
  letI := M.finite
  let e : Fin (M.order i) ≃ U :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, size, Nat.sub_add_cancel (by omega)])
  let o : Fin (M.order i) := ⟨0, by omega⟩
  obtain ⟨z, a, hz, ha, hc⟩ := localTranslation d dom (color i) (M.regular i) (M.scalar i) (base i) (sm i) o
    (x ∘ e) (fun v => hn (e v)) ((e.sum_comp x).trans hx) hη
  refine ⟨z, (color i).side ∘ e.symm, a ∘ e.symm, hz,
    fun v => (color i).unit (e.symm v), ?_, fun v => ?_, fun f => ?_⟩
  · exact (e.symm.sum_comp (color i).side).trans (totalSide (color i) (M.regular i))
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ha (e.symm v)
  · exact (e.symm.sum_comp (fun v => (color i).side v * a v f)).trans (hc f)



variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem linearBound (M : MSS (j+2)) (color : ∀ i, Coloring (M.graph i))
    (T : ∀ i, TraceBase (selfAdjoint A) (Fin (M.order i))) (sm : ∀ i, regularity (T i))
    {v : selfAdjoint A → ℝ} {ε B : ℝ} (hd : Defect contractive v ε)
    (he : 0 ≤ ε) (hb : ∀ x, contractive x → |v x| ≤ B) :
    ∃ φ : selfAdjoint A →ₗ[ℝ] ℝ, Continuous φ ∧ ∀ x, contractive x →
      |v x - φ x| ≤ ((4*j+5)*(1+load (2^(j+2)))+1)*ε := by
  have h : 0 < load (2^(j+2)) := div_pos factor_pos (degreeGap (by omega))
  exact signedApprox (by linarith) positiveData positiveGenerating
    (supply positiveData nonunitalDominant M color T sm) hd he hb

end ConeStability.Dyadic
