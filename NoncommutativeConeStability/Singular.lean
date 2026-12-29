import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Tactic.Linarith

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace ConeStability.Singular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

def Positive (T : Op H) : Prop := ∀ x, 0 ≤ ⟪x, T x⟫.re

def Symmetric (T : Op H) : Prop := ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫

def Effect (T : Op H) : Prop := Symmetric T ∧ Positive T ∧ Positive (1 - T)

def Ball (T : Op H) : Prop := Symmetric T ∧ ‖T‖ ≤ 1

def State (f : Op H →ₗ[ℝ] ℝ) : Prop :=
  f 1 = 1 ∧ ∀ T, Positive T → 0 ≤ f T

def ray (x : H) : Op H := (innerSL ℂ x).smulRight x

def cut (e : ℕ → H) (n : ℕ) : Op H := ∑ i ∈ Finset.range n, ray (e i)

/-- Countable additivity on the coordinate resolution of the identity. -/
def Normal (e : ℕ → H) (f : Op H →ₗ[ℝ] ℝ) : Prop :=
  HasSum (fun i => f (ray (e i))) 1

def diagonal (e : ℕ → H) (T : Op H) (n : ℕ) : ℝ := ⟪e n, T (e n)⟫.re

theorem diagonal_bound {e : ℕ → H} (he : Orthonormal ℂ e) (T : Op H) (n : ℕ) :
    |diagonal e T n| ≤ ‖T‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  simpa [he.1 n] using T.le_opNorm (e n)

def tailU : Ultrafilter ℕ := Ultrafilter.of atTop

theorem limit_exists {e : ℕ → H} (he : Orthonormal ℂ e) (T : Op H) :
    ∃ a : ℝ, Tendsto (diagonal e T) (tailU : Filter ℕ) (𝓝 a) := by
  have h : Set.Icc (-‖T‖) ‖T‖ ∈ tailU.map (diagonal e T) := by
    change Set.Icc (-‖T‖) ‖T‖ ∈ (↑(tailU.map (diagonal e T)) : Filter ℝ)
    rw [Ultrafilter.coe_map, Filter.mem_map]
    exact Eventually.of_forall fun n => abs_le.mp (diagonal_bound he T n)
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  rw [Ultrafilter.coe_map] at ha
  exact ⟨a, ha⟩

variable {e : ℕ → H}

def omega (he : Orthonormal ℂ e) : Op H →ₗ[ℝ] ℝ where
  toFun T := (limit_exists he T).choose
  map_add' T S := by
    apply tendsto_nhds_unique (limit_exists he (T + S)).choose_spec
    apply ((limit_exists he T).choose_spec.add (limit_exists he S).choose_spec).congr'
    exact Eventually.of_forall fun n => by simp [diagonal, inner_add_right]
  map_smul' r T := by
    apply tendsto_nhds_unique (limit_exists he (r • T)).choose_spec
    apply ((limit_exists he T).choose_spec.const_mul r).congr'
    exact Eventually.of_forall fun n => by simp [diagonal, ← Complex.coe_smul, inner_smul_right]

theorem omega_limit (he : Orthonormal ℂ e) (T : Op H) :
    Tendsto (diagonal e T) (tailU : Filter ℕ) (𝓝 (omega he T)) :=
  (limit_exists he T).choose_spec

theorem omega_state (he : Orthonormal ℂ e) : State (omega he) := by
  constructor
  · apply tendsto_nhds_unique (omega_limit he 1)
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by simp [diagonal, orthonormal_iff_ite.mp he]
  · exact fun T h => ge_of_tendsto (omega_limit he T) (Eventually.of_forall fun n => h (e n))

theorem cut_apply (e : ℕ → H) (n : ℕ) (x : H) :
    cut e n x = ∑ i ∈ Finset.range n, ⟪e i, x⟫ • e i := by
  simp [cut, ContinuousLinearMap.sum_apply, ray]

theorem cut_basis (he : Orthonormal ℂ e) (n j : ℕ) :
    cut e n (e j) = if j < n then e j else 0 := by
  simp [cut_apply, orthonormal_iff_ite.mp he, ite_smul]

theorem cut_symmetric (e : ℕ → H) (n : ℕ) : Symmetric (cut e n) := by
  intro x y
  simp only [cut_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem cut_square (he : Orthonormal ℂ e) (n : ℕ) (x : H) :
    cut e n (cut e n x) = cut e n x := by
  rw [cut_apply e n x, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, cut_basis he, if_pos (Finset.mem_range.mp hi)]

theorem omega_cut (he : Orthonormal ℂ e) (n : ℕ) : omega he (cut e n) = 0 := by
  apply tendsto_nhds_unique (omega_limit he _)
  apply tendsto_const_nhds.congr'
  filter_upwards [(Ultrafilter.of_le (atTop : Filter ℕ)) (eventually_ge_atTop n)] with j hj
  simp [diagonal, cut_basis he, not_lt.mpr hj]

theorem cut_inner (he : Orthonormal ℂ e) (n : ℕ) (x : H) :
    ⟪x, cut e n x⟫.re = ‖cut e n x‖ ^ 2 := by
  have h := cut_symmetric e n x (cut e n x)
  rw [cut_square he] at h
  rw [← h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem cut_effect (he : Orthonormal ℂ e) (n : ℕ) : Effect (cut e n) := by
  refine ⟨cut_symmetric _ _, fun x => (cut_inner he n x).symm ▸ sq_nonneg _, ?_⟩
  intro x
  have h := sq_nonneg ‖x - cut e n x‖
  rw [norm_sub_sq (𝕜 := ℂ)] at h
  change 0 ≤ ‖x‖ ^ 2 - 2 * ⟪x, cut e n x⟫.re + ‖cut e n x‖ ^ 2 at h
  change 0 ≤ ⟪x, x - cut e n x⟫.re
  rw [inner_sub_right, Complex.sub_re]
  have hs : ⟪x, x⟫.re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  linarith [cut_inner he n x]

def reflection (e : ℕ → H) (n : ℕ) : Op H := cut e n + cut e n - 1

theorem reflection_ball (he : Orthonormal ℂ e) (n : ℕ) : Ball (reflection e n) := by
  constructor
  · intro x y
    simp [reflection, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      cut_symmetric e n x y]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖cut e n x + cut e n x - x‖ ≤ 1 * ‖x‖
    rw [one_mul, norm_sub_rev]
    have h := norm_sub_sq (𝕜 := ℂ) x (cut e n x + cut e n x)
    rw [inner_add_right, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), two_smul] at h
    change ‖x - (cut e n x + cut e n x)‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * (⟪x, cut e n x⟫ + ⟪x, cut e n x⟫).re + (2 * ‖cut e n x‖) ^ 2 at h
    rw [Complex.add_re, cut_inner he] at h
    nlinarith [norm_nonneg x]

theorem state_effect {f : Op H →ₗ[ℝ] ℝ} (hf : State f) {T : Op H} (h : Effect T) :
    f T ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hf.2 _ h.2.1, ?_⟩
  have hu := hf.2 _ h.2.2
  rw [map_sub, hf.1] at hu
  exact sub_nonneg.mp hu

theorem state_ball {f : Op H →ₗ[ℝ] ℝ} (hf : State f) {T : Op H} (h : Ball T) :
    |f T| ≤ 1 := by
  have hb (x : H) : |⟪x, T x⟫.re| ≤ ⟪x, x⟫.re := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have hs : ⟪x, x⟫.re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hs, sq]
    exact mul_le_mul_of_nonneg_left ((T.le_opNorm x).trans
      (by simpa using mul_le_mul_of_nonneg_right h.2 (norm_nonneg x))) (norm_nonneg _)
  have hp : Positive (1 + T) := by
    intro x
    change 0 ≤ ⟪x, x + T x⟫.re
    rw [inner_add_right, Complex.add_re]
    linarith [(abs_le.mp (hb x)).1]
  have hm : Positive (1 - T) := by
    intro x
    change 0 ≤ ⟪x, x - T x⟫.re
    rw [inner_sub_right, Complex.sub_re]
    exact sub_nonneg.mpr (abs_le.mp (hb x)).2
  have h₁ := hf.2 _ hp
  have h₂ := hf.2 _ hm
  rw [map_add, hf.1] at h₁
  rw [map_sub, hf.1] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def gap (S : Op H → Prop) (f g : Op H →ₗ[ℝ] ℝ) : ℝ :=
  sSup ((fun T => |f T - g T|) '' {T | S T})

theorem gap_eq {S : Op H → Prop} {f g : Op H →ₗ[ℝ] ℝ} {c : ℝ}
    (hu : ∀ T, S T → |f T - g T| ≤ c) (T : ℕ → Op H)
    (hT : ∀ n, S (T n)) (hl : Tendsto (fun n => g (T n) - f (T n)) atTop (𝓝 c)) :
    gap S f g = c := by
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨A, hA, rfl⟩
      exact hu A hA
    · intro b hb
      apply le_of_tendsto hl
      apply Eventually.of_forall
      intro n
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm]
      exact hb ⟨T n, hT n, rfl⟩
  · exact ⟨_, T 0, hT 0, rfl⟩

theorem normal_cut {g : Op H →ₗ[ℝ] ℝ} (hn : Normal e g) :
    Tendsto (fun n => g (cut e n)) atTop (𝓝 1) := by
  simpa [cut, map_sum] using hn.tendsto_sum_nat

theorem effect_distance (he : Orthonormal ℂ e) {g : Op H →ₗ[ℝ] ℝ}
    (hg : State g) (hn : Normal e g) : gap Effect (omega he) g = 1 := by
  refine gap_eq ?_ (cut e) (cut_effect he) ?_
  · intro T hT
    obtain ⟨a,b⟩ := state_effect (omega_state he) hT
    obtain ⟨c,d⟩ := state_effect hg hT
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simpa [omega_cut he] using normal_cut hn

theorem ball_distance (he : Orthonormal ℂ e) {g : Op H →ₗ[ℝ] ℝ}
    (hg : State g) (hn : Normal e g) : gap Ball (omega he) g = 2 := by
  refine gap_eq ?_ (reflection e) (reflection_ball he) ?_
  · intro T hT
    obtain ⟨a,b⟩ := abs_le.mp (state_ball (omega_state he) hT)
    obtain ⟨c,d⟩ := abs_le.mp (state_ball hg hT)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hl := (normal_cut hn).add (normal_cut hn)
    norm_num [reflection, map_sub, map_add, omega_cut he, (omega_state he).1, hg.1] at hl ⊢
    simpa using hl

theorem omega_not_normal (he : Orthonormal ℂ e) : ¬ Normal e (omega he) := by
  intro h
  have hl := normal_cut h
  simp only [omega_cut he] at hl
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hl)

theorem zero_defect (he : Orthonormal ℂ e) (A B : Op H) :
    |omega he (A + B) - omega he A - omega he B| = 0 := by
  simp

/-- Compactness is expressed by relative compactness of the image of the unit ball. -/
theorem omega_compact (he : Orthonormal ℂ e) (T : Op H)
    (hc : IsCompact (closure (T '' Metric.closedBall 0 1))) : omega he T = 0 := by
  have hm : closure (T '' Metric.closedBall 0 1) ∈ tailU.map (fun n => T (e n)) := by
    change _ ∈ (↑(tailU.map (fun n => T (e n))) : Filter H)
    rw [Ultrafilter.coe_map, Filter.mem_map]
    exact Eventually.of_forall fun n => subset_closure
      ⟨e n, by simp [Metric.mem_closedBall, he.1 n], rfl⟩
  obtain ⟨x, _, hx⟩ := hc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hx
  have ht : Tendsto (fun n => T (e n)) (tailU : Filter ℕ) (𝓝 x) := hx
  have h₁ : Tendsto (fun n => ‖T (e n) - x‖) (tailU : Filter ℕ) (𝓝 0) := by
    simpa using (ht.sub_const x).norm
  have h₂ : Tendsto (fun n => ‖⟪e n, x⟫‖) (tailU : Filter ℕ) (𝓝 0) := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
    simpa [Real.sqrt_sq (norm_nonneg _)] using
      (he.inner_products_summable x).tendsto_atTop_zero.sqrt
  have hl := (omega_limit he T).abs
  have hu : |omega he T| ≤ 0 + (0 : ℝ) := by
    apply le_of_tendsto_of_tendsto hl (h₁.add h₂)
    apply Eventually.of_forall
    intro n
    refine (Complex.abs_re_le_norm _).trans ?_
    calc
      ‖⟪e n, T (e n)⟫‖ = ‖⟪e n, T (e n) - x⟫ + ⟪e n, x⟫‖ := by
        rw [inner_sub_right, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        (by simpa [he.1 n] using norm_inner_le_norm (𝕜 := ℂ) (e n) (T (e n) - x)) le_rfl)
  simpa using hu

/-- Real trace pairing, tested on every operator. -/
def TracePairing (e : ℕ → H) (D : Op H) (g : Op H →ₗ[ℝ] ℝ) : Prop :=
  ∀ T : Op H, HasSum (fun i => ⟪e i, D (T (e i))⟫.re) (g T)

theorem normal_of_trace (he : Orthonormal ℂ e) {D : Op H} {g : Op H →ₗ[ℝ] ℝ}
    (hg : State g) (ht : TracePairing e D g) : Normal e g := by
  have hu := ht 1
  rw [hg.1] at hu
  apply hu.congr_fun
  intro i
  apply (ht (ray (e i))).unique
  apply (hasSum_ite_eq i _).congr_fun
  intro j
  by_cases h : j = i
  · subst j
    simp [ray, orthonormal_iff_ite.mp he]
  · simp [ray, orthonormal_iff_ite.mp he, h, Ne.symm h]

theorem trace_distances (he : Orthonormal ℂ e) {D : Op H} {g : Op H →ₗ[ℝ] ℝ}
    (hg : State g) (ht : TracePairing e D g) :
    gap Effect (omega he) g = 1 ∧ gap Ball (omega he) g = 2 :=
  ⟨effect_distance he hg (normal_of_trace he hg ht),
   ball_distance he hg (normal_of_trace he hg ht)⟩

def vector (x : H) : Op H →ₗ[ℝ] ℝ where
  toFun T := ⟪x, T x⟫.re
  map_add' A B := by simp [inner_add_right]
  map_smul' r A := by simp [← Complex.coe_smul, inner_smul_right]

theorem coordinate_state (he : Orthonormal ℂ e) (n : ℕ) :
    State (vector (e n)) ∧ Normal e (vector (e n)) := by
  refine ⟨⟨by simp [vector, orthonormal_iff_ite.mp he], fun T h => h (e n)⟩, ?_⟩
  apply (hasSum_ite_eq n (1 : ℝ)).congr_fun
  intro j
  by_cases h : j = n
  · subst j
    simp [vector, ray, orthonormal_iff_ite.mp he]
  · simp [vector, ray, orthonormal_iff_ite.mp he, h]

theorem countable_basis [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hi : ¬ FiniteDimensional ℂ H) :
    ∃ b : ℕ → H, Orthonormal ℂ b ∧
      (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤ := by
  classical
  obtain ⟨s, _, hs, hm⟩ := exists_maximal_orthonormal (orthonormal_empty ℂ H)
  rw [maximal_orthonormal_iff_orthogonalComplement_eq_bot hs] at hm
  have hd : (Submodule.span ℂ s).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hm, Submodule.bot_orthogonal_eq_top]
  haveI : Infinite s := by
    constructor
    intro hf
    haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_coe_iff.mp hf)
    have ht : Submodule.span ℂ s = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal (Submodule.span ℂ s), hm, Submodule.bot_orthogonal_eq_top]
    apply hi
    apply FiniteDimensional.of_surjective (Submodule.span ℂ s).subtype
    exact fun x => ⟨⟨x, by rw [ht]; trivial⟩, rfl⟩
  haveI : DiscreteTopology s := by
    apply singletons_open_iff_discrete.mp
    intro x
    have heq : ({x} : Set s) = {y : s | ⟪(y : H), (x : H)⟫ ≠ 0} := by
      ext y
      simp [orthonormal_iff_ite.mp hs]
    rw [heq]
    exact isOpen_ne_fun (continuous_subtype_val.inner continuous_const) continuous_const
  haveI := UniformSpace.secondCountable_of_separable H
  haveI : Countable s := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  letI := (nonempty_denumerable s).some
  let u := (Denumerable.eqv s).symm
  refine ⟨_, hs.comp u u.injective, ?_⟩
  rw [Function.Surjective.range_comp u.surjective, Subtype.range_coe]
  exact hd

theorem singular_counterexample [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hi : ¬ FiniteDimensional ℂ H) :
    ∃ (b : ℕ → H) (f : Op H →ₗ[ℝ] ℝ), Orthonormal ℂ b ∧
      (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤ ∧
      State f ∧ ¬ Normal b f ∧
      (∀ T : Op H, IsCompact (closure (T '' Metric.closedBall 0 1)) → f T = 0) ∧
      (∀ A B, |f (A + B) - f A - f B| = 0) ∧
      ∀ g, State g → Normal b g → gap Effect f g = 1 ∧ gap Ball f g = 2 := by
  obtain ⟨b, hb, hd⟩ := countable_basis hi
  exact ⟨b, omega hb, hb, hd, omega_state hb, omega_not_normal hb,
    omega_compact hb, zero_defect hb,
    fun _ hg hn => ⟨effect_distance hb hg hn, ball_distance hb hg hn⟩⟩

theorem cut_converges (he : Orthonormal ℂ e)
    (hd : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤) (x : H) :
    Tendsto (fun n => cut e n x) atTop (𝓝 x) := by
  have hs (y : H) (hy : y ∈ Submodule.span ℂ (Set.range e)) :
      ∀ᶠ n in atTop, cut e n y = y := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      filter_upwards [eventually_gt_atTop i] with n hn
      exact (cut_basis he _ _).trans (if_pos hn)
    | zero => exact Eventually.of_forall fun n => map_zero _
    | add y z _ _ hy hz =>
      filter_upwards [hy,hz] with n hn hm
      rw [map_add,hn,hm]
    | smul a y _ hy =>
      filter_upwards [hy] with n hn
      rw [map_smul,hn]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hx : x ∈ closure (↑(Submodule.span ℂ (Set.range e)) : Set H) := by
    rw [← Submodule.topologicalClosure_coe, hd]
    trivial
  obtain ⟨y,hy,hyx⟩ := Metric.mem_closure_iff.mp hx ε hε
  filter_upwards [hs y hy] with n hn
  rw [dist_eq_norm,norm_sub_rev]
  rw [dist_eq_norm] at hyx
  have h : ‖x-y - cut e n (x-y)‖ ≤ ‖x-y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq (𝕜 := ℂ)]
    change ‖x-y‖^2 - 2 * ⟪x-y, cut e n (x-y)⟫.re + _ ≤ _
    rw [cut_inner he]
    linarith [sq_nonneg ‖cut e n (x-y)‖]
  rw [map_sub,hn,sub_sub_sub_cancel_right] at h
  exact h.trans_lt hyx


/-- The diagonal expansion of the real part of an inner product. -/
theorem expand_inner (he : Orthonormal ℂ e)
    (hd : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (x y : H) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, (⟪e i, y⟫ * ⟪x, e i⟫).re)
      atTop (𝓝 ⟪x,y⟫.re) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (cut_converges he hd y))
  simpa only [Function.comp_def, cut_apply, inner_sum, inner_smul_right, Complex.re_sum] using h

theorem rows_summable (he : Orthonormal ℂ e) (x : ℕ → H)
    (hs : Summable (fun j => ‖x j‖^2)) :
    Summable (fun p : ℕ × ℕ => ‖⟪e p.2, x p.1⟫‖^2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun j => he.inner_products_summable (x j), ?_⟩
  apply Summable.of_nonneg_of_le (fun j => tsum_nonneg fun i => sq_nonneg _) _ hs
  intro j
  exact tsum_le_of_sum_le' (sq_nonneg _) fun s => he.sum_inner_products_le (s := s) (x j)

def kernel (e : ℕ → H) (R T : Op H) (j i : ℕ) : ℝ :=
  (⟪e i, R (e j)⟫ * ⟪R (e j), T (e i)⟫).re

variable [CompleteSpace H]

theorem kernel_summable (he : Orthonormal ℂ e) (R T : Op H)
    (hs : Summable (fun j => ‖R (e j)‖^2)) :
    Summable (Function.uncurry (kernel e R T)) := by
  let A := ContinuousLinearMap.adjoint T
  have ha : Summable (fun j => ‖A (R (e j))‖^2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hs.mul_left (‖A‖^2))
    intro j
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _
  apply Summable.of_norm_bounded _ ((rows_summable he _ hs).add (rows_summable he _ ha))
  rintro ⟨j,i⟩
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  change ‖⟪e i, R (e j)⟫ * ⟪R (e j), T (e i)⟫‖ ≤
    ‖⟪e i, R (e j)⟫‖ ^ 2 + ‖⟪e i, A (R (e j))⟫‖ ^ 2
  rw [norm_mul, ← ContinuousLinearMap.adjoint_inner_left T, norm_inner_symm (e i) (A _)]
  change ‖⟪e i, R (e j)⟫‖ * ‖⟪A (R (e j)), e i⟫‖ ≤ _
  nlinarith [sq_nonneg (‖⟪e i, R (e j)⟫‖ - ‖⟪A (R (e j)), e i⟫‖)]

theorem trace_cyclic (he : Orthonormal ℂ e)
    (hd : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (R T : Op H) (hr : Symmetric R)
    (hs : Summable (fun j => ‖R (e j)‖^2)) :
    HasSum (fun i => ⟪e i, R (R (T (e i)))⟫.re)
      (∑' j, ⟪R (e j), T (R (e j))⟫.re) := by
  have hk := kernel_summable he R T hs
  have hrow (j : ℕ) : ∑' i, kernel e R T j i = ⟪R (e j), T (R (e j))⟫.re := by
    apply (hk.prod_factor j).hasSum_iff.mp
    apply (hk.prod_factor j).hasSum_iff_tendsto_nat.mpr
    simpa only [Function.uncurry, kernel, ContinuousLinearMap.adjoint_inner_left] using
      expand_inner he hd (ContinuousLinearMap.adjoint T (R (e j))) (R (e j))
  have hcol (i : ℕ) : ∑' j, kernel e R T j i = ⟪e i, R (R (T (e i)))⟫.re := by
    apply (hk.prod_symm.prod_factor i).hasSum_iff.mp
    apply (hk.prod_symm.prod_factor i).hasSum_iff_tendsto_nat.mpr
    have h := expand_inner he hd (R (e i)) (R (T (e i)))
    apply Tendsto.congr' _ (by rw [← hr]; exact h)
    apply Eventually.of_forall
    intro n
    refine Finset.sum_congr rfl fun j _ => ?_
    change (⟪e j, R (T (e i))⟫ * ⟪R (e i), e j⟫).re = kernel e R T j i
    unfold kernel
    rw [hr (e i), hr (e j), mul_comm]
  have hc : HasSum (fun i => ∑' j, kernel e R T j i) (∑' j, ∑' i, kernel e R T j i) :=
    hk.prod_symm.prod.hasSum_iff.mpr hk.tsum_comm
  simpa only [hcol, hrow] using hc

/-- Positive operators of trace one, using the defining diagonal series. -/
def Density (e : ℕ → H) (D : Op H) : Prop :=
  D.IsPositive ∧ HasSum (diagonal e D) 1

theorem density_trace (he : Orthonormal ℂ e)
    (hd : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    {D : Op H} (hD : Density e D) (T : Op H) :
    Summable (fun i => ⟪e i, D (T (e i))⟫.re) ∧
      (Positive T → 0 ≤ ∑' i, ⟪e i, D (T (e i))⟫.re) := by
  obtain ⟨hp,hu⟩ := hD
  obtain ⟨R,hs,_,hR⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_spectrumRestricts
    hp.1 hp.spectrumRestricts
  have hr : Symmetric R := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs
  have hsq : ∀ x : H, D x = R (R x) := by
    intro x
    rw [← hR,sq]
    rfl
  have hn : HasSum (fun i => ‖R (e i)‖ ^ 2) 1 := by
    apply hu.congr_fun
    intro i
    unfold diagonal
    rw [hsq, ← hr]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have hc := trace_cyclic he hd R T hr hn.summable
  simp only [hsq]
  refine ⟨hc.summable, fun ht => ?_⟩
  rw [hc.tsum_eq]
  exact tsum_nonneg fun j => ht (R (e j))

def densityMap (he : Orthonormal ℂ e)
    (hd : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    {D : Op H} (hD : Density e D) : Op H →ₗ[ℝ] ℝ where
  toFun T := ∑' i, ⟪e i, D (T (e i))⟫.re
  map_add' A B := by
    rw [← (density_trace he hd hD A).1.tsum_add (density_trace he hd hD B).1]
    simp [inner_add_right]
  map_smul' r A := by
    simp [← Complex.coe_smul, inner_smul_right, tsum_mul_left]

theorem density_state (he : Orthonormal ℂ e)
    (hd : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    {D : Op H} (hD : Density e D) :
    State (densityMap he hd hD) ∧ TracePairing e D (densityMap he hd hD) := by
  exact ⟨⟨hD.2.tsum_eq, fun T => (density_trace he hd hD T).2⟩,
    fun T => (density_trace he hd hD T).1.hasSum⟩

theorem density_distances (he : Orthonormal ℂ e)
    (hd : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    {D : Op H} (hD : Density e D) :
    gap Effect (omega he) (densityMap he hd hD) = 1 ∧
    gap Ball (omega he) (densityMap he hd hD) = 2 :=
  trace_distances he (density_state he hd hD).1 (density_state he hd hD).2

/-- A single singular state is maximally distant from every density operator. -/
theorem density_counterexample [TopologicalSpace.SeparableSpace H]
    (hi : ¬ FiniteDimensional ℂ H) :
    ∃ (b : ℕ → H) (f : Op H →ₗ[ℝ] ℝ), Orthonormal ℂ b ∧
      (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤ ∧
      State f ∧ ¬ Normal b f ∧
      (∀ T : Op H, IsCompact (closure (T '' Metric.closedBall 0 1)) → f T = 0) ∧
      (∀ A B, |f (A + B) - f A - f B| = 0) ∧
      ∀ D : Op H, Density b D →
        ∃ g, TracePairing b D g ∧ State g ∧ Normal b g ∧
          gap Effect f g = 1 ∧ gap Ball f g = 2 := by
  obtain ⟨b, hb, hd⟩ := countable_basis hi
  refine ⟨b, omega hb, hb, hd, omega_state hb, omega_not_normal hb,
    omega_compact hb, zero_defect hb, ?_⟩
  intro D hD
  obtain ⟨hg, ht⟩ := density_state hb hd hD
  exact ⟨_, ht, hg, normal_of_trace hb hg ht, density_distances hb hd hD⟩

end ConeStability.Singular
