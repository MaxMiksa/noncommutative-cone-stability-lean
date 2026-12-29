import Mathlib.Analysis.Matrix
import NoncommutativeConeStability.Effects
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases

noncomputable section
namespace ConeStability.Projections
open Matrix
open scoped Matrix

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def Projection (A : M) : Prop := A.IsHermitian ∧ A * A = A

theorem scalar_cases {a : ℂ} (h : a * a = a) : a = 0 ∨ a = 1 := by
  have hp : a * (a - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  simpa [sub_eq_zero] using mul_eq_zero.mp hp

theorem trichotomy {A : M} (h : Projection A) :
    A = 0 ∨ A = 1 ∨ A 0 0 + A 1 1 = 1 := by
  have h01 := congrArg (fun T : M => T 0 1) h.2
  have h10 := congrArg (fun T : M => T 1 0) h.2
  have h00 := congrArg (fun T : M => T 0 0) h.2
  have h11 := congrArg (fun T : M => T 1 1) h.2
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h00 h11
  by_cases ht : A 0 0 + A 1 1 = 1
  · exact Or.inr (Or.inr ht)
  have f : A 0 0 + A 1 1 - 1 ≠ 0 := sub_ne_zero.mpr ht
  have u : A 0 1 = 0 := (mul_eq_zero.mp (show (A 0 0 + A 1 1 - 1) * A 0 1 = 0 by
    linear_combination h01)).resolve_left f
  have v : A 1 0 = 0 := (mul_eq_zero.mp (show (A 0 0 + A 1 1 - 1) * A 1 0 = 0 by
    linear_combination h10)).resolve_left f
  rw [u, zero_mul, add_zero] at h00
  rw [v, zero_mul, zero_add] at h11
  rcases scalar_cases h00 with a|a <;>
    rcases scalar_cases h11 with b|b
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,b,u,v]
  · simp [a,b] at ht
  · simp [a,b] at ht
  · right; left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,b,u,v,Matrix.one_apply]

def bit (x y z : ℝ) : ℝ :=
  if x > 0 ∨ (x = 0 ∧ (y > 0 ∨ (y = 0 ∧ z > 0))) then 1 else 0

theorem bit_pair {x y z : ℝ} (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    bit x y z + bit (-x) (-y) (-z) = 1 := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp [bit, hx, hx.ne, not_lt.mpr hx.le]
  · subst x
    rcases lt_trichotomy y 0 with hy|hy|hy
    · simp [bit, hy, hy.ne, not_lt.mpr hy.le]
    · subst y
      simp at h
      rcases lt_or_gt_of_ne h with hz|hz <;> simp [bit, hz, not_lt.mpr hz.le]
    · simp [bit, hy, hy.ne', not_lt.mpr hy.le]
  · simp [bit, hx, hx.ne', not_lt.mpr hx.le]

def mu (A : M) : ℝ := bit (2 * (A 0 0).re - 1) (A 0 1).re (A 0 1).im

theorem binary (A : M) : mu A = 0 ∨ mu A = 1 := by
  unfold mu bit
  split <;> simp

@[simp] theorem mu_zero : mu 0 = 0 := by norm_num [mu, bit]
@[simp] theorem mu_one : mu 1 = 1 := by norm_num [mu, bit, Matrix.one_apply]

theorem nonzero_axis {A : M} (h : Projection A) :
    2 * (A 0 0).re - 1 ≠ 0 ∨ (A 0 1).re ≠ 0 ∨ (A 0 1).im ≠ 0 := by
  by_contra! h0
  have u : A 0 1 = 0 := Complex.ext h0.2.1 h0.2.2
  have a := congrArg (fun T : M => T 0 0) h.2
  simp [Matrix.mul_apply, Fin.sum_univ_two, u] at a
  rcases scalar_cases a with b|b <;> norm_num [b] at h0

theorem mu_pair {A : M} (h : Projection A) : mu A + mu (1-A) = 1 := by
  have hx : 2 * ((1 - A : M) 0 0).re - 1 = -(2 * (A 0 0).re - 1) := by
    simp
    ring
  unfold mu
  rw [hx]
  simpa [Matrix.one_apply] using bit_pair (nonzero_axis h)


def rankValue (A : M) : ℝ := (A 0 0 + A 1 1).re

theorem rank_cases {A : M} (ha : Projection A) (hne : A ≠ 0) :
    1 ≤ rankValue A ∧ (rankValue A ≤ 1 ∨ A = 1) := by
  rcases trichotomy ha with h|h|h
  · contradiction
  · subst A
    norm_num [rankValue]
  · unfold rankValue
    rw [h]
    simp

theorem sum_identity {A B : M} (ha : Projection A) (hb : Projection B)
    (hs : Projection (A+B)) (a : A ≠ 0) (b : B ≠ 0) : A+B = 1 := by
  have h : 2 ≤ rankValue (A+B) := by
    have hadd : rankValue (A+B) = rankValue A + rankValue B := by
      simp [rankValue]
      ring
    linarith [(rank_cases ha a).1, (rank_cases hb b).1]
  have hn : A+B ≠ 0 := by
    intro he
    rw [he] at h
    norm_num [rankValue] at h
  exact (rank_cases hs hn).2.resolve_left (by linarith)

theorem zero_defect : Effects.Defect Projection mu 0 := by
  intro A B ha hb hs
  by_cases a : A = 0
  · simp [a]
  by_cases b : B = 0
  · simp [b]
  have h := sum_identity ha hb hs a b
  have h' : 1 - A = B := by rw [← h, add_sub_cancel_left]
  have hp := mu_pair ha
  rw [h'] at hp
  rw [h, mu_one, show 1 - mu A - mu B = 0 by linarith, abs_zero]

theorem orthogonal_add {A B : M} (ha : Projection A) (hb : Projection B)
    (h : A*B = 0) : mu (A+B) = mu A + mu B := by
  have h' : B*A = 0 := by
    simpa [ha.1.eq, hb.1.eq] using congrArg Matrix.conjTranspose h
  have hs : Projection (A+B) := by
    refine ⟨ha.1.add hb.1, ?_⟩
    simp [add_mul, mul_add, ha.2, hb.2, h, h']
  have hm := zero_defect A B ha hb hs
  linarith [(abs_le.mp hm).1, (abs_le.mp hm).2]


def north : M := !![1,0;0,0]
def south : M := !![0,0;0,1]
def east : M := !![4/5,2/5;2/5,1/5]
def west : M := !![4/5,-2/5;-2/5,1/5]

theorem witnesses : Projection north ∧ Projection south ∧ Projection east ∧ Projection west := by
  unfold Projection Matrix.IsHermitian
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [north,south,east,west,Matrix.mul_apply,Fin.sum_univ_two]

theorem values : mu north = 1 ∧ mu south = 0 ∧ mu east = 1 ∧ mu west = 1 := by
  norm_num [mu,bit,north,south,east,west,Complex.div_re,Complex.normSq_apply]

theorem circuit :
    (5 : ℝ) • (east + west) = (8 : ℝ) • north + (2 : ℝ) • south := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [north,south,east,west,Matrix.smul_apply,Complex.real_smul]

theorem uniform_gap (f : M →ₗ[ℝ] ℝ) {r : ℝ}
    (hr : ∀ A, Projection A → |mu A - f A| ≤ r) : 1/10 ≤ r := by
  obtain ⟨a,b,c,d⟩ := witnesses
  obtain ⟨ha,hb,hc,hd⟩ := values
  have h := congrArg f circuit
  rw [map_smul, map_add, map_add, map_smul, map_smul] at h
  simp only [smul_eq_mul] at h
  linarith [(abs_le.mp (hr _ a)).1, (abs_le.mp (hr _ b)).1,
    (abs_le.mp (hr _ c)).2, (abs_le.mp (hr _ d)).2]

theorem no_projection_bound (C : ℝ) : ¬ Effects.ProjectionBound Projection C := by
  intro h
  have hb : ∃ r, ∀ A, Projection A → |mu A| ≤ r := by
    refine ⟨1, fun A _ => ?_⟩
    rcases binary A with a|a <;> simp [a]
  obtain ⟨f,hf⟩ := h mu 0 le_rfl mu_zero hb zero_defect
  have hu := uniform_gap f hf
  norm_num at hu

def pairing (D : M) : M →ₗ[ℝ] ℝ where
  toFun A := (Matrix.trace (D * A)).re
  map_add' A B := by simp [mul_add]
  map_smul' r A := by simp [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]

open Filter Topology

def tilt (t : ℝ) : M :=
  !![Complex.ofReal (t^2/(1+t^2)), Complex.ofReal (t/(1+t^2)); Complex.ofReal (t/(1+t^2)), Complex.ofReal (1/(1+t^2))]

theorem tilt_projection (t : ℝ) : Projection (tilt t) := by
  have h : (1 : ℂ) + (t : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 1 + t^2 ≠ 0 by nlinarith [sq_nonneg t])
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tilt]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tilt,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring_nf
    simp

theorem tilt_value {t : ℝ} (h : t ∈ Set.Ioo 0 1) : mu (tilt t) = 0 := by
  have hx : 2 * (t^2/(1+t^2)) - 1 < 0 := by
    have hp : 0 < 1 + t^2 := by positivity
    rw [sub_neg, ← mul_div_assoc, div_lt_iff₀ hp]
    nlinarith [h.1,h.2]
  have hl : 2 * ((tilt t) 0 0).re - 1 < 0 := hx
  unfold mu bit
  rw [if_neg (by rintro (h'|⟨h',_⟩) <;> linarith)]

theorem tilt_limit : Continuous tilt := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tilt] <;> fun_prop (disch := intro x; exact_mod_cast (show 1 + x^2 ≠ 0 by nlinarith [sq_nonneg x]))

theorem sharp_lower (f : M →ₗ[ℝ] ℝ) {r : ℝ}
    (hr : ∀ A, Projection A → |mu A - f A| ≤ r) : 1/2 ≤ r := by
  have hc := f.continuous_of_finiteDimensional.comp tilt_limit
  have hl : Tendsto (fun t => f (tilt t)) (𝓝[<] (1 : ℝ)) (𝓝 (f (tilt 1))) :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hu : f (tilt 1) ≤ r := by
    apply le_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have he := hr _ (tilt_projection t)
    rw [tilt_value ht, zero_sub, abs_neg] at he
    exact (le_abs_self _).trans he
  have he := hr _ (tilt_projection 1)
  have hm : mu (tilt 1) = 1 := by norm_num [mu,bit,tilt]
  linarith [(abs_le.mp he).2]

theorem sharp_upper (A : M) (h : Projection A) :
    |mu A - pairing ((1/2 : ℝ) • 1) A| ≤ 1/2 := by
  have hp : pairing ((1/2 : ℝ) • 1) A = (1/2 : ℝ) * rankValue A := by
    simp [pairing,Matrix.smul_mul, Matrix.trace_smul, Matrix.trace,Fin.sum_univ_two,
      Complex.real_smul,rankValue,mul_add]
  rw [hp]
  rcases trichotomy h with a|a|a
  · subst A
    norm_num [rankValue]
  · subst A
    norm_num [rankValue]
  · unfold rankValue
    rw [a]
    rcases binary A with e|e <;> norm_num [e] <;> rw [abs_of_pos (by norm_num)]

/-- The minimum uniform error even for unrestricted Hermitian trace tests. -/
theorem exact_trace_error :
    IsLeast {r : ℝ | ∃ D : M, D.IsHermitian ∧
      ∀ A, Projection A → |mu A - (Matrix.trace (D * A)).re| ≤ r} (1/2) := by
  constructor
  · refine ⟨(1/2 : ℝ) • 1, ?_, sharp_upper⟩
    simp [Matrix.IsHermitian]
  · rintro r ⟨D, _, hr⟩
    exact sharp_lower (pairing D) hr

theorem trace_obstruction (C : ℝ) :
    ¬ ∀ (w : M → ℝ) (δ : ℝ), 0 ≤ δ → w 0 = 0 → w 1 = 1 →
      (∀ A, Projection A → w A ∈ Set.Icc (0 : ℝ) 1) →
      (∀ A B, Projection A → Projection B → A * B = 0 →
        |w (A+B) - w A - w B| ≤ δ) →
      ∃ D : M, D.IsHermitian ∧ ∀ A, Projection A →
        |w A - (Matrix.trace (D * A)).re| ≤ C*δ := by
  intro h
  have h01 (A : M) (_ : Projection A) : mu A ∈ Set.Icc (0 : ℝ) 1 := by
    rcases binary A with a|a <;> simp [a]
  have ha (A B : M) (a : Projection A) (b : Projection B) (ho : A * B = 0) :
      |mu (A+B) - mu A - mu B| ≤ 0 := by simp [orthogonal_add a b ho]
  have hu := exact_trace_error.2 (h mu 0 le_rfl mu_zero mu_one h01 ha)
  norm_num at hu

end ConeStability.Projections
