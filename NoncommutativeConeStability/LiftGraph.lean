import NoncommutativeConeStability.Signing
import NoncommutativeConeStability.Shift

open Finset
noncomputable section
namespace ConeStability.Ramanujan
open Center Expanders Effects

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Graph V E)

private theorem regularOfSum {d : ℕ}
    (h : ∀ f : V → ℝ, (∑ e, f (G.src e)) + (∑ e, f (G.dst e)) = d * ∑ v, f v) :
    Regular G d := by
  intro v
  have eq := h (fun w => if w = v then 1 else 0)
  have card : ((incident G v).card : ℝ) = d := by
    rw [← show ∑ _a ∈ incident G v, (1 : ℝ) = (incident G v).card by simp]
    simp only [incident, sum_filter, Fintype.sum_sum_type, endpoint, Sum.elim_inl, Sum.elim_inr]
    simpa using eq
  exact_mod_cast card

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem noLoops (p : Coloring G) (e : E) : G.src e ≠ G.dst e := by
  intro h
  have op := p.opposite e
  rw [h] at op
  have zero : p.side (G.dst e) = 0 := by linarith
  simpa [zero] using p.unit (G.dst e)

omit [Fintype V] in
theorem incidentBound {d : ℕ} (reg : Regular G d) (v : V) :
    (univ.filter fun e => G.src e = v ∨ G.dst e = v).card ≤ d := by
  have count {I : Type} (t : Finset I) : t.card = ∑ _i ∈ t, (1 : ℕ) := by simp
  rw [← reg v, count, count (incident G v)]
  simp only [incident, sum_filter, Fintype.sum_sum_type, endpoint, Sum.elim_inl,
    Sum.elim_inr, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases h : G.src e = v <;> simp [h]

/-- Each negative edge interchanges the two sheets. -/
def twoLift (s : E → ℝ) : Graph (V × Bool) (E × Bool) where
  src a := (G.src a.1, a.2)
  dst a := (G.dst a.1, if s a.1 = 1 then a.2 else !a.2)

def liftedColor (s : E → ℝ) (p : Coloring G) : Coloring (twoLift G s) where
  side v := p.side v.1
  unit v := p.unit v.1
  opposite e := p.opposite e.1

theorem liftedRegular {d : ℕ} (reg : Regular G d) (s : E → ℝ) :
    Regular (twoLift G s) d := by
  apply regularOfSum
  intro f
  have dst (e : E) :
      (∑ b, f ((twoLift G s).dst (e, b))) = ∑ b, f (G.dst e, b) := by
    by_cases h : s e = 1 <;> simp [Fintype.sum_bool, twoLift, h, add_comm]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [dst]
  exact degreeSum G reg (fun v => ∑ b, f (v, b))

/-- The initial graph has one edge for each ordered pair of opposite sides. -/
def complete (d : ℕ) : Graph (Fin d ⊕ Fin d) (Fin d × Fin d) where
  src e := .inl e.1
  dst e := .inr e.2

def completeColor (d : ℕ) : Coloring (complete d) where
  side := Sum.elim (fun _ => 1) (fun _ => -1)
  unit v := by cases v <;> simp
  opposite _ := by simp [complete]

theorem completeRegular (d : ℕ) : Regular (complete d) d := by
  apply regularOfSum
  intro f
  simp [complete, Fintype.sum_prod_type, Fintype.sum_sum_type, mul_add, mul_sum]

theorem completeUpper (d : ℕ) : AdjacencyUpper (complete d) d := by
  intro z hz
  rw [Fintype.sum_sum_type] at hz
  apply le_trans _ (show (0 : ℝ) ≤ 2 * Real.sqrt ((d : ℝ) - 1) * ∑ v, ‖z v‖ ^ 2 by positivity)
  simp only [complete, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
  rw [eq_neg_of_add_eq_zero_left hz]
  nlinarith [sq_nonneg (∑ i : Fin d, z (.inr i))]

omit [DecidableEq V] in
/-- The symmetric and antisymmetric sheet coordinates need no normalisation:
both quadratic forms acquire the same factor of two. -/
theorem liftedUpper {d : ℕ} (upper : AdjacencyUpper G d) {s : E → ℝ}
    (signs : ∀ e, s e = 1 ∨ s e = -1) (good : Good G d s) :
    AdjacencyUpper (twoLift G s) d := by
  intro z hz
  let x (v : V) := z (v, true) + z (v, false)
  let y (v : V) := z (v, true) - z (v, false)
  have hx : ∑ v, x v = 0 := by
    simpa only [Fintype.sum_prod_type, Fintype.sum_bool, x] using hz
  have mass : (∑ v, ‖x v‖ ^ 2) + (∑ v, ‖y v‖ ^ 2) = 2 * ∑ v, ‖z v‖ ^ 2 := by
    rw [← sum_add_distrib, Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro v _
    simp only [x, y, Fintype.sum_bool, Real.norm_eq_abs, sq_abs]
    ring
  have form : (∑ e, x (G.src e) * x (G.dst e)) +
      (∑ e, s e * y (G.src e) * y (G.dst e)) =
      2 * ∑ a, z ((twoLift G s).src a) * z ((twoLift G s).dst a) := by
    rw [← sum_add_distrib, Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro e _
    rcases signs e with h | h <;> norm_num [x, y, Fintype.sum_bool, twoLift, h] <;> ring
  have bound := add_le_add (upper x hx) (good y)
  rw [← mul_add, ← mul_add, mass, form] at bound
  linarith only [bound]

/-- The nontrivial adjacency form excludes both constant and colour vectors. -/
def TwoSided (p : Coloring G) (d : ℝ) : Prop :=
  ∀ z : V → ℝ, ∑ v, z v = 0 → ∑ v, p.side v * z v = 0 →
    |2 * ∑ e, z (G.src e) * z (G.dst e)| ≤
      2 * Real.sqrt (d - 1) * ∑ v, ‖z v‖ ^ 2

omit [DecidableEq V] in
theorem twoSidedOfUpper (p : Coloring G) {d : ℝ} (upper : AdjacencyUpper G d) :
    TwoSided G p d := by
  intro z hz hp
  refine abs_le.mpr ⟨?_, upper z hz⟩
  have h := upper (fun v => p.side v * z v) hp
  have edgeSign (e : E) :
      p.side (G.src e) * z (G.src e) * (p.side (G.dst e) * z (G.dst e)) =
        -(z (G.src e) * z (G.dst e)) := by
    have sq : p.side (G.dst e) ^ 2 = 1 := by
      rw [← sq_abs, p.unit, one_pow]
    rw [p.opposite]
    linear_combination -z (G.src e) * z (G.dst e) * sq
  simp only [edgeSign, sum_neg_distrib, norm_mul, Real.norm_eq_abs, p.unit, one_mul] at h
  simp only [Real.norm_eq_abs]
  linarith only [h]

variable {W : Type} [Fintype W] [DecidableEq W]

def rename (φ : V ≃ W) : Graph W E where
  src e := φ (G.src e)
  dst e := φ (G.dst e)

def renameColor (φ : V ≃ W) (p : Coloring G) : Coloring (rename G φ) where
  side w := p.side (φ.symm w)
  unit w := p.unit _
  opposite e := by simpa only [rename, Equiv.symm_apply_apply] using p.opposite e

theorem renameRegular (φ : V ≃ W) {d : ℕ} (reg : Regular G d) :
    Regular (rename G φ) d := by
  apply regularOfSum
  intro f
  simpa only [rename, φ.sum_comp f] using degreeSum G reg (fun v => f (φ v))

omit [DecidableEq V] [DecidableEq W] in
theorem renameUpper (φ : V ≃ W) {d : ℝ} (upper : AdjacencyUpper G d) :
    AdjacencyUpper (rename G φ) d := by
  intro z hz
  have h := upper (fun v => z (φ v)) ((φ.sum_comp z).trans hz)
  rw [φ.sum_comp (fun w => ‖z w‖ ^ 2)] at h
  exact h

end ConeStability.Ramanujan
