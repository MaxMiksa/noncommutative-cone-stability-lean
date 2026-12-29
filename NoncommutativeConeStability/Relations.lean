import NoncommutativeConeStability.Base
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace ConeStability
open Finsupp LinearMap

variable {ι X : Type*} [AddCommGroup X] [Module ℝ X]

theorem factorThrough {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (u : Y →ₗ[ℝ] X) (f : Y →ₗ[ℝ] ℝ)
    (hf : ∀ y, u y = 0 → f y = 0) : ∃ l : X →ₗ[ℝ] ℝ, ∀ y, l (u y) = f y := by
  choose r hr using (fun x : LinearMap.range u => x.property)
  have eq : ∀ x y, u x = u y → f x = f y :=
    fun x y h => sub_eq_zero.mp (by rw [← map_sub]; exact hf _ (by rw [map_sub, h, sub_self]))
  let d : LinearMap.range u →ₗ[ℝ] ℝ := {
    toFun := fun x => f (r x)
    map_add' := by
      intro x y
      rw [← map_add]
      exact eq _ _ (by rw [hr, map_add, hr, hr]; rfl)
    map_smul' := by
      intro a x
      change f _ = a • f _
      rw [← map_smul]
      exact eq _ _ (by rw [hr, map_smul, hr]; rfl) }
  obtain ⟨l, hl⟩ := d.exists_extend
  exact ⟨l, fun y => (LinearMap.congr_fun hl (u.rangeRestrict y)).trans
    (eq _ _ (hr (u.rangeRestrict y)))⟩

noncomputable def cost (w : ι → ℝ) (c : ι →₀ ℝ) :=
  c.sum fun i a => |a| * w i

theorem cost_add (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : ι →₀ ℝ) :
    cost w (a+b) ≤ cost w a + cost w b := by
  classical
  let s := a.support ∪ b.support
  have eq : ∀ c : ι →₀ ℝ, c.support ⊆ s → cost w c = ∑ i ∈ s, |c i| * w i := by
    intro c hc
    exact Finsupp.sum_of_support_subset c hc _ (by simp)
  rw [eq _ Finsupp.support_add, eq _ Finset.subset_union_left, eq _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw i)

theorem cost_smul (w : ι → ℝ) (t : ℝ) (ht : 0 < t) (c : ι →₀ ℝ) :
    cost w (t • c) = t * cost w c := by
  unfold cost Finsupp.sum
  rw [Finsupp.support_smul_eq ht.ne', Finset.mul_sum]
  simp [abs_mul, abs_of_pos ht, mul_assoc]

theorem relationCriterion (u : ι → X) (f w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∃ l : X →ₗ[ℝ] ℝ, ∀ i, |f i - l (u i)| ≤ w i) ↔
    ∀ c : ι →₀ ℝ, linearCombination ℝ u c = 0 →
      |linearCombination ℝ f c| ≤ cost w c := by
  constructor
  · rintro ⟨l, hl⟩ c hc
    have hz := congrArg l hc
    simp only [linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero,
      smul_eq_mul] at hz
    simp only [linearCombination_apply, Finsupp.sum, cost, smul_eq_mul]
    rw [← sub_zero (∑ i ∈ c.support, c i * f i), ← hz, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hl i) (abs_nonneg _)
  · intro h
    let U := linearCombination ℝ u
    let F := linearCombination ℝ f
    let p := F.toPMap (ker U)
    have hp : ∀ x : p.domain, p x ≤ cost w x :=
      fun x => (le_abs_self (F x)).trans (h x (LinearMap.mem_ker.mp x.property))
    obtain ⟨g, hg, gb⟩ := exists_extension_of_le_sublinear p (cost w)
      (cost_smul w) (cost_add w hw) hp
    have hz : ∀ c, U c = 0 → (F-g) c = 0 := by
      intro c hc
      exact sub_eq_zero.mpr (hg ⟨c, LinearMap.mem_ker.mpr hc⟩).symm
    obtain ⟨l, hl⟩ := factorThrough U (F-g) hz
    refine ⟨l, fun i => ?_⟩
    have he := hl (single i 1)
    simp [U, F] at he
    have h1 := gb (single i 1)
    have h2 := gb (single i (-1))
    simp [cost] at h1
    simp only [cost, Finsupp.sum_single_index, abs_zero, zero_mul, abs_neg, abs_one, one_mul] at h2
    rw [Finsupp.single_neg, map_neg] at h2
    rw [he, sub_sub_cancel]
    exact abs_le.mpr ⟨by linarith, h1⟩

end ConeStability
