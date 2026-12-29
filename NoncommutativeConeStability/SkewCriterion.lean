import NoncommutativeConeStability.Capacity
import NoncommutativeConeStability.Effects

open Finset
namespace ConeStability.Ports
open Effects Improved

variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem positiveScale {x : selfAdjoint A} {t : ℝ} (ht : 0 ≤ t) (hx : Positive x) :
    Positive (t • x) :=
  smul_nonneg ht (show 0 ≤ x.val from hx)

/-- Recover the homogeneous estimate, allowing either side to be the lighter one. -/
private theorem equalSumBound {I : Type} [Fintype I] {K : ℝ} (F : selfAdjoint A → ℝ)
    (hom : ∀ t x, 0 ≤ t → Positive x → F (t • x) = t * F x)
    (est : ∀ x y : I → selfAdjoint A,
      (∀ i, Positive (x i)) → (∀ i, Positive (y i)) → (∑ i, x i) = ∑ i, y i →
      (∑ i, ‖x i‖) + (∑ i, ‖y i‖) = 1 → (∑ i, ‖y i‖) ≤ 1/2 →
      |(∑ i, F (x i)) - ∑ i, F (y i)| ≤ K)
    (x y : I → selfAdjoint A) (hx : ∀ i, Positive (x i)) (hy : ∀ i, Positive (y i))
    (he : (∑ i, x i) = ∑ i, y i) :
    |(∑ i, F (x i)) - ∑ i, F (y i)| ≤ K * ((∑ i, ‖x i‖) + ∑ i, ‖y i‖) := by
  let s := (∑ i, ‖x i‖) + ∑ i, ‖y i‖
  by_cases hs : 0 < s
  · have hi := (inv_pos.mpr hs).le
    let u := fun i => s⁻¹ • x i
    let v := fun i => s⁻¹ • y i
    have hu : ∀ i, Positive (u i) := fun i => positiveScale hi (hx i)
    have hv : ∀ i, Positive (v i) := fun i => positiveScale hi (hy i)
    have eq : (∑ i, u i) = ∑ i, v i := by
      simp only [u, v, ← smul_sum, he]
    have hn : (∑ i, ‖u i‖) + (∑ i, ‖v i‖) = 1 := by
      simp only [u, v, norm_smul, Real.norm_of_nonneg hi, ← mul_sum, ← mul_add]
      exact inv_mul_cancel₀ hs.ne'
    have h : |(∑ i, F (u i)) - ∑ i, F (v i)| ≤ K := by
      rcases le_total (∑ i, ‖v i‖) (1/2) with h | h
      · exact est u v hu hv eq hn h
      rw [abs_sub_comm]
      exact est v u hv hu eq.symm (by linarith) (by linarith)
    simp only [u, v, hom _ _ hi (hx _), hom _ _ hi (hy _), ← mul_sum, ← mul_sub,
      abs_mul, abs_of_nonneg hi] at h
    rw [inv_mul_eq_div] at h
    exact (div_le_iff₀ hs).mp h
  · have h₁ : 0 ≤ ∑ i, ‖x i‖ := sum_nonneg fun _ _ => norm_nonneg _
    have h₂ : 0 ≤ ∑ i, ‖y i‖ := sum_nonneg fun _ _ => norm_nonneg _
    unfold s at hs
    have hz : (∑ i, ‖x i‖) + ∑ i, ‖y i‖ = 0 := by linarith
    have hxy : x = y := by
      funext i
      have ax : ‖x i‖ ≤ ∑ j, ‖x j‖ :=
        single_le_sum (f := fun j => ‖x j‖) (fun _ _ => norm_nonneg _) (mem_univ i)
      have ay : ‖y i‖ ≤ ∑ j, ‖y j‖ :=
        single_le_sum (f := fun j => ‖y j‖) (fun _ _ => norm_nonneg _) (mem_univ i)
      exact (norm_le_zero_iff.mp (by linarith : ‖x i‖ ≤ 0)).trans
        (norm_le_zero_iff.mp (by linarith : ‖y i‖ ≤ 0)).symm
    rw [hz, hxy, sub_self, abs_zero, mul_zero]

/-- Convert each signed coefficient into a pair of nonnegative scalars on the
same index set. Their sum accounts for the absolute cost exactly. -/
private theorem signedRelation {I : Type} [Fintype I] {K : ℝ} (F : selfAdjoint A → ℝ)
    (hom : ∀ t x, 0 ≤ t → Positive x → F (t • x) = t * F x)
    (bound : ∀ x y : I → selfAdjoint A,
      (∀ i, Positive (x i)) → (∀ i, Positive (y i)) → (∑ i, x i) = ∑ i, y i →
      |(∑ i, F (x i)) - ∑ i, F (y i)| ≤ K * ((∑ i, ‖x i‖) + ∑ i, ‖y i‖))
    (u : I → selfAdjoint A) (t : I → ℝ) (hu : ∀ i, Positive (u i))
    (ht : ∑ i, t i • u i = 0) :
    |∑ i, t i * F (u i)| ≤ ∑ i, |t i| * (K * ‖u i‖) := by
  let p := fun i => max (t i) 0
  let m := fun i => max (-t i) 0
  have hp : ∀ i, 0 ≤ p i := fun _ => le_max_right _ _
  have hm : ∀ i, 0 ≤ m i := fun _ => le_max_right _ _
  have splitCoeff (i : I) : p i - m i = t i ∧ p i + m i = |t i| := by
    unfold p m
    rcases le_total 0 (t i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
      simp
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
      simp
  have eq : (∑ i, p i • u i) = ∑ i, m i • u i := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp only [← sub_smul, fun i => (splitCoeff i).1, ht]
  have h := bound (fun i => p i • u i) (fun i => m i • u i)
    (fun i => positiveScale (hp i) (hu i)) (fun i => positiveScale (hm i) (hu i)) eq
  rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum] at h
  have val (i : I) : F (p i • u i) - F (m i • u i) = t i * F (u i) := by
    rw [hom _ _ (hp i) (hu i), hom _ _ (hm i) (hu i), ← sub_mul, (splitCoeff i).1]
  have weight (i : I) : K * (‖p i • u i‖ + ‖m i • u i‖) = |t i| * (K * ‖u i‖) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hp i), Real.norm_of_nonneg (hm i),
      ← add_mul, (splitCoeff i).2, mul_left_comm]
  simpa only [val, weight] using h

theorem coneCriterion {K : ℝ} (hk : 0 ≤ K) (F : selfAdjoint A → ℝ)
    (hom : ∀ t x, 0 ≤ t → Positive x → F (t • x) = t * F x)
    (est : ∀ (I : Type) [Fintype I] (x y : I → selfAdjoint A),
      (∀ i, Positive (x i)) → (∀ i, Positive (y i)) → (∑ i, x i) = ∑ i, y i →
      (∑ i, ‖x i‖) + (∑ i, ‖y i‖) = 1 → (∑ i, ‖y i‖) ≤ 1/2 →
      |(∑ i, F (x i)) - ∑ i, F (y i)| ≤ K) :
    ∃ l : selfAdjoint A →ₗ[ℝ] ℝ, ∀ x, Positive x → |F x - l x| ≤ K * ‖x‖ := by
  classical
  let u : {x : selfAdjoint A // Positive x} → selfAdjoint A := Subtype.val
  suffices ∃ l : selfAdjoint A →ₗ[ℝ] ℝ, ∀ i, |F (u i) - l (u i)| ≤ K * ‖u i‖ by
    obtain ⟨l, hl⟩ := this
    exact ⟨l, fun x hx => hl ⟨x, hx⟩⟩
  apply (relationCriterion u (fun i => F (u i)) (fun i => K * ‖u i‖)
    (fun i => mul_nonneg hk (norm_nonneg _))).mpr
  intro c hc
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, cost, smul_eq_mul] at hc ⊢
  have h := signedRelation F hom (equalSumBound F hom (est c.support))
    (fun i : c.support => u i.val) (fun i => c i.val) (fun i => i.val.property) (by
      rw [univ_eq_attach, sum_attach c.support (fun i => c i • u i)]
      exact hc)
  rw [univ_eq_attach, sum_attach c.support (fun i => c i * F (u i)),
    sum_attach c.support (fun i => |c i| * (K * ‖u i‖))] at h
  exact h

end ConeStability.Ports
