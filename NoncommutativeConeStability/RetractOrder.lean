import NoncommutativeConeStability.Bridges

noncomputable section
namespace ConeStability.Retract
open Unitization

private lemma norm_sub_max {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Nontrivial B] {p q : B} (hp : 0 ≤ p) (hq : 0 ≤ q) {r : ℝ}
    (np : ‖p‖ ≤ r) (nq : ‖q‖ ≤ r) : ‖p-q‖ ≤ r := by
  have s := (IsSelfAdjoint.of_nonneg hp).sub (IsSelfAdjoint.of_nonneg hq)
  have hr := (norm_nonneg _).trans np
  have u : p-q ≤ algebraMap ℝ B r := (sub_le_self _ hq).trans
    ((CStarAlgebra.norm_le_iff_le_algebraMap p hr hp).mp np)
  have l : algebraMap ℝ B (-r) ≤ p-q := by
    rw [map_neg,neg_le,neg_sub]
    exact (sub_le_self _ hp).trans ((CStarAlgebra.norm_le_iff_le_algebraMap q hr hq).mp nq)
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum s with h|h
  · exact (le_algebraMap_iff_spectrum_le s).mp u _ h
  · exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum s).mp l _ h)

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A linear contraction on positive elements restricts to a contraction on the entire
self-adjoint part. The order estimate takes place in the unitization of the codomain. -/
theorem restrictPositive (f : A →ₗ[ℂ] B)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f x ∧ ‖f x‖ ≤ ‖x‖) :
    ∃ g : selfAdjoint A →ₗ[ℝ] selfAdjoint B,
      (∀ x, (g x).val = f x.val) ∧ (∀ x, Positive x → Positive (g x)) ∧
      ∀ x, ‖g x‖ ≤ ‖x‖ := by
  have sa (x : selfAdjoint A) : IsSelfAdjoint (f x.val) ∧ ‖f x.val‖ ≤ ‖x‖ := by
    have e : f x.val = f (up x).val - f (down x).val := by
      rw [← map_sub]
      exact congrArg f (congrArg Subtype.val (split x).symm)
    obtain ⟨p,np⟩ := hf _ (up_pos x)
    obtain ⟨q,nq⟩ := hf _ (down_pos x)
    rw [e]
    refine ⟨(IsSelfAdjoint.of_nonneg p).sub (IsSelfAdjoint.of_nonneg q),?_⟩
    have a : ‖up x‖ ≤ ‖x‖ := (norm_left (up_pos x) (down_pos x)).trans_eq (variation x)
    have b : ‖down x‖ ≤ ‖x‖ := (norm_left (down_pos x) (up_pos x)).trans_eq
      (by rw [add_comm,variation])
    rw [← Unitization.norm_inr (𝕜 := ℂ),inr_sub]
    apply norm_sub_max (inr_nonneg_iff.mpr p) (inr_nonneg_iff.mpr q)
    · rw [Unitization.norm_inr]
      exact np.trans a
    · rw [Unitization.norm_inr]
      exact nq.trans b
  let g : selfAdjoint A →ₗ[ℝ] selfAdjoint B :=
    { toFun := fun x => ⟨f x.val,(sa x).1⟩
      map_add' := fun x y => Subtype.ext (map_add f x.val y.val)
      map_smul' := fun t x => Subtype.ext (map_smul (f.restrictScalars ℝ) t x.val) }
  exact ⟨g,fun _ => rfl,fun x h => (hf x.val h).1,fun x => (sa x).2⟩

end ConeStability.Retract
