import NoncommutativeConeStability.CutAxes

noncomputable section
namespace ConeStability.Flag
open Matrix Wedge Finset Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m s r : ℕ}

theorem projected (v : Signs m) (x : Slice m r → ℂ) :
    expandVec (proj r v *ᵥ x) = (m:ℂ)⁻¹ • (kernel v v * expandVec x) := by
  ext S T
  rw [Matrix.smul_apply,smul_eq_mul,mul_apply]
  by_cases hs : S.card = r
  · let U : Slice m r := ⟨S,hs⟩
    rw [← restrict_sum v U (fun V => expandVec x V T)]
    change expandVec _ U.val T = _
    simp only [expand_at,mul_sum]
    simp only [mulVec,dotProduct,proj_apply,mul_assoc]
  · rw [sum_eq_zero,mul_zero]
    · simp [expandVec,hs]
    intro V _
    by_cases hv : V.card = r
    · rw [kernel_block _ _ _ _ (by omega),zero_mul]
    · simp [expandVec,hv]

theorem retained {E : Space m} {v : Signs m} {x : Slice m r → ℂ}
    (orth : E ≤ LinearMap.ker (testLin (sg v)))
    (h : E ≤ occupied (expandVec x)) :
    extendSpace E v ≤ occupied (expandVec (proj r v *ᵥ x)) := by
  rw [projected]
  have core (a : V m) (ha : raise a * (kernel v v * expandVec x) = 0) :
      a ∈ occupied ((m:ℂ)⁻¹ • (kernel v v * expandVec x)) := by
    change raise a * _ = 0
    rw [mul_smul_comm,ha,smul_zero]
  apply sup_le
  · intro a ha
    apply core
    have k : a ∈ occupied ((raise (sg v))ᴴ * expandVec x) := lowerClosed (h ha) (orth ha)
    change raise a * _ = 0 at k
    change raise a * (raise (sg v) * (raise (sg v))ᴴ * expandVec x) = 0
    rw [mul_assoc,← mul_assoc,swap,neg_mul,mul_assoc,k,mul_zero,neg_zero]
  · apply Submodule.span_le.mpr
    intro a ha
    have eq : a = sg v := ha
    subst a
    apply core
    change raise (sg v) * (raise (sg v) * (raise (sg v))ᴴ * expandVec x) = 0
    rw [← mul_assoc,← mul_assoc,square,zero_mul,zero_mul]

theorem vanishEval {x : Slice m r → ℂ} {M : Block m r} (h : M *ᵥ x = 0) :
    evalAt x M = 0 := by simp [evalAt,h]

end ConeStability.Flag
