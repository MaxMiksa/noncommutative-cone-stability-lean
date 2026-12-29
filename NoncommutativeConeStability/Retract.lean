import NoncommutativeConeStability.RetractCompression
import NoncommutativeConeStability.RetractOrder

namespace ConeStability.Retract

open Trees FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The section and compression are complex linear. Their composite on matrices is
the identity even away from the positive cone. -/
theorem matrixRetract (nc : ∃ x y : A, x*y ≠ y*x) :
    ∃ (J : Two →ₗ[ℂ] A) (R : A →ₗ[ℂ] Two),
      (∀ M, 0 ≤ M → 0 ≤ J M ∧ ‖J M‖ ≤ ‖M‖) ∧
      (∀ x, 0 ≤ x → 0 ≤ R x ∧ ‖R x‖ ≤ ‖x‖) ∧
      ∀ M, R (J M) = M := by
  obtain ⟨w⟩ := frame nc
  obtain ⟨s⟩ := support w
  refine ⟨liftMatrix w,compressMatrix w s,?_,?_,recover w s⟩
  · intro M h
    have p := (matrix_positive _).mp h
    exact ⟨lift_positive w p,lift_norm w p⟩
  · intro x hx
    obtain ⟨p,q⟩ := compression_interval w s hx
    exact ⟨(matrix_positive _).mpr p,matrix_norm (norm_nonneg _) p q⟩

/-- Positive contractions on the entire self-adjoint spaces, with an isometric section. -/
theorem positiveRetract (nc : ∃ x y : A, x*y ≠ y*x) :
    ∃ (J : selfAdjoint Two →ₗ[ℝ] selfAdjoint A)
      (R : selfAdjoint A →ₗ[ℝ] selfAdjoint Two),
      (∀ M, Positive M → Positive (J M)) ∧
      (∀ x, Positive x → Positive (R x)) ∧
      (∀ M, ‖J M‖ = ‖M‖) ∧ (∀ x, ‖R x‖ ≤ ‖x‖) ∧
      ∀ M, R (J M) = M := by
  obtain ⟨j,p,hj,hp,hr⟩ := matrixRetract nc
  obtain ⟨J,ej,pj,nj⟩ := restrictPositive j hj
  obtain ⟨P,ep,pp,np⟩ := restrictPositive p hp
  have inv (x) : P (J x) = x := Subtype.ext (by rw [ep,ej,hr])
  have iso (x) : ‖J x‖ = ‖x‖ := le_antisymm (nj x) (by simpa only [inv] using np (J x))
  exact ⟨J,P,pj,pp,iso,np,inv⟩

/-- Every cone bound for a noncommutative complex C*-algebra holds for the two by two
positive semidefinite cone with the same constant. No identity or projection is assumed. -/
theorem noncommutative (nc : ∃ x y : A, x*y ≠ y*x) {K : ℝ}
    (h : ConeBound (Positive (A := A)) K) : ConeBound (@FiveRays.Bloch.psd 2) K := by
  obtain ⟨J,R,hJ,hR,nJ,nR,inv⟩ := positiveRetract nc
  exact extendMatrix ((saIffPositive K).mpr (Diagonal.retractBound R J hR hJ nR nJ inv h))

end ConeStability.Retract
