import NoncommutativeConeStability.Chart
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
variable {P : I → Matrix J J ℂ} {p : ℝ} {r : ℕ}

/-- A flat family in a specified coordinate basis. The common vector is required
even when the selected directions are linearly dependent. -/
structure Flat (P : I → Matrix J J ℂ) (p : ℝ) (r : ℕ) : Prop where
  lower : 0 < p
  upper : p < 1
  adj : ∀ i, (P i)ᴴ = P i
  idem : ∀ i, P i * P i = P i
  diag : ∀ i j, P i j j = (p : ℂ)
  total : ∑ i, P i = ((Fintype.card I : ℝ)*p) • (1 : Matrix J J ℂ)
  meets : ∀ S : Finset I, S.card ≤ r → ∃ x : J → ℂ, x ≠ 0 ∧ ∀ i ∈ S, P i *ᵥ x = x
  distinct : ∃ i j, P i * P j ≠ P j * P i

theorem rankTrace (A : Matrix J J ℂ) (h : A*A = A) :
    (A.rank : ℂ) = A.trace := by
  have proj : LinearMap.IsProj (LinearMap.range A.toLin') A.toLin' := by
    refine ⟨fun x => ⟨x,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    simp only [toLin'_apply,mulVec_mulVec,h]
  have e := proj.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ J),
    LinearMap.toMatrix_eq_toMatrix',LinearMap.toMatrix'_toLin'] at e
  exact e.symm

theorem Flat.rank (h : Flat P p r) (i : I) :
    ((P i).rank : ℂ) = Fintype.card J * (p : ℂ) := by
  rw [rankTrace _ (h.idem i)]
  simp [Matrix.trace,Matrix.diag,h.diag]

theorem unitProjection (A : Matrix J J ℂ) (adj : Aᴴ = A) (idem : A*A = A)
    (ne : A ≠ 0) : A.PosSemidef ∧ ‖A‖ = 1 := by
  have h := posSemidef_conjTranspose_mul_self A
  have e := l2_opNorm_conjTranspose_mul_self A
  rw [adj,idem] at h e
  exact ⟨h,mul_left_cancel₀ (norm_ne_zero_iff.mpr ne) (e.symm.trans (mul_one _).symm)⟩

theorem positiveScale {A : Matrix J J ℂ} (h : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).PosSemidef := by
  have hp := h.conjTranspose_mul_mul_same (Real.sqrt c • (1 : Matrix J J ℂ))
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_one,smul_mul_assoc,
    one_mul,mul_smul_comm,mul_one,smul_smul,Real.mul_self_sqrt hc] at hp
  exact hp

variable [Nonempty J]

theorem Flat.unit (h : Flat P p r) (i : I) : (P i).PosSemidef ∧ ‖P i‖ = 1 := by
  apply unitProjection _ (h.adj i) (h.idem i)
  intro e
  obtain ⟨j⟩ := ‹Nonempty J›
  have k := h.diag i j
  rw [e,zero_apply] at k
  exact h.lower.ne (by simpa using congrArg Complex.re k)

theorem Flat.complement (h : Flat P p r) (i : I) :
    (1-P i).PosSemidef ∧ ‖1-P i‖ = 1 := by
  apply unitProjection
  · rw [conjTranspose_sub,conjTranspose_one,h.adj]
  · rw [sub_mul,one_mul,mul_sub,mul_one,h.idem,sub_self,sub_zero]
  · intro e
    obtain ⟨j⟩ := ‹Nonempty J›
    have k := h.diag i j
    rw [← sub_eq_zero.mp e,one_apply_eq] at k
    exact h.upper.ne (by simpa using congrArg Complex.re k.symm)

def other (P : I → Matrix J J ℂ) (b : ℝ) (i : I) : Matrix J J ℂ := 1-b • P i

theorem Flat.otherUnit (h : Flat P p r) (i : I) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (other P b i).PosSemidef ∧ ‖other P b i‖ = 1 := by
  have hc := h.complement i
  have he : other P b i = (1-b) • (1 : Matrix J J ℂ) + b • (1-P i) := by
    rw [other,smul_sub,sub_smul,one_smul]; abel
  have hu := sub_nonneg.mpr hb'
  constructor
  · rw [he]
    exact (positiveScale Matrix.PosSemidef.one hu).add (positiveScale hc.1 hb)
  · apply le_antisymm
    · rw [he]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,hc.2,norm_one,Real.norm_of_nonneg hb,Real.norm_of_nonneg hu]
      linarith
    · have e := norm_mul_le (other P b i) (1-P i)
      rw [other,sub_mul,one_mul,smul_mul_assoc,mul_sub,mul_one,h.idem,sub_self,
        smul_zero,sub_zero,hc.2,mul_one] at e
      exact e

end ConeStability.Wedge
