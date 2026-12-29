import NoncommutativeConeStability.WedgeCancel
import NoncommutativeConeStability.IncidenceScales
import NoncommutativeConeStability.IncidenceTriple

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset Incidence
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
variable {P : I → Matrix J J ℂ} {p : ℝ} {r : ℕ}

def evalAt (x : J → ℂ) : Matrix J J ℂ →ₗ[ℝ] ℝ where
  toFun A := (dotProduct (star x) (A *ᵥ x)).re / ‖(EuclideanSpace.equiv J ℂ).symm x‖^2
  map_add' A B := by rw [add_mulVec,dotProduct_add,Complex.add_re,add_div]
  map_smul' t A := by
    simp [smul_mulVec_assoc,dotProduct_smul,mul_div_assoc]

omit [DecidableEq J] in
theorem evalFix {x : J → ℂ} (hx : x ≠ 0) {A : Matrix J J ℂ} (ha : A *ᵥ x = x) :
    evalAt x A = 1 := by
  let u := (EuclideanSpace.equiv J ℂ).symm x
  have hu : u ≠ 0 := fun e => hx (congrArg (EuclideanSpace.equiv J ℂ) e)
  change (dotProduct (star x) (A *ᵥ x)).re / ‖u‖^2 = 1
  rw [ha,dotProduct_comm]
  change (inner u u : ℂ).re / ‖u‖^2 = 1
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖u‖ : ℂ)^2).re / ‖u‖^2 = 1
  rw [← Complex.ofReal_pow,Complex.ofReal_re,div_self (by positivity)]

theorem evalNorm {x : J → ℂ} (hx : x ≠ 0) (A : Matrix J J ℂ) :
    ‖evalAt x A‖ ≤ ‖A‖ := by
  let u := (EuclideanSpace.equiv J ℂ).symm x
  let v := (EuclideanSpace.equiv J ℂ).symm (A *ᵥ x)
  have hu : u ≠ 0 := fun e => hx (congrArg (EuclideanSpace.equiv J ℂ) e)
  change ‖(dotProduct (star x) (A *ᵥ x)).re / ‖u‖^2‖ ≤ ‖A‖
  rw [dotProduct_comm,norm_div,Real.norm_of_nonneg (sq_nonneg _),div_le_iff₀ (by positivity),Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (inner u v)).trans ((norm_inner_le_norm u v).trans
    ((mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec u) (norm_nonneg u)).trans_eq (by ring)))

abbrev SampleSet (I : Type) (r : ℕ) := {S : Finset I // S.card ≤ r}

omit [Fintype I] in
theorem covers : Meets (fun s : SampleSet I r => s.val) r :=
  fun S hs => ⟨⟨S,hs⟩,Subset.rfl⟩

theorem Flat.probes (h : Flat P p r) :
    ∃ Q : Matrix J J ℂ →ₗ[ℝ] (SampleSet I r → ℝ),
      (∀ X, X.PosSemidef → 0 ≤ Q X) ∧ (∀ X, ‖Q X‖ ≤ ‖X‖) ∧
      (∀ s, Q 1 s = 1) ∧ (∀ s i, i ∈ s.val → Q (P i) s = 1) := by
  classical
  choose x hx fx using fun s : SampleSet I r => h.meets s.val s.property
  refine ⟨LinearMap.pi (fun s => evalAt (x s)),?_,?_,fun s => evalFix (hx s) (one_mulVec _),
    fun s i hi => evalFix (hx s) (fx s i hi)⟩
  · intro A ha s
    exact div_nonneg (ha.re_dotProduct_nonneg (x s)) (sq_nonneg _)
  · intro A
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun s => evalNorm (hx s) A

end ConeStability.Wedge
