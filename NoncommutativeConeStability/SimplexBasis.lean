import NoncommutativeConeStability.SimplexDistance

noncomputable section
namespace ConeStability.SimplexFamily
open Trees
open FiveRays.Bloch (psd)
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {d : ℕ}

def changeBasis (U : Mat d) : Mat d →ₗ[ℝ] Mat d where
  toFun Y := Uᴴ * Y * U
  map_add' X Y := by rw [mul_add,add_mul]
  map_smul' a Y := by rw [mul_smul_comm,smul_mul_assoc]; rfl

lemma changeBasis_pos (U : Mat d) {Y : Mat d} (hy : psd Y) : psd (changeBasis U Y) :=
  Matrix.PosSemidef.conjTranspose_mul_mul_same hy U

lemma changeBasis_cancel (U : Mat d) (h : Uᴴ * U = 1) (Y : Mat d) :
    changeBasis U (changeBasis Uᴴ Y) = Y := by
  change Uᴴ * ((Uᴴ)ᴴ * Y * Uᴴ) * U = Y
  rw [Matrix.conjTranspose_conjTranspose, mul_assoc Uᴴ _ U,
    mul_assoc (U * Y), h,mul_one,← mul_assoc,h,one_mul]

private theorem column_norm [NeZero d] (U : Mat d) (h : Uᴴ * U = 1) : ‖U‖ = 1 := by
  have t := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [h,norm_one] at t
  nlinarith only [t,norm_nonneg U]

lemma changeBasis_norm [NeZero d] (U : Mat d) (h : Uᴴ * U = 1) (g : U * Uᴴ = 1)
    (Y : Mat d) : ‖changeBasis U Y‖ = ‖Y‖ := by
  have l := column_norm U h
  have r := column_norm Uᴴ (by rw [Matrix.conjTranspose_conjTranspose,g])
  have aux (A : Mat d) (a : ‖A‖ = 1) (b : ‖Aᴴ‖ = 1) (Z : Mat d) :
      ‖changeBasis A Z‖ ≤ ‖Z‖ := by
    change ‖Aᴴ * Z * A‖ ≤ ‖Z‖
    refine (norm_mul_le _ _).trans ?_
    rw [a,mul_one]
    exact (norm_mul_le _ _).trans (by rw [b,one_mul])
  refine le_antisymm (aux U l r Y) ?_
  have e := aux Uᴴ r (by rw [Matrix.conjTranspose_conjTranspose,l]) (changeBasis U Y)
  have inv := changeBasis_cancel Uᴴ (by rw [Matrix.conjTranspose_conjTranspose,g]) Y
  rw [Matrix.conjTranspose_conjTranspose] at inv
  rwa [inv] at e

/-- A basis may be prescribed before the witness is chosen. -/
theorem Certified.in_basis {h : ℕ} {q B a : ℝ} (cert : Certified h q B a)
    (hd : 2^(h+1) ≤ d) (U : Mat d) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) :
    ∃ W : Mat d → ℝ,
      (∀ t : ℝ, 0 ≤ t → ∀ Y, W (t • Y) = t * W Y) ∧
      (∀ Y Z, psd Y → psd Z → |W (Y+Z)-W Y-W Z| ≤ ‖Y+Z‖) ∧
      IsLeast {K : ℝ | ∃ (g : (Fin d → ℝ) → ℝ) (l : Mat d →ₗ[ℝ] ℝ),
        ∀ Y, psd Y → |W Y-(g (Wedge.diagonal (Uᴴ * Y * U))+l Y)| ≤ K*‖Y‖} (level q B) := by
  haveI : NeZero d := ⟨(lt_of_lt_of_le (by positivity : 0 < 2^(h+1)) hd).ne'⟩
  obtain ⟨D,rfl,_,_,_,e⟩ := cert
  rw [← e]
  refine ⟨fun Y => witness D hd (changeBasis U Y),?_,?_,⟨?_,?_⟩⟩
  · intro t ht Y
    dsimp only
    rw [map_smul,witness_hom D hd ht]
  · intro Y Z hy hz
    dsimp only
    rw [map_add]
    apply (witness_defect D hd (changeBasis_pos U hy) (changeBasis_pos U hz)).trans
    rw [← map_add,changeBasis_norm U hu hv]
  · refine ⟨fun _ => 0,0,fun Y hy => ?_⟩
    simpa [changeBasis_norm U hu hv] using witness_size D hd (changeBasis_pos U hy)
  · rintro K ⟨g,l,fit⟩
    apply distance D hd g (l.comp (changeBasis Uᴴ))
    intro Y hy
    have t := fit (changeBasis Uᴴ Y) (changeBasis_pos Uᴴ hy)
    change |witness D hd (changeBasis U (changeBasis Uᴴ Y)) -
      (g (Wedge.diagonal (changeBasis U (changeBasis Uᴴ Y))) + l (changeBasis Uᴴ Y))| ≤ _ at t
    rw [changeBasis_cancel U hu,changeBasis_norm Uᴴ
      (by rw [Matrix.conjTranspose_conjTranspose,hv])
      (by rw [Matrix.conjTranspose_conjTranspose,hu])] at t
    exact t

end ConeStability.SimplexFamily
