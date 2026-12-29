import NoncommutativeConeStability.SpinDistance
import NoncommutativeConeStability.TriangleBarrier

noncomputable section
namespace ConeStability.Spin
open scoped RealInnerProductSpace

open FiveRays.Bloch (psd)
open scoped Matrix.L2OpNorm ComplexOrder Matrix
open Trees Incidence

theorem pointwise (i : Bool) {x : X} (h : pos x) : F i x ≤ c * size x := by
  by_cases a : Tip i x
  · rw [tipValue a]
    obtain ⟨j,t,e⟩ := a
    conv_rhs => rhs; rw [e,size_scale t.le,ray_size,mul_one]
  have u : 0 ≤ size x := size_nonneg_of_pos h
  have v : x.1 ≤ 2*size x := by unfold size; linarith [norm_nonneg x.2]
  linarith only [ordinary h a,v,u,mul_le_mul_of_nonneg_right c_range.1.le u]

theorem magnitude {x : X} (h : pos x) : |F true x| ≤ c * size x := by
  have hi := pointwise (!true) h
  rw [swap true h] at hi
  exact abs_le.mpr ⟨neg_le.mp hi,pointwise _ h⟩

variable {d : ℕ}

def witness (hd : 4 ≤ d) (Y : Mat d) : ℝ := F true (R (submatrix hd Y))

theorem witness_hom (hd : 4 ≤ d) {a : ℝ} (ha : 0 ≤ a) (Y : Mat d) :
    witness hd (a • Y) = a * witness hd Y := by
  rw [witness,map_smul,map_smul,homogeneous _ ha,witness]

theorem witness_size (hd : 4 ≤ d) {Y : Mat d} (hy : psd Y) :
    |witness hd Y| ≤ c*‖Y‖ := by
  have p : psd (submatrix hd Y) :=
    Matrix.PosSemidef.conjTranspose_mul_mul_same hy (columns hd)
  exact (magnitude (R_pos _ p)).trans (mul_le_mul_of_nonneg_left
    ((R_size _ p).trans (Wedge.corner_norm hd Y)) (by linarith only [c_range]))

/-- The diagonal function is unrestricted. The same six projections defeat every
choice of this function and of the linear correction in the chosen basis. -/
theorem distance (hd : 4 ≤ d) (g : (Fin d → ℝ) → ℝ) (a : Mat d →ₗ[ℝ] ℝ) {K : ℝ}
    (fit : ∀ Y, psd Y → |witness hd Y-(g (Wedge.diagonal Y)+a Y)| ≤ K*‖Y‖) :
    c ≤ K := by
  apply obstruction (F true) (rayValue true) (otherRayValue true)
    (g ∘ Wedge.padDiagonal hd) (a.comp (pad hd))
  intro Y hy
  have t := fit (pad hd Y) (Matrix.PosSemidef.mul_mul_conjTranspose_same hy (columns hd))
  rw [witness,Wedge.corner_pad,Wedge.pad_norm,Wedge.pad_diagonal] at t
  exact t

theorem exact_error (hd : 4 ≤ d) :
    IsLeast {K : ℝ | ∃ (g : (Fin d → ℝ) → ℝ) (a : Mat d →ₗ[ℝ] ℝ),
      ∀ Y, psd Y → |witness hd Y-(g (Wedge.diagonal Y)+a Y)| ≤ K*‖Y‖} c := by
  refine ⟨⟨fun _ => 0,0,fun Y h => ?_⟩,?_⟩
  · simpa using witness_size hd h
  · rintro K ⟨g,a,e⟩
    exact distance hd g a e

end ConeStability.Spin
