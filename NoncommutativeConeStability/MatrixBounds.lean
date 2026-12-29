import NoncommutativeConeStability.TracialDual
import NoncommutativeConeStability.UniformSigned
import NoncommutativeConeStability.IncidenceResults

noncomputable section
namespace ConeStability.MatrixBounds
open Trees Effects Improved Expanders Center FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix
local instance finiteAlgebra (n : ℕ) : CStarAlgebra (Mat n) := densityMatrixAlgebra n

theorem real (M : MSS 5) (n : ℕ) :
    RealBound (selfAdjoint (Mat n)) (5*load 32) ∧ realK (Mat n) < 17.710 :=
  Improved.realBound M (fun i => Tracial.base n (Fin (M.order i)))
    (fun i => Tracial.regularity n (Fin (M.order i)))

theorem positive (M : MSS 4) (n : ℕ) :
    ConeBound (@psd n) (1+15/2*load 16) ∧ matrixK n < 34.575 := by
  have a := (Improved.positiveBound M (fun i => Tracial.base n (Fin (M.order i)))
    (fun i => Tracial.regularity n (Fin (M.order i)))).1
  have b := extendMatrix ((saIffPositive _).mpr a)
  have h := load_pos (by norm_num : (2:ℝ)<16)
  exact ⟨b,(best_le (by positivity) b).trans_lt coneBudget⟩

theorem signed (M : MSS 3) (color : ∀ i, Coloring (M.graph i)) (n : ℕ) :
    Dyadic.SignedBound (Mat n) (9*(1+load 8)+1) ∧
    best (Dyadic.SignedBound (Mat n)) < 71.391 :=
  Dyadic.signedBound M color (fun i => Tracial.base n (Fin (M.order i)))
    (fun i => Tracial.regularity n (Fin (M.order i)))

theorem density (M : MSS 4) (n : ℕ) [NeZero n] :
    MatrixDensityBound n (29/2*(1+load 16)+5) ∧ best (MatrixDensityBound n) < 84.412 := by
  have a := (Dyadic.stateBound M (fun i => Tracial.base n (Fin (M.order i)))
    (fun i => Tracial.regularity n (Fin (M.order i)))).1
  have b := matrix_density_iff.mpr (density_bound_iff.mpr a)
  have h := load_pos (by norm_num : (2:ℝ)<16)
  exact ⟨b,(best_le (by positivity) b).trans_lt stateBudget⟩

open Filter Topology

theorem limits (M : MSS 4) :
    ∃ a b : ℝ, Tendsto diagonalK atTop (𝓝 a) ∧ Tendsto matrixK atTop (𝓝 b) ∧
      3 ≤ a ∧ a ≤ b ∧ b < 34.575 := by
  have u (d) : matrixK d ≤ 1+15/2*load 16 := by
    have h := load_pos (by norm_num : (2:ℝ)<16)
    exact best_le (by positivity) (positive M d).1
  obtain ⟨a,b,ha,hb,h,k⟩ := Incidence.finiteLimits
    ⟨_,by rintro _ ⟨d,rfl⟩; exact u d⟩
  exact ⟨a,b,ha,hb,h,k,(le_of_tendsto hb (Eventually.of_forall u)).trans_lt coneBudget⟩

end ConeStability.MatrixBounds
