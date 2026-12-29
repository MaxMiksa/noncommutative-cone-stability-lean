import NoncommutativeConeStability.TraceBounds
import NoncommutativeConeStability.MatrixBounds

noncomputable section
namespace ConeStability.AllOrders

open Trees Effects Improved Expanders Center FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix
local instance finiteAlgebra (n : ℕ) : CStarAlgebra (Mat n) := densityMatrixAlgebra n

theorem real (n : ℕ) :
    RealBound (selfAdjoint (Mat n)) (5*load 32) ∧ realK (Mat n) < 17.710 :=
  TraceBounds.real (A := Mat n) (fun m => Tracial.base n (Fin m))
    (fun m => Tracial.regularity n (Fin m))

theorem positive (n : ℕ) :
    ConeBound (@psd n) (1+15/2*load 16) ∧ matrixK n < 34.575 := by
  obtain ⟨M,_⟩ := Ramanujan.mss (k := 4) (by decide)
  exact MatrixBounds.positive M n

theorem signed (n : ℕ) :
    Dyadic.SignedBound (Mat n) (9*(1+load 8)+1) ∧
    best (Dyadic.SignedBound (Mat n)) < 71.391 :=
  TraceBounds.signed (A := Mat n) (fun m => Tracial.base n (Fin m))
    (fun m => Tracial.regularity n (Fin m))

theorem state (n : ℕ) [NeZero n] :
    StateBound Effect (1 : selfAdjoint (Mat n)) (29/2*(1+load 16)+5) ∧
    best (StateBound Effect (1 : selfAdjoint (Mat n))) < 84.412 :=
  TraceBounds.state (A := Mat n) (fun m => Tracial.base n (Fin m))
    (fun m => Tracial.regularity n (Fin m))

theorem density (n : ℕ) [NeZero n] :
    MatrixDensityBound n (29/2*(1+load 16)+5) ∧ best (MatrixDensityBound n) < 84.412 := by
  obtain ⟨M,_⟩ := Ramanujan.mss (k := 4) (by decide)
  exact MatrixBounds.density M n

theorem four (n : ℕ) (hn : 1 ≤ n) :
    realK (Mat n) < 17.710 ∧ matrixK n < 34.575 ∧
    best (Dyadic.SignedBound (Mat n)) < 71.391 ∧
    best (MatrixDensityBound n) < 84.412 := by
  letI : NeZero n := ⟨by omega⟩
  exact ⟨(real n).2,(positive n).2,(signed n).2,(density n).2⟩

private theorem strictCoefficient {P : ℝ → Prop} {c b : ℝ} (hc : 0 ≤ c) (p : P c) (h : c < b) :
    coefficient P < ENNReal.ofReal b :=
  (coefficient_le hc p).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt h)).mpr h)

theorem extended (n : ℕ) [NeZero n] :
    coefficient (RealBound (selfAdjoint (Mat n))) < ENNReal.ofReal 17.710 ∧
    coefficient (ConeBound (@psd n)) < ENNReal.ofReal 34.575 ∧
    coefficient (Dyadic.SignedBound (Mat n)) < ENNReal.ofReal 71.391 ∧
    coefficient (MatrixDensityBound n) < ENNReal.ofReal 84.412 := by
  have h₈ := load_pos (by norm_num : (2:ℝ)<8)
  have h₁₆ := load_pos (by norm_num : (2:ℝ)<16)
  have h₃₂ := load_pos (by norm_num : (2:ℝ)<32)
  exact ⟨strictCoefficient (by positivity) (real n).1 realBudget,
    strictCoefficient (by positivity) (positive n).1 coneBudget,
    strictCoefficient (by positivity) (signed n).1 signedBudget,
    strictCoefficient (by positivity) (density n).1 stateBudget⟩

open Filter Topology

theorem limits :
    ∃ a b : ℝ, Tendsto diagonalK atTop (𝓝 a) ∧ Tendsto matrixK atTop (𝓝 b) ∧
      3 ≤ a ∧ a ≤ b ∧ b < 34.575 := by
  obtain ⟨M,_⟩ := Ramanujan.mss (k := 4) (by decide)
  exact MatrixBounds.limits M

end ConeStability.AllOrders
