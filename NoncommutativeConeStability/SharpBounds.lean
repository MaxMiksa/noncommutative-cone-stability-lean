import NoncommutativeConeStability.IntervalBound
import NoncommutativeConeStability.PortSigned
import NoncommutativeConeStability.Triple

noncomputable section
namespace ConeStability.SharpBounds
open Trees Effects Improved Expanders Center FiveRays.Bloch

section General
variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
theorem realBound (T : ∀ n : ℕ, TraceBase (selfAdjoint A) (Fin n)) (s : ∀ n, regularity (T n)) :
    RealBound (selfAdjoint A) (1+4*load 24) ∧ realK A < 16.387098740 := by
  have p := Ports.real T s
  have h : 0 < load 24 := load_pos (by norm_num)
  exact ⟨p,(best_le (by positivity) p).trans_lt Ports.realBudget⟩

theorem positiveBound (h : Ports.IntervalCenter A) :
    ConeBound (Positive (A := A)) (247/40*load 16) ∧ plusK A < 27.643314 := by
  have p := Ports.cone h
  have q : 0 < load 16 := load_pos (by norm_num)
  exact ⟨p,(best_le (by positivity) p).trans_lt Ports.coneBudget⟩

theorem signedBound (T : ∀ n : ℕ, TraceBase (selfAdjoint A) (Fin n)) (s : ∀ n, regularity (T n)) :
    Dyadic.SignedBound A (1+10*load 12) ∧ best (Dyadic.SignedBound A) < 52.637976 := by
  have p := Ports.signed T s
  have h : 0 < load 12 := load_pos (by norm_num)
  exact ⟨p,(best_le (by positivity) p).trans_lt Ports.signedBudget⟩

end General

theorem stateBound {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (T : ∀ n : ℕ, TraceBase (selfAdjoint A) (Fin n)) (s : ∀ n, regularity (T n)) :
    StateBound Effect (1 : selfAdjoint A) (5+64*load 36/3) ∧
    best (StateBound Effect (1 : selfAdjoint A)) < 78.387610 := by
  have p := Triple.state T s
  have h : 0 < load 36 := load_pos (by norm_num)
  exact ⟨p,(best_le (by positivity) p).trans_lt Ports.stateBudget⟩

open scoped Matrix.L2OpNorm ComplexOrder Matrix
local instance algebra (n : ℕ) : CStarAlgebra (Mat n) := densityMatrixAlgebra n

theorem real (n : ℕ) :
    RealBound (selfAdjoint (Mat n)) (1+4*load 24) ∧ realK (Mat n) < 16.387098740 :=
  realBound (A := Mat n) (fun m => Tracial.base n (Fin m))
    (fun m => Tracial.regularity n (Fin m))

theorem positive (n : ℕ) [NeZero n] :
    ConeBound (@psd n) (247/40*load 16) ∧ matrixK n < 27.643314 := by
  have b := extendMatrix ((saIffPositive _).mpr (positiveBound (Ports.matrixInterval n)).1)
  have h := load_pos (by norm_num : (2:ℝ) < 16)
  exact ⟨b,(best_le (by positivity) b).trans_lt Ports.coneBudget⟩

theorem signed (n : ℕ) :
    Dyadic.SignedBound (Mat n) (1+10*load 12) ∧
    best (Dyadic.SignedBound (Mat n)) < 52.637976 :=
  signedBound (A := Mat n) (fun m => Tracial.base n (Fin m))
    (fun m => Tracial.regularity n (Fin m))

theorem state (n : ℕ) [NeZero n] :
    StateBound Effect (1 : selfAdjoint (Mat n)) (5+64*load 36/3) ∧
    best (StateBound Effect (1 : selfAdjoint (Mat n))) < 78.387610 :=
  stateBound (A := Mat n) (fun m => Tracial.base n (Fin m))
    (fun m => Tracial.regularity n (Fin m))

theorem density (n : ℕ) [NeZero n] :
    MatrixDensityBound n (5+64*load 36/3) ∧ best (MatrixDensityBound n) < 78.387610 := by
  have p := matrix_density_iff.mpr (density_bound_iff.mpr (state n).1)
  have h := load_pos (by norm_num : (2:ℝ) < 36)
  exact ⟨p,(best_le (by positivity) p).trans_lt Ports.stateBudget⟩

theorem four (n : ℕ) (hn : 1 ≤ n) :
    realK (Mat n) < 16.387098740 ∧ matrixK n < 27.643314 ∧
    best (Dyadic.SignedBound (Mat n)) < 52.637976 ∧
    best (MatrixDensityBound n) < 78.387610 := by
  letI : NeZero n := ⟨by omega⟩
  exact ⟨(real n).2,(positive n).2,(signed n).2,(density n).2⟩

private theorem strict {P : ℝ → Prop} {c b : ℝ} (hc : 0 ≤ c) (p : P c) (h : c < b) :
    coefficient P < ENNReal.ofReal b :=
  (coefficient_le hc p).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt h)).mpr h)

theorem extended (n : ℕ) [NeZero n] :
    coefficient (RealBound (selfAdjoint (Mat n))) < ENNReal.ofReal 16.387098740 ∧
    coefficient (ConeBound (@psd n)) < ENNReal.ofReal 27.643314 ∧
    coefficient (Dyadic.SignedBound (Mat n)) < ENNReal.ofReal 52.637976 ∧
    coefficient (MatrixDensityBound n) < ENNReal.ofReal 78.387610 := by
  have h₁ := load_pos (by norm_num : (2:ℝ)<12)
  have h₂ := load_pos (by norm_num : (2:ℝ)<16)
  have h₃ := load_pos (by norm_num : (2:ℝ)<24)
  have h₄ := load_pos (by norm_num : (2:ℝ)<36)
  exact ⟨strict (by positivity) (real n).1 Ports.realBudget,
    strict (by positivity) (positive n).1 Ports.coneBudget,
    strict (by positivity) (signed n).1 Ports.signedBudget,
    strict (by positivity) (density n).1 Ports.stateBudget⟩

open Filter Topology

theorem limits :
    ∃ a b : ℝ, Tendsto diagonalK atTop (𝓝 a) ∧ Tendsto matrixK atTop (𝓝 b) ∧
      3 ≤ a ∧ a ≤ b ∧ b < 27.643314 := by
  obtain ⟨a,b,p,q,r,s,_⟩ := AllOrders.limits
  refine ⟨a,b,p,q,r,s,lt_of_le_of_lt (le_of_tendsto q ?_) Ports.coneBudget⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  letI : NeZero n := ⟨by omega⟩
  have h := load_pos (by norm_num : (2:ℝ) < 16)
  exact best_le (by positivity) (positive n).1

end ConeStability.SharpBounds
