import NoncommutativeConeStability.Separation
import NoncommutativeConeStability.Trees
import NoncommutativeConeStability.ConeTransport
import NoncommutativeConeStability.State
import NoncommutativeConeStability.Shift
import NoncommutativeConeStability.Perturbation

noncomputable section
namespace ConeStability
open Effects Expanders

/-- Real infimum, used only after establishing a nonempty admissible set. -/
def best (P : ℝ → Prop) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ P t}

theorem best_le {P : ℝ → Prop} {t : ℝ} (ht : 0 ≤ t) (h : P t) : best P ≤ t :=
  csInf_le (show BddBelow {r : ℝ | 0 ≤ r ∧ P r} from ⟨0,fun _ hr => hr.1⟩) ⟨ht,h⟩

theorem best_lower {P : ℝ → Prop} {t a : ℝ} (ht : 0 ≤ t) (h : P t)
    (lower : ∀ r, P r → a ≤ r) : a ≤ best P :=
  le_csInf (show {r : ℝ | 0 ≤ r ∧ P r}.Nonempty from ⟨t,ht,h⟩) (fun r hr => lower r hr.2)

theorem best_affine {P Q : ℝ → Prop} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (existsP : ∃ t, 0 ≤ t ∧ P t)
    (transfer : ∀ t, 0 ≤ t → P t → Q (a*t+b)) : best Q ≤ a*best P+b := by
  rw [← sub_le_iff_le_add,← div_le_iff₀' ha]
  apply le_csInf (show {r : ℝ | 0 ≤ r ∧ P r}.Nonempty from existsP)
  rintro r ⟨hr,h⟩
  rw [div_le_iff₀' ha,sub_le_iff_le_add]
  exact best_le (by positivity) (transfer r hr h)

section Matrices
open Trees FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix

def matrixK (d : ℕ) := best (ConeBound (@psd d))
def diagonalK (d : ℕ) := best (ConeBound (fun x : Fin d → ℝ => 0 ≤ x))

theorem exactDiagonal : diagonalK 2 = 1/2 :=
  le_antisymm (best_le (by norm_num) Diagonal.upperTwo)
    (best_lower (by norm_num) Diagonal.upperTwo Diagonal.lowerTwo)

theorem orderTwo :
    diagonalK 2 = 1/2 ∧ diagonalK 2 < matrixK 2 ∧
    41/40 ≤ matrixK 2 ∧ matrixK 2 ≤ 20009/15027 := by
  have l : 41/40 ≤ matrixK 2 :=
    best_lower (by norm_num) Two.matrixUpper (fun _ => matrix_lower_all le_rfl)
  exact ⟨exactDiagonal,by linarith [exactDiagonal],l,best_le (by norm_num) Two.matrixUpper⟩

theorem orderThree :
    1/2 ≤ diagonalK 3 ∧ diagonalK 3 ≤ 1 ∧ diagonalK 3 < matrixK 3 ∧
    41/40 ≤ matrixK 3 ∧ matrixK 3 ≤ 12/5 := by
  have l : 41/40 ≤ matrixK 3 :=
    best_lower (by norm_num) psdThree (fun _ => matrix_lower_all (by decide))
  have h : diagonalK 3 ≤ 1 := best_le zero_le_one Diagonal.upperThree
  exact ⟨best_lower zero_le_one Diagonal.upperThree Diagonal.lowerThree,h,by linarith,l,
    best_le (by norm_num) psdThree⟩

theorem orderFour :
    1/2 ≤ diagonalK 4 ∧ diagonalK 4 ≤ 4/3 ∧
    41/40 ≤ matrixK 4 ∧ matrixK 4 ≤ 219/70 :=
  ⟨best_lower (by norm_num) Diagonal.upperFour Diagonal.lowerFour,
    best_le (by norm_num) Diagonal.upperFour,
    best_lower (by norm_num) psdFour (fun _ => matrix_lower_all (by decide)),
    best_le (by norm_num) psdFour⟩

end Matrices

section General
variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def plusK (A : Type) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :=
  best (ConeBound (Positive (A := A)))
def realK (A : Type) [NonUnitalCStarAlgebra A] := best (RealBound (selfAdjoint A))

theorem bridges (finite : ∃ k, 0 ≤ k ∧ ConeBound (Positive (A := A)) k) :
    realK A ≤ 4*plusK A+2 ∧ plusK A ≤ 4*realK A := by
  have fin : ∃ k, 0 ≤ k ∧ RealBound (selfAdjoint A) k := by
    obtain ⟨k,hk,h⟩ := finite
    exact ⟨_,by positivity,coneToReal hk h⟩
  constructor
  · exact best_affine (by norm_num) (by norm_num) finite (fun _ hk => coneToReal hk)
  · rw [← add_zero (4*realK A)]
    apply best_affine (by norm_num) le_rfl fin
    intro k _ h
    rw [add_zero]
    exact realToCone h

theorem compression (G : MSS 4) (H : MSS 5)
    (T : ∀ i, TraceBase (selfAdjoint A) (Fin (G.order i)))
    (U : ∀ i, TraceBase (selfAdjoint A) (Fin (H.order i))) :
    realK A ≤ 5*radius 32 ∧ 5*radius 32 < 30.675 ∧
    plusK A ≤ 1+30/gap 16 ∧ 1+30/gap 16 < 59.154 := by
  have g := radiusSixteen.1
  have h := radiusThirtyTwo.1
  refine ⟨best_le ?_ (selfAdjointCompression (degreeThirtyTwo H U)),realConstant,
    best_le (by positivity) (coneCompression (degreeSixteen G T)),coneConstant⟩
  unfold radius
  positivity

end General

section States
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

theorem projectionBridge [FiniteDimensional ℝ A]
    (finite : ∃ k, 0 ≤ k ∧ ProjectionBound (Sharp (A := A)) k) :
    best (StateBound Effect (1 : selfAdjoint A)) ≤
    2 * best (ProjectionBound (Sharp (A := A))) + 6 :=
  best_affine (by norm_num) (by norm_num) finite (fun _ => algebra_projection_bridge)

theorem busch (G : MSS 4)
    (T : ∀ i, TraceBase (selfAdjoint A) (Fin (G.order i))) :
    best (StateBound Effect (1 : selfAdjoint A)) ≤ min (4+8*plusK A) (17*scale 16+5) ∧
      min (4+8*plusK A) (17*scale 16+5) < 153.815 := by
  have g := radiusSixteen.1
  have finite : ∃ k, 0 ≤ k ∧ ConeBound (Positive (A := A)) k :=
    ⟨1+30/gap 16,by positivity,coneCompression (degreeSixteen G T)⟩
  refine ⟨le_min ?_ (best_le ?_ (algebra_state G T)),(min_le_right _ _).trans_lt stateConstant⟩
  · rw [add_comm]
    apply best_affine (by norm_num) (by norm_num) finite
    intro t ht h
    rw [add_comm]
    exact algebra_indirect ht h
  · unfold scale radius
    positivity

end States
end ConeStability
