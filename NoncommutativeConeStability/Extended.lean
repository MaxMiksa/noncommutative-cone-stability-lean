import NoncommutativeConeStability.Results
import NoncommutativeConeStability.Density
import NoncommutativeConeStability.Projections

noncomputable section
open scoped ENNReal
namespace ConeStability
open Effects Expanders

/-- An empty feasible set means infinite cost, including in small dimensions. -/
def coefficient (P : ℝ → Prop) : ℝ≥0∞ := by
  classical
  exact if ∃ k, 0 ≤ k ∧ P k then ENNReal.ofReal (best P) else ⊤

theorem coefficient_le {P : ℝ → Prop} {t : ℝ} (ht : 0 ≤ t) (h : P t) :
    coefficient P ≤ ENNReal.ofReal t := by
  rw [coefficient, if_pos (show ∃ k, 0 ≤ k ∧ P k from ⟨t,ht,h⟩)]
  exact ENNReal.ofReal_le_ofReal (best_le ht h)

theorem coefficient_affine {P Q : ℝ → Prop} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (transfer : ∀ t, 0 ≤ t → P t → Q (a*t+b)) :
    coefficient Q ≤ ENNReal.ofReal a * coefficient P + ENNReal.ofReal b := by
  by_cases e : ∃ k, 0 ≤ k ∧ P k
  · have hq : ∃ k, 0 ≤ k ∧ Q k := by
      obtain ⟨k,hk,h⟩ := e
      exact ⟨_,by positivity,transfer k hk h⟩
    have hp : 0 ≤ best P := le_csInf
      (show {k | 0 ≤ k ∧ P k}.Nonempty from e) (fun _ h => h.1)
    rw [coefficient, if_pos hq, coefficient, if_pos e, ← ENNReal.ofReal_mul ha.le,
      ← ENNReal.ofReal_add (mul_nonneg ha.le hp) hb]
    exact ENNReal.ofReal_le_ofReal (best_affine ha hb e transfer)
  · conv_rhs => unfold coefficient
    rw [if_neg e,ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne',
      top_add]
    exact le_top

section General
variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem extendedBridges :
    coefficient (RealBound (selfAdjoint A)) ≤ 4 * coefficient (ConeBound (Positive (A := A))) + 2 ∧
    coefficient (ConeBound (Positive (A := A))) ≤ 4 * coefficient (RealBound (selfAdjoint A)) := by
  constructor
  · simpa using coefficient_affine (P := ConeBound (Positive (A := A)))
      (Q := RealBound (selfAdjoint A)) (a := 4) (b := 2) (by norm_num) (by norm_num)
      (fun _ hk => coneToReal hk)
  · simpa using coefficient_affine (P := RealBound (selfAdjoint A))
      (Q := ConeBound (Positive (A := A))) (a := 4) (b := 0) (by norm_num) le_rfl
      (fun _ _ h => by rw [add_zero]; exact realToCone h)

theorem complexSigned (M : MSS 4) (color : ∀ i, Coloring (M.graph i))
    (base : ∀ i, TraceBase (selfAdjoint A) (Fin (M.order i)))
    {v : selfAdjoint A → ℝ} {ε B : ℝ} (hd : Defect contractive v ε)
    (he : 0 ≤ ε) (hb : ∀ x, contractive x → |v x| ≤ B) :
    ∃ f : A →L[ℂ] ℂ, (∀ x : selfAdjoint A, (f x.val).im = 0) ∧
      ∀ x : selfAdjoint A, contractive x →
        ‖(v x : ℂ) - f x.val‖ ≤ (15 * scale 16 + 1) * ε := by
  obtain ⟨ρ,hρ,h⟩ := nonunitalSignedCompression M color base hd he hb
  let l := realPart.mkContinuous 1 (fun x : A => by simpa using realPart.norm_le x)
  let g : selfAdjoint A →L[ℝ] ℝ := ⟨ρ,hρ⟩
  let f : A →L[ℂ] ℂ := (g.comp l).extendTo𝕜
  have eq (x : selfAdjoint A) : f x.val = (ρ x : ℂ) := by
    change (ρ (realPart x.val) : ℂ) - Complex.I * (ρ (realPart (Complex.I • x.val)) : ℂ) = _
    have hx : IsSelfAdjoint x.val := x.property
    rw [realPart_I_smul,hx.imaginaryPart,neg_zero,map_zero,Complex.ofReal_zero,
      mul_zero,sub_zero,show realPart x.val = x from Subtype.ext hx.coe_realPart]
  refine ⟨f,fun x => by rw [eq,Complex.ofReal_im],fun x hx => ?_⟩
  rw [eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h x hx

end General

open Trees FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix
local instance extendedMatrixAlgebra (n : ℕ) : CStarAlgebra (Mat n) where
  norm_mul_self_le := CStarRing.norm_mul_self_le

variable {n : ℕ} [NeZero n]

def projectionStateCost (n : ℕ) (c : ℝ) : Prop :=
  ∀ (w : selfAdjoint (Mat n) → ℝ) (δ : ℝ), Input Sharp 1 w δ → w 0 = 0 →
    ∃ ρ, IsState Effect (1 : selfAdjoint (Mat n)) ρ ∧
      ∀ x, Sharp x → |w x - ρ x| ≤ c*δ

theorem traceBridge :
    coefficient (DensityBound n) ≤ 2 * coefficient (TraceProjectionBound n) + 6 := by
  simpa using coefficient_affine (P := TraceProjectionBound n) (Q := DensityBound n)
    (a := 2) (b := 6) (by norm_num) (by norm_num) (fun _ => projection_to_density)

theorem matrixComparison :
    coefficient (ConeBound (@psd n)) ≤ coefficient (DensityBound n) ∧
    coefficient (DensityBound n) ≤ min (4 + 8 * coefficient (ConeBound (@psd n)))
      (min (2 * coefficient (TraceProjectionBound n) + 6) (coefficient (projectionStateCost n) + 4)) := by
  refine ⟨?_, le_min ?_ (le_min traceBridge ?_)⟩
  · simpa using coefficient_affine (P := DensityBound n) (Q := ConeBound (@psd n))
      (a := 1) (b := 0) (by norm_num) le_rfl (fun _ _ h => by
        rw [one_mul,add_zero]; exact density_to_cone h)
  · rw [add_comm]
    simpa using coefficient_affine (P := ConeBound (@psd n)) (Q := DensityBound n)
      (a := 8) (b := 4) (by norm_num) (by norm_num) (fun _ ht h => by
        rw [add_comm]; exact cone_to_density ht h)
  · simpa using coefficient_affine (P := projectionStateCost n) (Q := DensityBound n)
      (a := 1) (b := 4) (by norm_num) (by norm_num) (fun _ ht h => by
        rw [one_mul]; exact density_bound_iff.mpr (matrix_projection_state ht h))

theorem fourBounds (G : MSS 4)
    (T : ∀ i, TraceBase (selfAdjoint (Mat n)) (Fin (G.order i))) :
    coefficient (DensityBound n) ≤ min (ENNReal.ofReal (17 * scale 16 + 5))
      (min (4 + 8 * coefficient (ConeBound (@psd n)))
        (min (2 * coefficient (TraceProjectionBound n) + 6) (coefficient (projectionStateCost n) + 4))) := by
  refine le_min (coefficient_le ?_ (direct_density G T)) matrixComparison.2
  have h := radiusSixteen.1
  unfold scale radius
  positivity

open Projections in
theorem infiniteProjectionCost : coefficient (TraceProjectionBound 2) = ⊤ := by
  have h : ¬ ∃ c, 0 ≤ c ∧ TraceProjectionBound 2 c := by
    rintro ⟨c,_,k⟩
    apply trace_obstruction c
    intro w δ hd hz _ hw err
    have proj (p : selfAdjoint (Mat 2)) (hp : Sharp p) : Projection p.val :=
      ⟨p.property, hp⟩
    obtain ⟨D,hD,he⟩ := k (fun p => w p.val) δ hd hz
      ⟨1,fun p hp => by rw [abs_of_nonneg (hw _ (proj p hp)).1]; exact (hw _ (proj p hp)).2⟩
      (fun p q hp hq => err _ _ (proj p hp) (proj q hq))
    refine ⟨D,hD,fun x hx => ?_⟩
    have u := he ⟨x,hx.1⟩ hx.2
    exact (Complex.abs_re_le_norm ((w x : ℂ) - Matrix.trace (D*x))).trans u
  rw [coefficient,if_neg h]

end ConeStability
