import NoncommutativeConeStability.WedgeCorner
import NoncommutativeConeStability.ProbeExamples
import NoncommutativeConeStability.WedgeFin

noncomputable section
namespace ConeStability.Wedge
open Incidence
open FiveRays.Bloch (Square)
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m n : ℕ}

theorem obstruction2024 :
    Obstruction (Fin 2024) (7*(1+Real.sqrt 2)/(7+Real.sqrt 2)) :=
  flat2024.three

theorem obstructionDyadic (L : ℕ) (h : 1 ≤ L) :
    Obstruction (Fin ((4*L*2^L).choose (2^L))) (3-4/((L:ℝ)+1)) := by
  have hr : 2^L ≤ 4*L*2^L := by
    simpa using Nat.mul_le_mul_right (2^L) (show 1 ≤ 4*L by omega)
  haveI : NeZero ((4*L*2^L).choose (2^L)) := ⟨(Nat.choose_pos hr).ne'⟩
  have pos : 0 < (L:ℝ) := by exact_mod_cast h
  convert (dyadicFlat L h).many h using 1
  field_simp
  ring

def AgainstDiagonal (n : ℕ) (d : ℝ) :=
  ∃ F : Square n → ℝ,
    (∀ (t : ℝ) X, 0 ≤ t → F (t • X) = t * F X) ∧
    (∀ X Y, X.PosSemidef → Y.PosSemidef → |F (X+Y)-F X-F Y| ≤ ‖X+Y‖) ∧
    ∀ (f : (Fin n → ℝ) → ℝ), (∀ (t : ℝ) x, 0 ≤ t → 0 ≤ x → f (t • x) = t*f x) →
    ∀ (l : Square n →ₗ[ℝ] ℝ) (K : ℝ),
      (∀ X, X.PosSemidef → |F X-(f (diagonal X)+l X)| ≤ K*‖X‖) → d ≤ K

theorem larger [NeZero m] (h : m ≤ n) {d : ℝ} (a : Obstruction (Fin m) d) :
    AgainstDiagonal n d := by
  obtain ⟨F,hom,defect,lower⟩ := a
  refine ⟨F ∘ submatrix h,fun t X ht => by simp only [Function.comp_apply,map_smul,hom _ _ ht],
    (corner_admissible h (F := F) ⟨fun t X ht _ => hom t X ht,defect⟩).2,?_⟩
  intro f hf l K hk
  obtain ⟨g,e⟩ := corner_distance h F f hf l hk
  exact lower (f ∘ padDiagonal h) (fun t ht => g t 1 ht (fun _ => zero_le_one))
    (l.comp (pad h)) K e

theorem distanceTail (L : ℕ) (hl : 1 ≤ L) (hn : (4*L*2^L).choose (2^L) ≤ n) :
    AgainstDiagonal n (3-4/((L:ℝ)+1)) := by
  have hr : 2^L ≤ 4*L*2^L := by
    simpa using Nat.mul_le_mul_right (2^L) (show 1 ≤ 4*L by omega)
  haveI : NeZero ((4*L*2^L).choose (2^L)) := ⟨(Nat.choose_pos hr).ne'⟩
  exact larger hn (obstructionDyadic L hl)

theorem distanceLimit (ε : ℝ) (he : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∃ d : ℝ, 3-ε < d ∧ AgainstDiagonal n d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε)
  refine ⟨_,fun n hn => ⟨_,?_,distanceTail (k+1) (by omega) hn⟩⟩
  rw [sub_lt_sub_iff_left,div_lt_iff₀ (by positivity)]
  push_cast
  linarith [(div_lt_iff₀ he).mp hk]

end ConeStability.Wedge
