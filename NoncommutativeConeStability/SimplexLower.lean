import NoncommutativeConeStability.SimplexFamily
import NoncommutativeConeStability.WedgeCorner
import NoncommutativeConeStability.IncidenceMatrix

noncomputable section
namespace ConeStability.SimplexFamily
open SimplexClifford Trees Incidence
open FiveRays.Bloch (psd)
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable (D : Scheme)

def leaf (i : Bool) (j : Vertex D.toParameters) : Mat (2^(D.h+1)) := J (ray D i j)

theorem equal_barycenters : ∑ j, leaf D true j = ∑ j, leaf D false j := by
  unfold leaf
  rw [← map_sum,← map_sum,ray_sum]

theorem leaf_unit (i : Bool) (j : Vertex D.toParameters) :
    psd (leaf D i j) ∧ ‖leaf D i j‖ = 1 :=
  ⟨J_pos _ (ray_pos D i j),(J_norm _ (ray_pos D i j)).trans (ray_size D i j)⟩

theorem obstruction (a : Mat (2^(D.h+1)) →ₗ[ℝ] ℝ) {K : ℝ}
    (fit : ∀ Y, psd Y → |F D true (R Y) - a Y| ≤ K*‖Y‖) : c D ≤ K := by
  have step (j : Vertex D.toParameters) :
      2*(c D-K) ≤ a (leaf D true j) - a (leaf D false j) := by
    have u := fit _ (leaf_unit D true j).1
    have v := fit _ (leaf_unit D false j).1
    have w (b : Bool) : R (leaf D b j) = ray D b j := R_J _
    rw [(leaf_unit D true j).2,w,rayValue] at u
    rw [(leaf_unit D false j).2,w,show F D true (ray D false j) = -c D from
      otherRayValue D true j] at v
    linarith only [(abs_le.mp u).2,(abs_le.mp v).1]
  have t := Finset.sum_le_sum (s := Finset.univ) (fun j _ => step j)
  rw [Finset.sum_sub_distrib,← map_sum,← map_sum,equal_barycenters,sub_self,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at t
  have h : 0 < (Fintype.card (Vertex D.toParameters) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  by_contra! e
  exact (not_lt.mpr t) (mul_pos h (mul_pos (by norm_num) (sub_pos.mpr e)))

variable {d : ℕ}

def witness (hd : 2^(D.h+1) ≤ d) (Y : Mat d) : ℝ := F D true (R (submatrix hd Y))

theorem witness_hom (hd : 2^(D.h+1) ≤ d) {a : ℝ} (ha : 0 ≤ a) (Y : Mat d) :
    witness D hd (a • Y) = a * witness D hd Y := by
  rw [witness,map_smul,map_smul,homogeneous D _ ha,witness]

theorem witness_defect (hd : 2^(D.h+1) ≤ d) {Y Z : Mat d} (hy : psd Y) (hz : psd Z) :
    |witness D hd (Y+Z)-witness D hd Y-witness D hd Z| ≤ ‖Y+Z‖ := by
  have image (A : Mat d) (h : psd A) : psd (submatrix hd A) :=
    Matrix.PosSemidef.conjTranspose_mul_mul_same h (columns hd)
  simp only [witness,map_add]
  apply (defect D (R_pos _ (image _ hy)) (R_pos _ (image _ hz))).trans
  rw [← map_add,← map_add]
  exact (R_size _ (image _ (Matrix.PosSemidef.add hy hz))).trans (Wedge.corner_norm hd _)

theorem lower (hd : 2^(D.h+1) ≤ d) {K : ℝ} (h : ConeBound (@psd d) K) : c D ≤ K := by
  obtain ⟨a,fit⟩ := h (witness D hd) 1 zero_le_one
    (fun _ Y ha _ => witness_hom D hd ha Y)
    (fun _ _ hy hz => by rw [one_mul]; exact witness_defect D hd hy hz)
  apply obstruction D (a.comp (pad hd))
  intro Y hy
  have t := fit (pad hd Y) (Matrix.PosSemidef.mul_mul_conjTranspose_same hy (columns hd))
  rw [witness,Wedge.corner_pad,Wedge.pad_norm] at t
  simpa using t

theorem matrixLower (hd : 2^(D.h+1) ≤ d) : c D ≤ matrixK d :=
  best_lower (Nat.cast_nonneg _) (matrixFinite d) (fun _ => lower D hd)

end ConeStability.SimplexFamily
