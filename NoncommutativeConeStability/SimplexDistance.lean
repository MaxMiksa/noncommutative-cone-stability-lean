import NoncommutativeConeStability.SimplexLeaves
import NoncommutativeConeStability.SimplexCertificates

noncomputable section
namespace ConeStability.SimplexFamily
open SimplexClifford Trees Incidence
open FiveRays.Bloch (psd)
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable (D : Scheme)

theorem diagonal_obstruction (g : (Fin (2^(D.h+1)) → ℝ) → ℝ) (a : Mat (2^(D.h+1)) →ₗ[ℝ] ℝ) {K : ℝ}
    (fit : ∀ Y, psd Y → |F D true (R Y) - (g (Wedge.diagonal Y) + a Y)| ≤ K*‖Y‖) : c D ≤ K := by
  have step (j : Vertex D.toParameters) :
      2*(c D-K) ≤ a (leaf D true j) - a (leaf D false j) := by
    have u := fit _ (leaf_unit D true j).1
    have v := fit _ (leaf_unit D false j).1
    have w (b : Bool) : R (leaf D b j) = ray D b j := R_J _
    rw [(leaf_unit D true j).2,leaf_diagonal D true false j j,w,rayValue] at u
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

theorem distance (hd : 2^(D.h+1) ≤ d) (g : (Fin d → ℝ) → ℝ) (a : Mat d →ₗ[ℝ] ℝ) {K : ℝ}
    (fit : ∀ Y, psd Y → |witness D hd Y-(g (Wedge.diagonal Y)+a Y)| ≤ K*‖Y‖) :
    c D ≤ K := by
  apply diagonal_obstruction D (g ∘ Wedge.padDiagonal hd) (a.comp (pad hd))
  intro Y hy
  have t := fit (pad hd Y) (Matrix.PosSemidef.mul_mul_conjTranspose_same hy (columns hd))
  rw [witness,Wedge.corner_pad,Wedge.pad_norm,Wedge.pad_diagonal] at t
  exact t

theorem exact_error (hd : 2^(D.h+1) ≤ d) :
    IsLeast {K : ℝ | ∃ (g : (Fin d → ℝ) → ℝ) (a : Mat d →ₗ[ℝ] ℝ),
      ∀ Y, psd Y → |witness D hd Y-(g (Wedge.diagonal Y)+a Y)| ≤ K*‖Y‖} (c D) := by
  refine ⟨⟨fun _ => 0,0,fun Y h => ?_⟩,?_⟩
  · simpa using witness_size D hd h
  · rintro K ⟨g,a,e⟩
    exact distance D hd g a e

/-- The diagonal correction is arbitrary. The same witness works at every larger order. -/
theorem Certified.witness_exists {h : ℕ} {q B a : ℝ} (cert : Certified h q B a)
    (hd : 2^(h+1) ≤ d) :
    ∃ W : Mat d → ℝ,
      (∀ t : ℝ, 0 ≤ t → ∀ Y, W (t • Y) = t * W Y) ∧
      (∀ Y Z, psd Y → psd Z → |W (Y+Z)-W Y-W Z| ≤ ‖Y+Z‖) ∧
      IsLeast {K : ℝ | ∃ (g : (Fin d → ℝ) → ℝ) (l : Mat d →ₗ[ℝ] ℝ),
        ∀ Y, psd Y → |W Y-(g (Wedge.diagonal Y)+l Y)| ≤ K*‖Y‖} (level q B) := by
  obtain ⟨S,rfl,_,_,_,e⟩ := cert
  rw [← e]
  exact ⟨witness S hd,fun _ ht => witness_hom S hd ht,
    fun _ _ => witness_defect S hd,exact_error S hd⟩

end ConeStability.SimplexFamily
