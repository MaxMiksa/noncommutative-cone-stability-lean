import NoncommutativeConeStability.SpinLaws
import NoncommutativeConeStability.CliffordRays
import NoncommutativeConeStability.WedgeCorner

noncomputable section
namespace ConeStability.Spin
open scoped RealInnerProductSpace

open FiveRays.Bloch (psd)
open scoped Matrix.L2OpNorm ComplexOrder Matrix
open Trees

def leaf (i : Bool) (j : Fin 3) := J (ray i j)

theorem leaf_diagonal (i b : Bool) (j k : Fin 3) :
    Wedge.diagonal (leaf i j) = Wedge.diagonal (leaf b k) := by
  funext r
  exact congrArg Complex.re (J_ray_diag i b j k r)

theorem equal_barycenters : ∑ j, leaf true j = ∑ j, leaf false j := by
  unfold leaf
  rw [← map_sum,← map_sum,ray_sum]

theorem leaf_unit (i : Bool) (j : Fin 3) :
    psd (leaf i j) ∧ ‖leaf i j‖ = 1 ∧ (leaf i j).rank = 2 ∧
    leaf i j * leaf i j = leaf i j :=
  ⟨J_pos _ (ray_pos i j),(J_norm _ (ray_pos i j)).trans (ray_size i j),
    J_rank _ (p_norm i j),J_idempotent _ (p_norm i j)⟩

/-- A nonlinear diagonal correction cancels pointwise, before taking the sum. -/
theorem obstruction (g : X → ℝ)
    (high : ∀ j, g (ray true j) = c) (low : ∀ j, g (ray false j) = -c)
    (f : (Fin 4 → ℝ) → ℝ) (a : Mat 4 →ₗ[ℝ] ℝ) {K : ℝ}
    (fit : ∀ Y, psd Y → |g (R Y) - (f (Wedge.diagonal Y) + a Y)| ≤ K*‖Y‖) :
    c ≤ K := by
  have step (j : Fin 3) : 2*(c-K) ≤ a (leaf true j) - a (leaf false j) := by
    have u := fit _ (leaf_unit true j).1
    have v := fit _ (leaf_unit false j).1
    rw [(leaf_unit true j).2.1,leaf_diagonal true false j j] at u
    rw [(leaf_unit false j).2.1] at v
    have w (b : Bool) : R (leaf b j) = ray b j := R_J _
    rw [w,high] at u
    rw [w,low] at v
    linarith only [(abs_le.mp u).2,(abs_le.mp v).1]
  have s := Finset.sum_le_sum (s := Finset.univ) (fun j _ => step j)
  rw [Finset.sum_sub_distrib,← map_sum,← map_sum,equal_barycenters,sub_self,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  norm_num at s
  linarith

end ConeStability.Spin
