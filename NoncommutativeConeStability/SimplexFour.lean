import NoncommutativeConeStability.SimplexDefect
import NoncommutativeConeStability.CliffordGeometry
import NoncommutativeConeStability.WedgeCorner
import NoncommutativeConeStability.IncidenceMatrix

noncomputable section
open ConeStability.Spin (X pos size axis dir J J_diag J_not_commute J_rank J_projection J_pos J_norm J_idempotent R R_J R_size R_pos)

namespace ConeStability.Simplex
open scoped Matrix

private lemma last_coordinate (i : Bool) (j : Fin 3) : p i j 4 = q := by
  have hz : dir i j 4 = 0 := by cases i <;> rfl
  have ho : axis 4 = 1 := rfl
  simp [p,hz,ho]

theorem J_ray_diag (i h : Bool) (j k : Fin 3) (a : Fin 4) :
    J (ray i j) a a = J (ray h k) a a :=
  J_diag _ _ ((last_coordinate i j).trans (last_coordinate h k).symm) a

theorem J_ray_not_commute (i h : Bool) (j k : Fin 3) (hne : (i,j) ≠ (h,k)) :
    J (ray i j) * J (ray h k) ≠ J (ray h k) * J (ray i j) := by
  apply J_not_commute _ _ (p_norm i j) (p_norm h k)
  by_cases e : i = h
  · subst h
    have d : j ≠ k := by rintro rfl; exact hne rfl
    rw [p_same,if_neg d,s,Real.sq_sqrt (by norm_num [q]),abs_lt]
    norm_num [q]
  · have d : h = !i := by cases i <;> cases h <;> simp_all
    rw [d,p_cross,abs_of_nonneg (sq_nonneg _)]
    norm_num [q]

theorem J_ray_rank (i : Bool) (j : Fin 3) : (J (ray i j)).rank = 2 :=
  J_rank _ (p_norm i j)

theorem J_ray_projection (i : Bool) (j : Fin 3) :
    (J (ray i j))ᴴ = J (ray i j) ∧ J (ray i j) * J (ray i j) = J (ray i j) :=
  J_projection _ (p_norm i j)
end ConeStability.Simplex

namespace ConeStability.Simplex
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
end ConeStability.Simplex

namespace ConeStability.Simplex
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
end ConeStability.Simplex

namespace ConeStability.Simplex
open scoped RealInnerProductSpace

open FiveRays.Bloch (psd)
open scoped Matrix.L2OpNorm ComplexOrder Matrix
open Trees Incidence
variable {d : ℕ}

theorem witness_defect (hd : 4 ≤ d) {Y Z : Mat d} (hy : psd Y) (hz : psd Z) :
    |witness hd (Y+Z)-witness hd Y-witness hd Z| ≤ ‖Y+Z‖ := by
  have image (A : Mat d) (h : psd A) : psd (submatrix hd A) :=
    Matrix.PosSemidef.conjTranspose_mul_mul_same h (columns hd)
  simp only [witness,map_add]
  apply (defect (R_pos _ (image _ hy)) (R_pos _ (image _ hz))).trans
  rw [← map_add,← map_add]
  exact (R_size _ (image _ (Matrix.PosSemidef.add hy hz))).trans (Wedge.corner_norm hd _)

theorem lower (hd : 4 ≤ d) {K : ℝ} (h : ConeBound (@psd d) K) : c ≤ K := by
  obtain ⟨a,fit⟩ := h (witness hd) 1 zero_le_one
    (fun _ Y ha _ => witness_hom hd ha Y)
    (fun _ _ hy hz => by rw [one_mul]; exact witness_defect hd hy hz)
  apply distance hd (fun _ => 0) a
  intro Y hy
  simpa using fit Y hy

theorem matrixLower (hd : 4 ≤ d) :
    (1+A*s+B*q)/2 ≤ matrixK d :=
  best_lower (Nat.cast_nonneg _) (matrixFinite d) (fun _ => lower hd)

theorem strict (hd : 4 ≤ d) : 1.161030 < matrixK d := c_range.1.trans_le (matrixLower hd)

end ConeStability.Simplex
