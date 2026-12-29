import NoncommutativeConeStability.SimplexProjection
import NoncommutativeConeStability.SimplexLower

noncomputable section
namespace ConeStability.SimplexFamily
open SimplexClifford Trees Incidence
open FiveRays.Bloch (psd)
open scoped Matrix.L2OpNorm ComplexOrder Matrix RealInnerProductSpace

variable (D : Scheme)

theorem axial_coordinate (i : Bool) (j : Vertex D.toParameters) : p D i j none = D.q := by
  have t : ⟪axis D.toParameters,p D i j⟫ = D.q := by
    rw [real_inner_comm,p,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      dir_axis,real_inner_self_eq_norm_sq,axis_norm]
    ring
  simpa only [axis,EuclideanSpace.inner_single_left,map_one,one_mul] using t

theorem leaf_diagonal (i b : Bool) (j k : Vertex D.toParameters) :
    Wedge.diagonal (leaf D i j) = Wedge.diagonal (leaf D b k) := by
  funext u
  exact congrArg Complex.re (J_diag (p D i j) (p D b k)
    ((axial_coordinate D i j).trans (axial_coordinate D b k).symm) u)

theorem leaf_projection (i : Bool) (j : Vertex D.toParameters) :
    (leaf D i j)ᴴ = leaf D i j ∧ leaf D i j * leaf D i j = leaf D i j :=
  J_projection (p D i j) (p_norm D i j)

theorem leaf_rank (i : Bool) (j : Vertex D.toParameters) : (leaf D i j).rank = 2^D.h :=
  J_rank (p D i j) (p_norm D i j)

theorem leaf_not_commute (i b : Bool) (j k : Vertex D.toParameters) (hne : (i,j) ≠ (b,k)) :
    leaf D i j * leaf D b k ≠ leaf D b k * leaf D i j := by
  apply J_not_commute _ _ (p_norm D i j) (p_norm D b k)
  have q : D.q^2 < 1 := by nlinarith [D.qr.1,D.qr.2]
  by_cases e : i = b
  · subst b
    have ne : j ≠ k := by rintro rfl; exact hne rfl
    rw [p_same,if_neg ne,abs_lt]
    constructor <;> linarith only [q,sq_nonneg D.q,D.s_sq,
      mul_le_mul_of_nonneg_left D.tr.2 (sq_nonneg D.s),
      mul_nonneg (sq_nonneg D.s) D.tr.1.le]
  · have d : b = !i := by cases i <;> cases b <;> simp_all
    rw [d,p_cross,abs_of_nonneg (sq_nonneg _)]
    exact q

theorem pointwise (i : Bool) {x : X D} (h : pos x) : F D i x ≤ c D * size x := by
  by_cases a : Tip D i x
  · rw [tipValue D a]
    obtain ⟨j,t,e⟩ := a
    conv_rhs => rhs; rw [e,size_scale D t.le,ray_size,mul_one]
  have u : 0 ≤ size x := size_nonneg_of_pos D h
  have v : x.1 ≤ 2*size x := by unfold size; linarith [norm_nonneg x.2]
  linarith only [ordinary D h a,v,u,mul_le_mul_of_nonneg_right (c_range D).le u,
    mul_le_mul_of_nonneg_right (r_range D).2 (pos_time D h)]

theorem magnitude {x : X D} (h : pos x) : |F D true x| ≤ c D * size x := by
  have hi := pointwise D (!true) h
  rw [swap D true h] at hi
  exact abs_le.mpr ⟨neg_le.mp hi,pointwise D _ h⟩

variable {d : ℕ}

theorem witness_size (hd : 2^(D.h+1) ≤ d) {Y : Mat d} (hy : psd Y) :
    |witness D hd Y| ≤ c D*‖Y‖ := by
  have p : psd (submatrix hd Y) :=
    Matrix.PosSemidef.conjTranspose_mul_mul_same hy (columns hd)
  exact (magnitude D (R_pos _ p)).trans (mul_le_mul_of_nonneg_left
    ((R_size _ p).trans (Wedge.corner_norm hd Y)) (by linarith only [c_range D]))

end ConeStability.SimplexFamily
