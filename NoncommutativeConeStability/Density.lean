import NoncommutativeConeStability.State
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section

namespace ConeStability.Effects

open Trees Matrix
open scoped Matrix.L2OpNorm ComplexOrder Matrix

local instance densityMatrixAlgebra (n : ℕ) : CStarAlgebra (Mat n) where
  norm_mul_self_le := CStarRing.norm_mul_self_le

variable {n : ℕ}

/-- Entry extraction follows the bilinear trace convention, with reversed indices. -/
theorem trace_unit (D : Mat n) (i j : Fin n) :
    Matrix.trace (D * stdBasisMatrix i j (1:ℂ)) = D j i := by
  simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,stdBasisMatrix,ite_and]

theorem complex_trace_pair (f : Mat n →L[ℂ] ℂ) :
    ∃ D : Mat n, ∀ x : Mat n, Matrix.trace (D*x) = f x := by
  let D : Mat n := Matrix.of (fun i j => f (stdBasisMatrix j i (1:ℂ)))
  refine ⟨D,fun x => ?_⟩
  conv_rhs => rw [matrix_eq_sum_stdBasisMatrix x]
  simp only [map_sum,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change f (stdBasisMatrix i j 1) * x i j = f (stdBasisMatrix i j (x i j))
  rw [mul_comm,show stdBasisMatrix i j (x i j) = x i j • stdBasisMatrix i j (1:ℂ) by
    rw [smul_stdBasisMatrix,smul_eq_mul,mul_one],map_smul,smul_eq_mul]

/-- Testing on the real self-adjoint subspace determines even a complex matrix. -/
theorem trace_ext {D B : Mat n}
    (eq : ∀ x : selfAdjoint (Mat n), Matrix.trace (D*x.val) = Matrix.trace (B*x.val)) :
    D = B := by
  have all (x : Mat n) : Matrix.trace (D*x) = Matrix.trace (B*x) := by
    conv_lhs => rhs; rhs; rw [← realPart_add_I_smul_imaginaryPart x]
    conv_rhs => rhs; rhs; rw [← realPart_add_I_smul_imaginaryPart x]
    rw [mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,eq,eq,
      mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul]
  ext i j
  simpa only [trace_unit] using all (stdBasisMatrix j i 1)

def Represents (ρ : selfAdjoint (Mat n) →ₗ[ℝ] ℝ) (D : Mat n) : Prop :=
  ∀ x : selfAdjoint (Mat n), Matrix.trace (D*x.val) = (ρ x : ℂ)

theorem Represents.hermitian {ρ : selfAdjoint (Mat n) →ₗ[ℝ] ℝ} {D : Mat n}
    (h : Represents ρ D) : D.IsHermitian := by
  apply trace_ext
  intro x
  have hx : x.valᴴ = x.val := x.property
  rw [Matrix.trace_mul_comm Dᴴ x.val,← hx,← Matrix.conjTranspose_mul,
    Matrix.trace_conjTranspose,h,hx,h,Complex.star_def,Complex.conj_ofReal]

theorem hermitian_trace (ρ : selfAdjoint (Mat n) →ₗ[ℝ] ℝ) :
    ∃! D : Mat n, D.IsHermitian ∧ Represents ρ D := by
  letI := finiteSelf (Mat n)
  obtain ⟨f,hf⟩ := complex_extension ρ ρ.continuous_of_finiteDimensional
  obtain ⟨D,hD⟩ := complex_trace_pair f
  have r : Represents ρ D := fun x => (hD x.val).trans (hf x)
  exact ⟨D,⟨r.hermitian,r⟩,fun _ h => trace_ext (fun x => (h.2 x).trans (r x).symm)⟩

theorem rank_one_test (D : Mat n) (x : Fin n → ℂ) :
    ∃ A : Mat n, A.PosSemidef ∧
      Matrix.trace (D*A) = dotProduct (star x) (D *ᵥ x) := by
  let B := Matrix.replicateCol Unit x
  refine ⟨B*Bᴴ,Matrix.posSemidef_self_mul_conjTranspose B,?_⟩
  rw [Matrix.trace_mul_cycle']
  simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,B,Matrix.mulVec,dotProduct]

def Density (D : Mat n) : Prop := D.PosSemidef ∧ Matrix.trace D = 1

theorem state_density {ρ : selfAdjoint (Mat n) →ₗ[ℝ] ℝ}
    (hs : IsState Effect 1 ρ) :
    ∃! D : Mat n, Density D ∧ Represents ρ D := by
  haveI : NeZero n := ⟨by
    intro h
    subst n
    have eq : (1 : selfAdjoint (Mat 0)) = 0 := by
      apply Subtype.ext
      ext i
      exact Fin.elim0 i
    have k := hs.1
    rw [eq,map_zero] at k
    exact zero_ne_one k⟩
  obtain ⟨D,⟨herm,rep⟩,unique⟩ := hermitian_trace ρ
  refine ⟨D,⟨⟨⟨herm,?_⟩,?_⟩,rep⟩,fun B h => unique B ⟨h.1.1.1,h.2⟩⟩
  · intro x
    obtain ⟨A,ha,eq⟩ := rank_one_test D x
    let y : selfAdjoint (Mat n) := ⟨A,ha.isHermitian⟩
    have hp : Positive y := (positiveMatrix y).mpr ha
    have p := state_positive algebra_cone hs y hp
    rw [← eq,show Matrix.trace (D*A) = (ρ y : ℂ) from rep y]
    exact Complex.zero_le_real.mpr p
  have eq := rep 1
  change Matrix.trace (D*1) = _ at eq
  rwa [mul_one,hs.1,Complex.ofReal_one] at eq

def tracePair (D : Mat n) : selfAdjoint (Mat n) →ₗ[ℝ] ℝ where
  toFun x := (Matrix.trace (D*x.val)).re
  map_add' x y := by
    change (Matrix.trace (D*(x.val+y.val))).re = _
    rw [mul_add,Matrix.trace_add,Complex.add_re]
  map_smul' t x := by
    change (Matrix.trace (D*(t • x.val))).re = t * (Matrix.trace (D*x.val)).re
    rw [mul_smul_comm,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]
    simp

theorem Represents.eq_tracePair {ρ : selfAdjoint (Mat n) →ₗ[ℝ] ℝ} {D : Mat n}
    (h : Represents ρ D) : ρ = tracePair D := by
  apply LinearMap.ext
  intro x
  change ρ x = (Matrix.trace (D*x.val)).re
  rw [h,Complex.ofReal_re]

theorem tracePair_represents {D : Mat n} (hD : D.IsHermitian) :
    Represents (tracePair D) D := by
  intro x
  have hx : x.valᴴ = x.val := x.property
  have k : star (Matrix.trace (D*x.val)) = Matrix.trace (D*x.val) := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hx,hD.eq,Matrix.trace_mul_comm]
  have t := congrArg Complex.im k
  rw [Complex.star_def,Complex.conj_im] at t
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  rw [Complex.ofReal_im]
  linarith

theorem trace_psd_nonneg {D : Mat n} (hD : D.PosSemidef) : 0 ≤ Matrix.trace D := by
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ D i i
  have e : star (Pi.single i 1 : Fin n → ℂ) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply]
  have k := hD.2 (Pi.single i 1)
  rw [e] at k
  simpa using k

theorem trace_product_nonneg {D B : Mat n} (hD : D.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (D*B) := by
  obtain ⟨M,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hD
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact trace_psd_nonneg (hB.mul_mul_conjTranspose_same M)

theorem density_state {D : Mat n} (h : Density D) : IsState Effect 1 (tracePair D) := by
  constructor
  · change (Matrix.trace (D*1)).re = 1
    rw [mul_one,h.2,Complex.one_re]
  intro x hx
  have p : x.val.PosSemidef := (positiveMatrix x).mp hx.1
  exact (Complex.nonneg_iff.mp (trace_product_nonneg h.1 p)).1

theorem state_iff_density (ρ : selfAdjoint (Mat n) →ₗ[ℝ] ℝ) :
    IsState Effect 1 ρ ↔ ∃! D : Mat n, Density D ∧ Represents ρ D := by
  refine ⟨state_density,?_⟩
  rintro ⟨D,⟨h,k⟩,_⟩
  rw [k.eq_tracePair]
  exact density_state h

def DensityBound (n : ℕ) (K : ℝ) : Prop :=
  ∀ (v : selfAdjoint (Mat n) → ℝ) (δ : ℝ), Input Effect 1 v δ →
    ∃ D : Mat n, Density D ∧ ∀ x, Effect x →
      ‖(v x : ℂ) - Matrix.trace (D*x.val)‖ ≤ K*δ

theorem density_bound_iff {K : ℝ} :
    DensityBound n K ↔ StateBound Effect (1 : selfAdjoint (Mat n)) K := by
  constructor
  · intro h v δ hv
    obtain ⟨D,hD,k⟩ := h v δ hv
    refine ⟨tracePair D,density_state hD,fun x hx => ?_⟩
    have p := k x hx
    rwa [tracePair_represents hD.1.1 x,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at p
  intro h v δ hv
  obtain ⟨ρ,hs,k⟩ := h v δ hv
  obtain ⟨D,⟨hD,rep⟩,_⟩ := state_density hs
  refine ⟨D,hD,fun x hx => ?_⟩
  rw [rep x,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact k x hx

theorem matrix_two_density : DensityBound 2 (4+8*(20009/15027)) :=
  density_bound_iff.mpr matrix_two_state

theorem matrix_three_density : DensityBound 3 (116/5) :=
  density_bound_iff.mpr matrix_three_state

theorem matrix_four_density : DensityBound 4 (1016/35) :=
  density_bound_iff.mpr matrix_four_state

theorem density_lower [NeZero n] (hn : 2 ≤ n) {K : ℝ} (h : DensityBound n K) :
    41/40 ≤ K :=
  matrix_state_lower hn (density_bound_iff.mp h)

/-- The projection comparison uses only orthogonal pairs and does not constrain
the trace or positivity of the approximating Hermitian matrix. -/
def TraceProjectionBound (n : ℕ) (c : ℝ) : Prop :=
  ∀ (w : selfAdjoint (Mat n) → ℝ) (δ : ℝ), 0 ≤ δ → w 0 = 0 →
    (∃ M, ∀ x, Sharp x → |w x| ≤ M) →
    (∀ p q, Sharp p → Sharp q → p.val*q.val = 0 → |w (p+q)-w p-w q| ≤ δ) →
    ∃ D : Mat n, D.IsHermitian ∧ ∀ p, Sharp p →
      ‖(w p : ℂ) - Matrix.trace (D*p.val)‖ ≤ c*δ

theorem trace_projection_iff {c : ℝ} :
    TraceProjectionBound n c ↔ ProjectionBound (Sharp (A := Mat n)) c := by
  constructor
  · intro h w δ hd h0 b d
    obtain ⟨D,hD,k⟩ := h w δ hd h0 b
      (fun p q hp hq eq => d p q hp hq ((sharp_sum hp hq).mpr eq))
    refine ⟨tracePair D,fun x hx => ?_⟩
    have p := k x hx
    rwa [tracePair_represents hD x,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at p
  intro h w δ hd h0 b d
  obtain ⟨ρ,k⟩ := h w δ hd h0 b
    (fun p q hp hq hpq => d p q hp hq ((sharp_sum hp hq).mp hpq))
  obtain ⟨D,⟨hD,rep⟩,_⟩ := hermitian_trace ρ
  refine ⟨D,hD,fun x hx => ?_⟩
  rw [rep x,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact k x hx

theorem projection_to_density [NeZero n] {c : ℝ} (hc : 0 ≤ c)
    (h : TraceProjectionBound n c) : DensityBound n (2*c+6) :=
  density_bound_iff.mpr (matrix_projection hc (trace_projection_iff.mp h))

theorem density_to_cone [NeZero n] {K : ℝ} (h : DensityBound n K) :
    ConeBound (@FiveRays.Bloch.psd n) K :=
  matrix_reverse (density_bound_iff.mp h)

theorem cone_to_density [NeZero n] {K : ℝ} (hk : 0 ≤ K)
    (h : ConeBound (@FiveRays.Bloch.psd n) K) : DensityBound n (4+8*K) :=
  density_bound_iff.mpr (algebra_indirect hk (restrict_matrix h))

theorem direct_density [NeZero n] (G : Expanders.MSS 4)
    (T : ∀ i, Expanders.TraceBase (selfAdjoint (Mat n)) (Fin (G.order i))) :
    DensityBound n (17*scale 16+5) :=
  density_bound_iff.mpr (algebra_state G T)

/-- An ambient real linear map is represented on Hermitian inputs only. -/
theorem hermitian_restriction (l : Mat n →ₗ[ℝ] ℝ) :
    ∃! D : Mat n, D.IsHermitian ∧ ∀ x : Mat n, x.IsHermitian →
      Matrix.trace (D*x) = (l x : ℂ) := by
  let j : selfAdjoint (Mat n) →ₗ[ℝ] Mat n :=
    { toFun := Subtype.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  obtain ⟨D,⟨hD,rep⟩,unique⟩ := hermitian_trace (l.comp j)
  exact ⟨D,⟨hD,fun x hx => rep ⟨x,hx⟩⟩,
    fun B h => unique B ⟨h.1,fun x => h.2 x.val x.property⟩⟩

def matrixEffect (x : Mat n) : Prop := x.PosSemidef ∧ (1-x).PosSemidef

theorem matrixEffect_iff (x : selfAdjoint (Mat n)) : matrixEffect x.val ↔ Effect x := by
  change FiveRays.Bloch.saCone x ∧ FiveRays.Bloch.saCone (1-x) ↔ Positive x ∧ ‖x‖ ≤ 1
  rw [← positiveMatrix,← positiveMatrix]
  apply and_congr_right
  intro h
  change 0 ≤ (1:Mat n)-x.val ↔ ‖x.val‖ ≤ 1
  rw [sub_nonneg,CStarAlgebra.norm_le_one_iff_of_nonneg _ h]

/-- Matrix-only version with both order constraints stated directly as PSD tests. -/
def MatrixDensityBound (n : ℕ) (K : ℝ) : Prop :=
  ∀ (v : Mat n → ℝ) (δ : ℝ), Input matrixEffect 1 v δ →
    ∃ D : Mat n, D.PosSemidef ∧ Matrix.trace D = 1 ∧ ∀ x, matrixEffect x →
      ‖(v x : ℂ) - Matrix.trace (D*x)‖ ≤ K*δ

theorem matrix_density_iff {K : ℝ} :
    MatrixDensityBound n K ↔ DensityBound n K := by
  constructor
  · intro h v δ hv
    let f : Mat n → ℝ := fun x => v (FiveRays.Bloch.realProjection x)
    have eq (x : selfAdjoint (Mat n)) (hx : Effect x) : f x.val = v x :=
      congrArg v (Subtype.ext (FiveRays.Bloch.fixed ((matrixEffect_iff x).mpr hx).1))
    have valid (x : Mat n) (hx : matrixEffect x) : Effect (FiveRays.Bloch.realProjection x) := by
      rw [← matrixEffect_iff,FiveRays.Bloch.fixed hx.1]
      exact hx
    have hi : Input matrixEffect 1 f δ := by
      refine ⟨fun x hx => hv.nonneg _ (valid x hx),?_,?_⟩
      · have hu : Effect (1 : selfAdjoint (Mat n)) :=
          (matrixEffect_iff _).mp (by
            change matrixEffect (1:Mat n)
            exact ⟨Matrix.PosSemidef.one,by rw [sub_self]; exact Matrix.PosSemidef.zero⟩)
        change |f (1 : selfAdjoint (Mat n)).val - 1| ≤ δ
        rw [eq _ hu]
        exact hv.near
      intro x y hx hy hxy
      unfold f
      rw [map_add]
      exact hv.defect _ _ (valid x hx) (valid y hy) (by rw [← map_add]; exact valid _ hxy)
    obtain ⟨D,p,t,d⟩ := h f δ hi
    refine ⟨D,⟨p,t⟩,fun x hx => ?_⟩
    have k := d x.val ((matrixEffect_iff x).mpr hx)
    rwa [eq x hx] at k
  intro h v δ hv
  let f := fun x : selfAdjoint (Mat n) => v x.val
  have hi : Input Effect 1 f δ :=
    ⟨fun x hx => hv.nonneg _ ((matrixEffect_iff x).mpr hx),hv.near,
      fun x y hx hy hxy => hv.defect _ _ ((matrixEffect_iff x).mpr hx)
        ((matrixEffect_iff y).mpr hy) ((matrixEffect_iff (x+y)).mpr hxy)⟩
  obtain ⟨D,⟨p,t⟩,d⟩ := h f δ hi
  refine ⟨D,p,t,fun x hx => ?_⟩
  let y : selfAdjoint (Mat n) := ⟨x,hx.1.isHermitian⟩
  exact d y ((matrixEffect_iff y).mp hx)

theorem finite_density_bounds :
    MatrixDensityBound 2 (4+8*(20009/15027)) ∧
    MatrixDensityBound 3 (116/5) ∧ MatrixDensityBound 4 (1016/35) :=
  ⟨matrix_density_iff.mpr matrix_two_density,matrix_density_iff.mpr matrix_three_density,
    matrix_density_iff.mpr matrix_four_density⟩

end ConeStability.Effects
