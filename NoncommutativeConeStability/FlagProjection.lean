import NoncommutativeConeStability.FlagProduct

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

structure Projector (A : Matrix J J ℂ) : Prop where
  adj : Aᴴ = A
  idem : A * A = A

variable {A B : Matrix J J ℂ}

omit [DecidableEq J] in
theorem Projector.pos (h : Projector A) : A.PosSemidef := by
  simpa only [h.adj,h.idem] using posSemidef_conjTranspose_mul_self A

theorem Projector.cap (h : Projector A) (w : Probe J) : evalAt w.val A ≤ 1 := by
  by_cases e : A = 0
  · simp [e]
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact (evalNorm w.property A).trans_eq (unitProjection A h.adj h.idem e).2)

omit [DecidableEq J] in
theorem Projector.diff (a : Projector A) (b : Projector B) (ab : A * B = B) :
    Projector (A-B) := by
  have ba := congrArg Matrix.conjTranspose ab
  rw [conjTranspose_mul,a.adj,b.adj] at ba
  constructor
  · rw [conjTranspose_sub,a.adj,b.adj]
  · rw [sub_mul,mul_sub,mul_sub,ab,ba,a.idem,b.idem,sub_self,sub_zero]

omit [DecidableEq J] in
theorem Projector.combine (a : Projector A) (b : Projector B) (ab : A * B = 0) :
    Projector (A+B) := by
  have ba := congrArg Matrix.conjTranspose ab
  rw [conjTranspose_mul,a.adj,b.adj,conjTranspose_zero] at ba
  constructor
  · rw [conjTranspose_add,a.adj,b.adj]
  · rw [add_mul,mul_add,mul_add,ab,ba,a.idem,b.idem,add_zero,zero_add]

structure OnSpace (U : Submodule ℂ (J → ℂ)) (A : Matrix J J ℂ) : Prop extends Projector A where
  image : ∀ x, A *ᵥ x ∈ U
  fixes : ∀ x ∈ U, A *ᵥ x = x
  kills : ∀ x, (∀ y ∈ U, star y ⬝ᵥ x = 0) → A *ᵥ x = 0

theorem projection (U : Submodule ℂ (J → ℂ)) : ∃ A, OnSpace U A := by
  let e := EuclideanSpace.equiv J ℂ
  let K := U.comap e.toLinearMap
  let f := e.toLinearMap.comp (K.subtype.comp (K.orthogonalProjection.toLinearMap.comp
    e.symm.toLinearMap))
  let A := LinearMap.toMatrix' f
  have eq (x : J → ℂ) : A *ᵥ x = f x := by
    rw [← toLin'_apply,show A = LinearMap.toMatrix' f from rfl,toLin'_toMatrix']
  have mem (x : J → ℂ) : A *ᵥ x ∈ U := by
    rw [eq]
    exact (K.orthogonalProjection (e.symm x)).property
  have fix (x : J → ℂ) (hx : x ∈ U) : A *ᵥ x = x := by
    rw [eq]
    let w : K := ⟨e.symm x,hx⟩
    change e (K.orthogonalProjection w.val).val = x
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self]; rfl
  have perp (x y : J → ℂ) (hy : y ∈ U) : star y ⬝ᵥ (A *ᵥ x) = star y ⬝ᵥ x := by
    have z := (K.mem_orthogonal _).mp
      (Submodule.sub_orthogonalProjection_mem_orthogonal (K := K) (e.symm x)) (e.symm y) hy
    rw [eq]
    rw [inner_sub_right] at z
    rw [dotProduct_comm,dotProduct_comm (star y) x]
    exact (sub_eq_zero.mp z).symm
  have dual (x y : J → ℂ) : star (A *ᵥ y) ⬝ᵥ x = star y ⬝ᵥ (A *ᵥ x) := by
    have z := congrArg star (perp y _ (mem x))
    rw [← star_dotProduct,← star_dotProduct] at z
    exact (perp x _ (mem y)).symm.trans z
  have adj : Aᴴ = A := by
    ext i j
    have k := dual (Pi.single j 1) (Pi.single i 1)
    simpa [mulVec_single,dotProduct,Pi.single_apply,conjTranspose_apply] using k
  refine ⟨A,⟨⟨adj,ext_of_mulVec_single fun i => by rw [← mulVec_mulVec,fix _ (mem _)]⟩,
    mem,fix,?_⟩⟩
  intro x h
  by_contra ne
  have z := (perp x _ (mem x)).trans (h _ (mem x))
  have t := normed ne
  rw [normal,star_smul,smul_dotProduct,dotProduct_smul,z,smul_zero,smul_zero] at t
  exact zero_ne_one t

end ConeStability.Flag
