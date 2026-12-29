import NoncommutativeConeStability.TracialLayer
import NoncommutativeConeStability.Density

noncomputable section
namespace ConeStability.Center.Tracial
open scoped Matrix.L2OpNorm ComplexOrder
open Trees
variable {n : ℕ}

theorem contract_iff (w : Mat n) : ‖w‖ ≤ 1 ↔ (1-star w*w).PosSemidef := by
  letI := Effects.densityMatrixAlgebra n
  have hs : star (1-star w*w)=1-star w*w := by rw [star_sub,star_one,star_mul,star_star]
  rw [← sq_le_one_iff₀ (norm_nonneg w),sq,← CStarRing.norm_star_mul_self,
    CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg w),← sub_nonneg]
  exact positiveMatrix ⟨_,hs⟩

theorem witness (x : Space n) :
    ∃ w : selfAdjoint (Mat n), ‖w‖ ≤ 1 ∧ tr (mat x*w.val)=‖x‖ := by
  let a := split x
  let s := a.e+a.e-1
  have hs : star s=s := by unfold s; rw [star_sub,star_one,star_add,a.P.symm]
  refine ⟨⟨s,hs⟩,?_,?_⟩
  · change ‖s‖ ≤ 1
    rw [contract_iff,hs]
    have sq : s*s=1 := by
      unfold s
      simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,a.P.square]
      abel
    rw [sq,sub_self]
    exact Matrix.PosSemidef.zero
  · change tr (mat x*s)=mass (mat x)
    rw [← splitValue x,mass,← rootSq]
    have h : a.value*s=a.root*a.root := by
      unfold s
      simp only [Spectral.Parts.value,Spectral.Parts.root,sub_mul,mul_sub,mul_add,
        mul_one,mul_assoc,a.supp,a.outside,a.disjoint,Spectral.Discrete.orth a,mul_zero]
      abel
    exact congrArg tr h

def functional (x : Space n) : selfAdjoint (Mat n) →L[ℝ] ℝ :=
  letI := finiteSelf (Mat n)
  LinearMap.toContinuousLinearMap (Effects.tracePair (mat x))

theorem functional_apply (x : Space n) (w : selfAdjoint (Mat n)) :
    functional x w = tr (mat x*w.val) := rfl

theorem norm_functional (x : Space n) : ‖functional x‖ = ‖x‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro w hw
    have h : ‖w.val‖ ≤ 1 := hw.le
    have k := (contract_iff w.val).mp h
    have hw' : star w.val=w.val := w.property
    have p := dual k (mat x)
    have q := dual k (-mat x)
    rw [hw'] at p
    rw [hw',mul_neg,map_neg,massNeg] at q
    rw [functional_apply,Real.norm_eq_abs,cycle,norm_eq]
    exact abs_le.mpr ⟨neg_le.mp q,p⟩
  · obtain ⟨w,hw,h⟩ := witness x
    have b := (functional x).le_opNorm_of_le hw
    rwa [functional_apply,h,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_one] at b

def dualMap (n : ℕ) : Space n →ₗᵢ[ℝ] (selfAdjoint (Mat n) →L[ℝ] ℝ) where
  toFun := functional
  map_add' x y := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.add_apply,functional_apply,map_add,add_mul]
  map_smul' r x := by
    apply ContinuousLinearMap.ext
    intro w
    change functional (r • x) w=r*functional x w
    rw [functional_apply,functional_apply,map_smul,smul_mul_assoc,trScale]
  norm_map' := norm_functional

theorem dualSurjective (n : ℕ) : Function.Surjective (dualMap n) := by
  intro f
  obtain ⟨D,⟨hD,h⟩,_⟩ := Effects.hermitian_trace f.toLinearMap
  refine ⟨(⟨D,hD⟩ : selfAdjoint (Mat n)),?_⟩
  apply ContinuousLinearMap.ext
  intro w
  exact (congrArg (fun g : selfAdjoint (Mat n) →ₗ[ℝ] ℝ => g w) h.eq_tracePair).symm

def dualEquiv (n : ℕ) : Space n ≃ₗᵢ[ℝ] (selfAdjoint (Mat n) →L[ℝ] ℝ) :=
  LinearIsometryEquiv.ofSurjective (dualMap n) (dualSurjective n)

theorem dualEquiv_apply (x : Space n) (w : selfAdjoint (Mat n)) :
    dualEquiv n x w = tr (mat x*w.val) := rfl

def tower (n : ℕ) : HJX (Space n) (Space n) (fun _ => Space n) where
  embed := id
  iso := isometry_id
  retract := id
  left _ := rfl
  contract _ _ := le_rfl
  layer _ := id
  isometric _ := isometry_id
  nested _ _ _ := Set.Subset.rfl
  dense := Function.Surjective.denseRange (fun x => ⟨⟨0,x⟩,rfl⟩)

def base (n : ℕ) (V : Type) [Fintype V] :
    Expanders.TraceBase (selfAdjoint (Mat n)) V where
  corner _ := Space n
  ambient _ := Space n
  layer _ _ := Space n
  hilbert _ _ := Hilbert n
  domain _ _ := Space n
  j _ := dualEquiv n
  iso _ := (dualEquiv n).isometry
  supported p v := (dualEquiv n).surjective (p v)
  tower _ := tower n
  power _ _ := layer V n

theorem regularity (n : ℕ) (V : Type) [Fintype V] :
    Improved.regularity (base n V) := fun _ _ => smooth V n

end ConeStability.Center.Tracial
