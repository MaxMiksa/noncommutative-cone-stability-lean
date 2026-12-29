import NoncommutativeConeStability.Tracial
import NoncommutativeConeStability.SharpRoot

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open Filter Topology
namespace ConeStability.Center.Tracial
open Spectral
variable {n : ℕ}

theorem calculus (n : ℕ) : Calculus (laws n) where
  cayley _ := cayley
  sqrt _ := positiveRoot
  decompose _ := partsRoot

theorem half {x : M n} (hx : star x=x) : ∃ y : M n, star y=y ∧ y+y=x := by
  refine ⟨(1/2 : ℝ) • x,by rw [star_smul,star_trivial,hx],?_⟩
  rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]

theorem operations (n : ℕ) : Operations (laws n) where
  toCalculus := calculus n
  half _ := half

theorem vecInj : Function.Injective (vec (n := n)) := by
  intro x y h
  ext i j
  exact congrArg (fun a : HS n => a (j,i)) h

theorem massZero {x : M n} (h : mass x=0) : x=0 := by
  obtain ⟨a,ha⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp (modPos x)
  change modulus x=star a*a at ha
  rw [mass,ha,squareTrace,sq_eq_zero_iff,norm_eq_zero] at h
  have e : a=0 := vecInj (h.trans (show 0 = vec (0 : M n) from rfl))
  apply starZero
  rw [← modSq,ha,e,star_zero,zero_mul,zero_mul]

/-- Hermitian matrices with the unnormalized Schatten one norm. -/
def Space (n : ℕ) : Type := selfAdjoint (M n)

instance : AddCommGroup (Space n) := inferInstanceAs (AddCommGroup (selfAdjoint (M n)))
instance : Module ℝ (Space n) := inferInstanceAs (Module ℝ (selfAdjoint (M n)))

def mat : Space n →ₗ[ℝ] M n where
  toFun x := (show selfAdjoint (M n) from x).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matSelf (x : Space n) : star (mat x) = mat x :=
  (show selfAdjoint (M n) from x).property

theorem matInj : Function.Injective (mat (n := n)) :=
  fun _ _ h => Subtype.ext h

instance : FiniteDimensional ℝ (Space n) := FiniteDimensional.of_injective mat matInj

def traceNorm (n : ℕ) : AddGroupNorm (Space n) where
  toFun x := mass (mat x)
  map_zero' := by rw [map_zero,massPos Matrix.PosSemidef.zero,map_zero]
  add_le' x y := triangle (mat x) (mat y)
  neg' x := massNeg (mat x)
  eq_zero_of_map_eq_zero' _ h := matInj ((massZero h).trans (map_zero mat).symm)

instance : NormedAddCommGroup (Space n) := (traceNorm n).toNormedAddCommGroup
instance : NormedSpace ℝ (Space n) where
  norm_smul_le a x := (massScale a (mat x)).le

theorem norm_eq (x : Space n) : ‖x‖ = mass (mat x) := rfl

def flatten : Space n →ₗ[ℝ] HS n where
  toFun x := vec (mat x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Hilbert (n : ℕ) : Type := LinearMap.range (flatten (n := n))
instance : NormedAddCommGroup (Hilbert n) :=
  inferInstanceAs (NormedAddCommGroup (LinearMap.range (flatten (n := n))))
instance : InnerProductSpace ℝ (Hilbert n) :=
  inferInstanceAs (InnerProductSpace ℝ (LinearMap.range (flatten (n := n))))
def incl : Space n →ₗ[ℝ] Hilbert n := flatten.rangeRestrict

theorem inner_eq (x y : Space n) : ⟪incl x,incl y⟫ = tr (mat x*mat y) := by
  exact (pairing (mat x) (mat y)).trans (by rw [matSelf])

theorem sqrtSupport {p e : M n} (hp : p.PosSemidef) (he : Projection e) (h : e*p=p) :
    e*hp.sqrt=hp.sqrt := by
  let r := hp.sqrt
  have hr : star r=r := self hp.posSemidef_sqrt
  have rp : r*r=p := hp.sqrt_mul_self
  have z : r*(r*e-r)=0 := by
    rw [mul_sub,← mul_assoc,rp]
    have pe : p*e=p := by simpa only [star_mul,self hp,he.symm] using congrArg star h
    rw [pe,sub_self]
  have t : r*e=r := by
    apply sub_eq_zero.mp
    apply starZero
    rw [star_sub,star_mul,he.symm,hr,sub_mul,mul_assoc,z,mul_zero,sub_zero]
  simpa only [star_mul,he.symm,hr] using congrArg star t

theorem partsValue {z : M n} (hz : star z=z) : ∃ a : Parts (laws n), a.value=z := by
  obtain ⟨e,p,q,he,hp,hq,ep,eq,d⟩ := jordan hz
  have t := sqrtSupport hq he.compl (by rw [sub_mul,one_mul,eq,sub_zero])
  rw [sub_mul,one_mul] at t
  refine ⟨⟨e,he,hp.sqrt,hq.sqrt,hp.posSemidef_sqrt,hq.posSemidef_sqrt,
    sqrtSupport hp he ep,sub_eq_self.mp t⟩,?_⟩
  change hp.sqrt*hp.sqrt-hq.sqrt*hq.sqrt=z
  rw [hp.sqrt_mul_self,hq.sqrt_mul_self,d]

def split (x : Space n) : Parts (laws n) := (partsValue (matSelf x)).choose
theorem splitValue (x : Space n) : (split x).value=mat x :=
  (partsValue (matSelf x)).choose_spec

def radix (x : Space n) : Space n :=
  (⟨(split x).root,Discrete.root_self _⟩ : selfAdjoint (M n))

def root (x : Space n) : Hilbert n := incl (radix x)

theorem rootSq (a : Parts (laws n)) : a.root*a.root = modulus a.value := by
  symm
  apply modUnique
  · simpa only [Discrete.root_self] using gram a.root
  · have hu : star a.u=a.u := (laws n).self a.pos
    have hv : star a.v=a.v := (laws n).self a.neg
    have t : a.u*(a.v*a.v)=0 := by rw [← mul_assoc,a.disjoint,zero_mul]
    have s : a.v*(a.u*a.u)=0 := by rw [← mul_assoc,Discrete.orth a,zero_mul]
    simp only [Parts.value,Parts.root,star_sub,star_mul,hu,hv,sub_mul,mul_sub,
      a.disjoint,Discrete.orth a,sub_zero,zero_sub,sub_neg_eq_add,add_mul,mul_add,
      mul_assoc,t,s,add_zero,zero_add,neg_zero,mul_zero]

theorem rootNorm (x : Space n) : ‖root x‖^2 = ‖x‖ := by
  rw [← real_inner_self_eq_norm_sq,root,inner_eq,norm_eq,mass]
  change tr ((split x).root*(split x).root) = _
  rw [rootSq,splitValue]

theorem rootDistance (x y : Space n) :
    sqDist (laws n) (split x).root (split y).root = ‖root x-root y‖^2 := by
  rw [← real_inner_self_eq_norm_sq,root,root,← map_sub,inner_eq,map_sub]
  rfl

theorem sharp (x y : Space n) :
    ‖root x-root y‖^2 ≤ 4 / Real.sqrt 3 * ‖x-y‖ := by
  rw [← rootDistance,norm_eq,map_sub,← splitValue x,← splitValue y]
  exact sharpRoot (operations n) (split x) (split y)

theorem rootContinuous : Continuous (root (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun y : Space n => Real.sqrt (4 / Real.sqrt 3 * ‖y-x‖))
      (𝓝 x) (𝓝 0) := by
    have c : Continuous (fun y : Space n => Real.sqrt (4 / Real.sqrt 3 * ‖y-x‖)) :=
      (continuous_const.mul (continuous_id.sub continuous_const).norm).sqrt
    simpa using c.tendsto x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun y => by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (sharp y x))

end ConeStability.Center.Tracial
