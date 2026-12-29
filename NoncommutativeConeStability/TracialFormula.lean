import NoncommutativeConeStability.TracialPower

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open Filter Topology
namespace ConeStability.Center.Tracial
open Spectral
variable {n : ℕ}

theorem trSpec (U : unitary (M n)) (f : Fin n → ℝ) : tr (spec U f) = ∑ i, f i := by
  change tr (U.val * Matrix.diagonal (fun i => (f i : ℂ)) * star U.val) = _
  rw [cycle,← mul_assoc,U.property.1,one_mul]
  change (Matrix.diagonal (fun i => (f i : ℂ))).trace.re = _
  simp [Matrix.trace_diagonal]

theorem modSpec (U : unitary (M n)) (f : Fin n → ℝ) :
    modulus (spec U f) = spec U (fun i => |f i|) := by
  apply modUnique (specPos U (fun i => abs_nonneg (f i)))
  rw [specSelf,← map_mul,← map_mul]
  apply congrArg (spec U)
  funext i
  simp only [Pi.mul_apply,← sq,sq_abs]

theorem massSpec (U : unitary (M n)) (f : Fin n → ℝ) :
    mass (spec U f) = ∑ i, |f i| := by rw [mass,modSpec,trSpec]

theorem valueRoot (a : Parts (laws n)) : a.root * modulus a.root = a.value := by
  have s : modulus a.root = a.u+a.v := by
    have hu : a.u.PosSemidef := a.pos
    have hv : a.v.PosSemidef := a.neg
    apply modUnique (hu.add hv)
    rw [Discrete.root_self]
    simp only [Parts.root,sub_mul,mul_sub,add_mul,mul_add,a.disjoint,Discrete.orth a,
      add_zero,zero_add,sub_zero,zero_sub,sub_neg_eq_add]
  rw [s]
  simp only [Parts.value,Parts.root,sub_mul,mul_add,a.disjoint,Discrete.orth a,add_zero,zero_add]
  abel

theorem rootUnique (a b : Parts (laws n)) (h : a.value=b.value) : a.root=b.root := by
  have q := sharpRoot (operations n) a b
  rw [h,sub_self,show (laws n).N 0=0 by
    change mass (0 : M n)=0
    rw [massPos Matrix.PosSemidef.zero,map_zero],mul_zero] at q
  have hs : star (a.root-b.root)=a.root-b.root := by
    rw [star_sub,Discrete.root_self,Discrete.root_self]
  have z := squareTrace (a.root-b.root)
  rw [hs] at z
  change tr ((a.root-b.root)*(a.root-b.root)) ≤ 0 at q
  have zero : ‖vec (a.root-b.root)‖^2 = 0 := le_antisymm (z ▸ q) (sq_nonneg _)
  exact sub_eq_zero.mp (vecInj ((norm_eq_zero.mp (sq_eq_zero_iff.mp zero)).trans
    (show 0 = vec (0 : M n) from rfl)))

def signed (r : ℝ) := if 0 ≤ r then Real.sqrt r else -Real.sqrt (-r)

theorem signedValue (r : ℝ) : signed r * |signed r| = r := by
  unfold signed
  split
  · rename_i h
    rw [abs_of_nonneg (Real.sqrt_nonneg _),← sq,Real.sq_sqrt h]
  · rename_i h
    rw [abs_neg,abs_of_nonneg (Real.sqrt_nonneg _),neg_mul,← sq,
      Real.sq_sqrt (neg_nonneg.mpr (le_of_not_ge h)),neg_neg]

theorem signedProduct (r : ℝ) : signed r * r = |r| * Real.sqrt |r| := by
  unfold signed
  split
  · rename_i h; rw [abs_of_nonneg h,mul_comm]
  · rename_i h; rw [abs_of_neg (lt_of_not_ge h),neg_mul,neg_mul,mul_comm]

theorem rootSpec (x : Space n) (U : unitary (M n)) (f : Fin n → ℝ)
    (h : mat x=spec U f) :
    mat (radix x) = spec U (fun i => signed (f i)) := by
  obtain ⟨b,hb⟩ := partsRoot (specSelf U (fun i => signed (f i)))
  change (split x).root = _
  rw [← hb]
  apply rootUnique
  rw [splitValue,h,← valueRoot b,hb,modSpec,← map_mul]
  apply congrArg (spec U)
  funext i
  exact (signedValue (f i)).symm

theorem powerSpec (x : Space n) (U : unitary (M n)) (f : Fin n → ℝ)
    (h : mat x=spec U f) :
    power x = ∑ i, |f i| * Real.sqrt |f i| := by
  rw [power,root,inner_eq,rootSpec x U f h,h,← map_mul,trSpec]
  exact Finset.sum_congr rfl (fun i _ => signedProduct (f i))


theorem powerTrace (x : Space n) :
    power x = tr (modulus (mat x) * (modPos (mat x)).sqrt) := by
  have e : modulus (split x).root = (modPos (mat x)).sqrt := by
    apply (modPos _).eq_of_sq_eq_sq (modPos (mat x)).posSemidef_sqrt
    rw [pow_two,modSq,Discrete.root_self,rootSq,splitValue,Matrix.PosSemidef.sq_sqrt]
  rw [power,root,inner_eq]
  change tr ((split x).root*mat x)=_
  rw [← e]
  conv_lhs => rhs; rhs; rw [← splitValue x,← valueRoot (split x)]
  rw [← mul_assoc,rootSq,splitValue]

theorem singularSum (x : M n) :
    mass x = ∑ i, Real.sqrt ((gram x).1.eigenvalues i) := by
  exact trSpec (gram x).1.eigenvectorUnitary (fun i => Real.sqrt ((gram x).1.eigenvalues i))

end ConeStability.Center.Tracial
