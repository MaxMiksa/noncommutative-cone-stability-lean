import NoncommutativeConeStability.Spectral
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open Matrix
namespace ConeStability.Center.Tracial
open Spectral

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

def tr : M n →+ ℝ where
  toFun x := x.trace.re
  map_zero' := by simp
  map_add' := by simp

theorem cycle (x y : M n) : tr (x*y) = tr (y*x) :=
  congrArg Complex.re (trace_mul_comm x y)

theorem trStar (x : M n) : tr (star x) = tr x := by
  change (star x).trace.re = x.trace.re
  rw [star_eq_conjTranspose, trace_conjTranspose]
  rfl

theorem trScale (r : ℝ) (x : M n) : tr (r • x) = r * tr x := by
  change (r • x).trace.re = r * x.trace.re
  simp [trace_smul, Complex.real_smul]

abbrev HS (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin n)

def vec (x : M n) : HS n := (WithLp.equiv 2 _).symm (fun i => x i.2 i.1)

theorem pairing (x y : M n) : ⟪vec x, vec y⟫ = tr (star x*y) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [real_inner_eq_re_inner ℂ, vec, tr, trace, mul_apply, RCLike.inner_apply, mul_comm]

theorem squareTrace (x : M n) : tr (star x*x) = ‖vec x‖^2 := by
  rw [← pairing, real_inner_self_eq_norm_sq]

theorem positive {x : M n} (hx : x.PosSemidef) : 0 ≤ tr x := by
  obtain ⟨a,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp hx
  exact (squareTrace a).symm ▸ sq_nonneg _

theorem product {x y : M n} (hx : x.PosSemidef) (hy : y.PosSemidef) :
    0 ≤ tr (x*y) := by
  obtain ⟨a,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp hx
  rw [mul_assoc, cycle]
  exact positive (hy.mul_mul_conjTranspose_same a)

def spec (U : unitary (M n)) : (Fin n → ℝ) →+* M n where
  toFun f := U.val * Matrix.diagonal (fun i => (f i : ℂ)) * star U.val
  map_one' := by
    simp only [Pi.one_apply,Complex.ofReal_one,diagonal_one,mul_one]
    exact U.property.2
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply,Complex.ofReal_add,← diagonal_add,mul_add,add_mul]
  map_mul' f g := by
    simp only [Pi.mul_apply, Complex.ofReal_mul, ← diagonal_mul_diagonal]
    simp only [mul_assoc, ← mul_assoc (star U.val) U.val,U.property.1,one_mul]

theorem specSelf (U : unitary (M n)) (f : Fin n → ℝ) : star (spec U f) = spec U f := by
  change star (U.val * _ * star U.val) = U.val * _ * star U.val
  rw [Matrix.star_mul,Matrix.star_mul,star_star,← mul_assoc]
  congr 2
  ext i j
  by_cases h : i = j
  · subst j; simp [star_eq_conjTranspose]
  · simp [star_eq_conjTranspose, diagonal_apply,h,Ne.symm h]

theorem specPos (U : unitary (M n)) {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) :
    (spec U f).PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨h i,rfl⟩

theorem decompose {x : M n} (h : star x = x) :
    ∃ U f, x = spec U f := by
  have hx : x.IsHermitian := h
  exact ⟨_,_,hx.spectral_theorem⟩

def modulus (x : M n) := (posSemidef_conjTranspose_mul_self x).sqrt
def mass (x : M n) := tr (modulus x)

theorem modPos (x : M n) : (modulus x).PosSemidef :=
  (posSemidef_conjTranspose_mul_self x).posSemidef_sqrt

theorem modSq (x : M n) : modulus x * modulus x = star x * x :=
  (posSemidef_conjTranspose_mul_self x).sqrt_mul_self

theorem modUnique {x d : M n} (hd : d.PosSemidef) (h : d*d = star x*x) :
    modulus x = d :=
  (modPos x).eq_of_sq_eq_sq hd (by rw [pow_two,pow_two,modSq,h])

theorem self {x : M n} (hx : x.PosSemidef) : star x = x := hx.isHermitian

theorem gram (x : M n) : (star x*x).PosSemidef := posSemidef_conjTranspose_mul_self x

theorem starZero {x : M n} (h : star x*x = 0) : x = 0 :=
  Matrix.conjTranspose_mul_self_eq_zero.mp h

theorem polar (x : M n) :
    ∃ u : M n, (1-star u*u).PosSemidef ∧ u*modulus x = x ∧ star u*x = modulus x := by
  obtain ⟨U,f,h⟩ := decompose (self (modPos x))
  let d := modulus x
  let b := spec U (fun i => (f i)⁻¹)
  have hb : star b = b := specSelf _ _
  have hd : star d = d := self (modPos x)
  have s : star x*x = d*d := (modSq x).symm
  have t : d*(b*d) = d := by
    dsimp only [d,b]
    rw [h, ← map_mul, ← map_mul]
    apply congrArg (spec U)
    funext i
    simp only [Pi.mul_apply]
    by_cases hi : f i = 0 <;> simp [hi]
  have c : b*d = d*b := by
    dsimp only [d,b]
    rw [h, ← map_mul, ← map_mul,mul_comm]
  have e : star (b*d) = b*d := by rw [Matrix.star_mul,hb,hd,c]
  have p : (b*d)*(b*d) = b*d := by rw [mul_assoc,t]
  refine ⟨x*b,?_,?_,?_⟩
  · rw [Matrix.star_mul,hb,mul_assoc,← mul_assoc (star x),s,← mul_assoc,
      ← mul_assoc, mul_assoc (b*d), ← c,p]
    have q := gram (1-b*d)
    rwa [star_sub,star_one,e,sub_mul,one_mul,mul_sub,mul_one,p,sub_self,sub_zero] at q
  · apply sub_eq_zero.mp
    rw [mul_assoc]
    apply starZero
    rw [star_sub,Matrix.star_mul,e,sub_mul,mul_assoc (b*d),mul_sub,← mul_assoc (star x),s,
      mul_assoc d d,t,sub_self,mul_zero,sub_self]
  · rw [Matrix.star_mul,hb,mul_assoc,s,← mul_assoc,c,mul_assoc,t]

theorem dual {w : M n} (hw : (1-star w*w).PosSemidef) (x : M n) :
    tr (star w*x) ≤ mass x := by
  obtain ⟨u,hu,ux,_⟩ := polar x
  have a := product ((hw.add hu).add (gram (w-u))) (modPos x)
  have eq : tr (star u*w*modulus x) = tr (star w*x) := by
    rw [← trStar,Matrix.star_mul,Matrix.star_mul,star_star,self (modPos x),
      cycle,mul_assoc,ux]
  rw [star_sub,sub_mul,mul_sub,mul_sub] at a
  simp only [add_mul,sub_mul,one_mul,map_add,map_sub,eq,mul_assoc (star w) u,ux] at a
  unfold mass
  linarith

theorem triangle (x y : M n) : mass (x+y) ≤ mass x + mass y := by
  obtain ⟨u,hu,_,e⟩ := polar (x+y)
  change tr (modulus (x+y)) ≤ _
  rw [← e,mul_add,map_add]
  exact add_le_add (dual hu _) (dual hu _)

theorem massPos {x : M n} (hx : x.PosSemidef) : mass x = tr x :=
  congrArg tr (modUnique hx (by rw [self hx]))

theorem massNeg (x : M n) : mass (-x) = mass x :=
  congrArg tr (modUnique (modPos x) (by rw [modSq,star_neg,neg_mul_neg]))

theorem massScale (r : ℝ) (x : M n) : mass (r • x) = |r| * mass x := by
  have aux (a : ℝ) (ha : 0 ≤ a) : mass (a • x) = a * mass x := by
    obtain ⟨u,hu,_,h⟩ := polar (a • x)
    obtain ⟨v,hv,_,g⟩ := polar x
    apply le_antisymm
    · change tr (modulus _) ≤ _
      rw [← h,mul_smul_comm,trScale]
      exact mul_le_mul_of_nonneg_left (dual hu x) ha
    · have t := dual hv (a • x)
      rwa [mul_smul_comm,g,trScale] at t
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h,aux r h]
  · rw [abs_of_nonpos h, ← aux (-r) (neg_nonneg.mpr h),neg_smul,massNeg]

theorem invariant {w : M n} (hw : w*w=1) (hs : star w=w) (x : M n) :
    mass (w*x*w) = mass x := by
  have pos := (modPos x).conjTranspose_mul_mul_same w
  change (star w * modulus x * w).PosSemidef at pos
  rw [hs] at pos
  have h : modulus (w*x*w) = w*modulus x*w := by
    apply modUnique pos
    simp only [Matrix.star_mul,hs,mul_assoc,← mul_assoc w w,hw,one_mul,
      ← mul_assoc (modulus x) (modulus x),modSq]
  rw [mass,h,cycle,← mul_assoc,hw,one_mul]
  rfl

theorem supported {e x : M n} (h : x*e=x) : modulus x*e=modulus x := by
  have q : star (modulus x)*(modulus x*e-modulus x)=0 := by
    rw [self (modPos x),mul_sub,← mul_assoc,modSq,mul_assoc,h,sub_self]
  apply sub_eq_zero.mp
  apply starZero
  rw [star_sub,Matrix.star_mul,sub_mul,mul_assoc,q,mul_zero,sub_zero]

theorem orthogonal {e : M n} (p : Projection e) (x : M n) :
    mass (e*x*e+(1-e)*x*(1-e)) = mass (e*x*e) + mass ((1-e)*x*(1-e)) := by
  let a := e*x*e
  let b := (1-e)*x*(1-e)
  have ae : a*e=a := by unfold a; rw [mul_assoc,p.square]
  have bf : b*(1-e)=b := by unfold b; rw [mul_assoc,p.compl.square]
  have cross {y z : M n} (hy : y*e=y) (hz : z*(1-e)=z) (hs : star z=z) : y*z=0 := by
    rw [mul_sub,mul_one] at hz
    have ze : z*e=0 := sub_eq_self.mp hz
    have sz : e*star z=0 := by simpa only [Matrix.star_mul,p.symm,star_zero] using congrArg star ze
    rw [hs] at sz
    rw [← hy,mul_assoc,sz,mul_zero]
  change mass (a+b) = mass a + mass b
  have ab : star a*b=0 := by
    have t : e*a=a := by unfold a; rw [← mul_assoc,← mul_assoc,p.square]
    have u : star a*e=star a := by simpa only [Matrix.star_mul,p.symm] using congrArg star t
    have v : e*b=0 := by unfold b; rw [← mul_assoc,← mul_assoc,mul_sub e,mul_one,p.square,
      sub_self,zero_mul,zero_mul]
    rw [← u,mul_assoc,v,mul_zero]
  have ba : star b*a=0 := by simpa only [Matrix.star_mul,star_star,star_zero] using congrArg star ab
  have cd := cross (supported ae) (supported bf) (self (modPos b))
  have dc : modulus b*modulus a=0 := by
    simpa only [Matrix.star_mul,self (modPos a),self (modPos b),star_zero] using congrArg star cd
  have h : modulus (a+b)=modulus a+modulus b := by
    apply modUnique ((modPos a).add (modPos b))
    simp only [star_add,add_mul,mul_add,ab,ba,cd,dc,modSq,zero_add,add_zero]
  rw [mass,h,map_add]
  rfl

theorem jordan {z : M n} (hz : star z=z) :
    ∃ e p q : M n, Projection e ∧ p.PosSemidef ∧ q.PosSemidef ∧
      e*p=p ∧ e*q=0 ∧ p-q=z := by
  obtain ⟨U,f,rfl⟩ := decompose hz
  let a := fun i => if 0 ≤ f i then (1 : ℝ) else 0
  let b := fun i => max (f i) 0
  let c := fun i => max (-f i) 0
  refine ⟨spec U a,spec U b,spec U c,⟨?_,specSelf _ _⟩,
    specPos U (fun _ => le_max_right _ _),specPos U (fun _ => le_max_right _ _),?_,?_,?_⟩
  · rw [← map_mul]
    apply congrArg (spec U)
    funext i
    simp only [Pi.mul_apply,a]
    split <;> simp
  · rw [← map_mul]
    apply congrArg (spec U)
    funext i
    simp only [Pi.mul_apply,a,b]
    split
    · rw [one_mul]
    · rename_i h; rw [zero_mul,max_eq_right (le_of_not_ge h)]
  · rw [← map_mul, ← map_zero (spec U)]
    apply congrArg (spec U)
    funext i
    simp only [Pi.mul_apply,Pi.zero_apply,a,c]
    split
    · rename_i h; rw [max_eq_right (neg_nonpos.mpr h),mul_zero]
    · rw [zero_mul]
  · rw [← map_sub]
    apply congrArg (spec U)
    funext i
    simp only [Pi.sub_apply,b,c]
    rcases le_total 0 (f i) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem sign {x : M n} (hx : star x=x) :
    ∃ s p q : M n, p.PosSemidef ∧ q.PosSemidef ∧ p-q=x ∧
      x*s=p+q ∧ s*x=p+q ∧ star s=s ∧ (1-s*s).PosSemidef := by
  obtain ⟨e,p,q,he,hp,hq,ep,eq,d⟩ := jordan hx
  let s := e+e-1
  have hs : star s=s := by rw [show s=e+e-1 from rfl,star_sub,star_add,he.symm,star_one]
  have sx : s*x=p+q := by
    unfold s
    rw [← d,sub_mul,add_mul,mul_sub,ep,eq,one_mul]
    abel
  refine ⟨s,p,q,hp,hq,d,?_,sx,hs,?_⟩
  · simpa only [Matrix.star_mul,star_add,hx,hs,self hp,self hq] using congrArg star sx
  · have sq : s*s=1 := by
      unfold s
      simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,he.square]
      abel
    rw [sq,sub_self]
    exact PosSemidef.zero

def laws (n : ℕ) : Laws (M n) where
  τ := tr
  N := mass
  pos := Matrix.PosSemidef
  self := self
  cyclic := cycle
  sandwich := fun h x => h.conjTranspose_mul_mul_same x
  square := gram
  positive := positive
  product := product
  normPos := massPos
  triangle := triangle
  even := massNeg
  twice x := by simpa [two_smul] using massScale 2 x
  orthogonal := orthogonal
  unitary := invariant
  dual := by
    intro w hs hp x
    rw [← hs] at hp ⊢
    simpa only [hs] using dual (w := w) (by simpa only [hs] using hp) x
  sign := sign
  H := HS n
  embed := vec
  inner := pairing

theorem cayley {u : M n} (hu : (laws n).pos u) :
    ∃ x : M n, star x=x ∧ (1+u)*x=1-u := by
  change u.PosSemidef at hu
  let U := hu.1.eigenvectorUnitary
  let f := hu.1.eigenvalues
  have h : u=spec U f := hu.1.spectral_theorem
  refine ⟨spec U (fun i => (1-f i)/(1+f i)),specSelf _ _,?_⟩
  rw [h,← map_one (spec U),← map_add,← map_mul,← map_sub]
  apply congrArg (spec U)
  funext i
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.one_apply]
  have hi : 0 ≤ f i := hu.eigenvalues_nonneg i
  exact mul_div_cancel₀ _ (by linarith : 1+f i ≠ 0)

theorem positiveRoot {p : M n} (hp : (laws n).pos p) :
    ∃ r : M n, star r=r ∧ p=r*r := by
  change p.PosSemidef at hp
  exact ⟨hp.sqrt,self hp.posSemidef_sqrt,hp.sqrt_mul_self.symm⟩

theorem partsRoot {z : M n} (hz : star z=z) : ∃ a : Parts (laws n), a.root=z := by
  obtain ⟨e,p,q,he,hp,hq,ep,eq,d⟩ := jordan hz
  exact ⟨⟨e,he,p,q,hp,hq,ep,eq⟩,d⟩

end ConeStability.Center.Tracial
