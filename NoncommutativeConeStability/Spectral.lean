import NoncommutativeConeStability.Center
import Mathlib.Tactic.NoncommRing

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace ConeStability.Center
namespace Spectral

variable {R : Type} [Ring R] [StarRing R]
structure Projection (e : R) : Prop where
  square : e * e = e
  symm : star e = e

theorem Projection.compl {e : R} (h : Projection e) : Projection (1-e) :=
  ⟨by rw [mul_sub,mul_one,sub_mul,one_mul,h.square,sub_self,sub_zero],
   by rw [star_sub,star_one,h.symm]⟩

/-- Classical finite trace space laws. The trace denotes its real part,
and the norm function is the trace norm, not the operator norm. -/
structure Laws (R : Type) [Ring R] [StarRing R] where
  τ : R →+ ℝ
  N : R → ℝ
  pos : R → Prop
  self : ∀ {a}, pos a → star a = a
  cyclic : ∀ a b, τ (a*b) = τ (b*a)
  sandwich : ∀ {a}, pos a → ∀ x, pos (star x * a * x)
  square : ∀ x, pos (star x * x)
  positive : ∀ {x}, pos x → 0 ≤ τ x
  product : ∀ {x y}, pos x → pos y → 0 ≤ τ (x*y)
  normPos : ∀ {x}, pos x → N x = τ x
  triangle : ∀ x y, N (x+y) ≤ N x + N y
  even : ∀ x, N (-x) = N x
  twice : ∀ x, N (x+x) = 2*N x
  orthogonal : ∀ {e}, Projection e → ∀ x,
    N (e*x*e+(1-e)*x*(1-e)) = N (e*x*e) + N ((1-e)*x*(1-e))
  unitary : ∀ {w}, w*w = 1 → star w = w → ∀ x, N (w*x*w) = N x
  dual : ∀ {w}, star w = w → pos (1-w*w) → ∀ x, τ (w*x) ≤ N x
  sign : ∀ {x}, star x = x → ∃ s p n, pos p ∧ pos n ∧ p-n=x ∧
    x*s=p+n ∧ s*x=p+n ∧ star s=s ∧ pos (1-s*s)
  H : Type
  [group : NormedAddCommGroup H]
  [space : InnerProductSpace ℝ H]
  embed : R → H
  inner : ∀ x y, ⟪embed x,embed y⟫ = τ (star x*y)

variable (L : Laws R)

structure Parts (L : Laws R) where
  e : R
  P : Projection e
  u : R
  v : R
  pos : L.pos u
  neg : L.pos v
  left : e*u=u
  right : e*v=0

namespace Parts
variable {L} (a : Parts L)
def value := a.u*a.u-a.v*a.v
def root := a.u-a.v

theorem supp : a.u*a.e = a.u := by
  simpa only [star_mul,L.self a.pos,a.P.symm] using congrArg star a.left

theorem outside : a.v*a.e = 0 := by
  simpa only [star_mul,L.self a.neg,a.P.symm,star_zero] using congrArg star a.right

theorem negSupp : (1-a.e)*a.v = a.v := by rw [sub_mul,one_mul,a.right,sub_zero]

theorem disjoint : a.u*a.v = 0 := by
  exact (congrArg (· * a.v) a.supp.symm).trans (by rw [mul_assoc,a.right,mul_zero])

def flip : Parts L where
  e := 1-a.e
  P := a.P.compl
  u := a.v
  v := a.u
  pos := a.neg
  neg := a.pos
  left := a.negSupp
  right := by rw [sub_mul,one_mul,a.left,sub_self]

theorem negValue : a.flip.value = -a.value := by simp [flip,value]
theorem compression : a.e*a.value*a.e = a.u*a.u := by
  rw [value,mul_sub,← mul_assoc,← mul_assoc,a.left,a.right,zero_mul,sub_zero,
    mul_assoc,a.supp]
end Parts

theorem Laws.compress {e : R} (p : Projection e) (x : R) :
    L.τ (e*x*e) = L.τ (e*x) := by rw [L.cyclic (e*x),← mul_assoc,p.square]

theorem Laws.squareOf {u : R} (h : L.pos u) : L.pos (u*u) := by
  simpa only [L.self h] using L.square u

theorem Laws.block {e x : R} (p : Projection e) (h : L.pos x) : L.pos (e*x*e) := by
  simpa only [p.symm] using L.sandwich h e

def signData {u v : R} (hu : L.pos u) (hv : L.pos v) :
    SignTest L.τ u v (L.N (u*u-v*v)) := by
  have h : star (u-v) = u-v := by rw [star_sub,L.self hu,L.self hv]
  apply Classical.choice
  obtain ⟨s,p,n,hp,hn,eq,a,b,hs,pos⟩ := L.sign h
  exact ⟨⟨s,p,n,eq,a,b,L.cyclic,L.product hp hv,L.product hn hu,L.dual hs pos _⟩⟩

theorem splitTrace {e : R} (p : Projection e) (u : R) :
    L.τ (e*(u*u)) = L.τ ((e*u*e)*(e*u*e)) + L.τ (e*(u*((1-e)*u))) := by
  have h : (e*u*e)*(e*u*e) = e*(u*(e*u))*e := by
    simp only [mul_assoc,show e*(e*(u*e))=e*(u*e) by rw [← mul_assoc,p.square]]
  rw [h,L.compress p,← map_add]
  congr 1
  noncomm_ring

theorem crossing {e f : R} (_p : Projection e) (_q : Projection f) (u : R) :
    L.τ (e*(u*(f*u))) = L.τ (f*(u*(e*u))) := by
  rw [← mul_assoc, L.cyclic (e*u),mul_assoc]

theorem crossingPos {e f u : R} (p : Projection e) (q : Projection f) (hu : L.pos u) :
    L.pos (e*(u*(f*u))*e) := by
  have h := L.square (f*u*e)
  rw [star_mul,star_mul,p.symm,L.self hu,q.symm] at h
  simpa only [mul_assoc,show f*(f*(u*e))=f*(u*e) by rw [← mul_assoc,q.square]] using h

variable {L}
def sqDist (L : Laws R) (u v : R) := L.τ ((u-v)*(u-v))
def leak (L : Laws R) (e v : R) := L.τ (e*(v*v))
def diagonal (L : Laws R) (e d : R) := L.N (e*d*e)

def corner (a b : Parts L) : CornerData R (sqDist L a.u b.u)
    (diagonal L a.e (a.value-b.value)) (leak L (1-a.e) b.u) (leak L a.e b.v) where
  trace := L.τ
  a := a.u
  b := a.e*b.u*a.e
  squareError := L.N (a.u*a.u - (a.e*b.u*a.e)*(a.e*b.u*a.e))
  off := L.τ (a.e*(b.u*((1-a.e)*b.u)))
  signTest := signData L a.pos (L.block a.P b.pos)
  traceNorm := L.N
  subadd := L.triangle
  main := a.e*(a.value-b.value)*a.e
  wrongSign := -(a.e*(b.v*b.v)*a.e)
  crossing := a.e*(b.u*((1-a.e)*b.u))*a.e
  identity := by
    rw [mul_sub,sub_mul,a.compression]
    unfold Parts.value
    have h : (a.e*b.u*a.e)*(a.e*b.u*a.e) = a.e*(b.u*(a.e*b.u))*a.e := by
      simp only [mul_assoc,show a.e*(a.e*(b.u*a.e))=a.e*(b.u*a.e) by rw [← mul_assoc,a.P.square]]
    rw [h]
    noncomm_ring
  value := rfl
  mainNorm := rfl
  wrongNorm := (L.even _).trans ((L.normPos (L.block a.P (L.squareOf b.neg))).trans (L.compress a.P _))
  crossingNorm := (L.normPos (crossingPos L a.P a.P.compl b.pos)).trans (L.compress a.P _)
  full := b.u
  distance := rfl
  supported := by
    rw [← mul_assoc,← mul_assoc,a.supp,L.cyclic (a.u*b.u),← mul_assoc,a.left]
  blocks := by
    have h := splitTrace L a.P b.u
    unfold leak
    rw [sub_mul 1 a.e (b.u*b.u),one_mul,map_sub]
    linarith
  remainder := (1-a.e)*b.u*(1-a.e)
  outside := by
    have h := splitTrace L a.P.compl b.u
    rw [sub_sub_cancel,← crossing L a.P a.P.compl] at h
    exact h.trans (add_comm _ _)
  squarePos := L.positive (L.squareOf (L.block a.P.compl b.pos))

def same (a b : Parts L) := sqDist L a.u b.u + sqDist L a.v b.v

theorem sameSymm (a b : Parts L) : same b a = same a b := by
  unfold same sqDist
  rw [← neg_sub a.u b.u,← neg_sub a.v b.v,neg_mul_neg,neg_mul_neg]

def blocks (a b : Parts L) : Blocks (same a b) (L.N (a.value-b.value)) where
  pos := sqDist L a.u b.u
  neg := sqDist L a.v b.v
  left := diagonal L a.e (a.value-b.value)
  right := diagonal L (1-a.e) (a.value-b.value)
  alpha := leak L (1-a.e) b.u
  beta := leak L a.e b.v
  split := rfl
  algebra := R
  positive := corner a b
  negative := by
    have h := corner a.flip b.flip
    rw [Parts.negValue, Parts.negValue,neg_sub_neg,show b.value-a.value = -(a.value-b.value) by abel] at h
    simp only [diagonal,Parts.flip,sub_sub_cancel,mul_neg,neg_mul,L.even] at h
    exact h
  normOne := L.N
  triangle := L.triangle
  diff := a.value-b.value
  reflected := (a.e-(1-a.e))*(a.value-b.value)*(a.e-(1-a.e))
  original := rfl
  invariant := by
    apply L.unitary
    · simp only [sub_mul,mul_sub,one_mul,mul_one,a.P.square,sub_self,zero_sub,
        sub_zero,sub_neg_eq_add,add_sub_cancel]
      abel
    · rw [star_sub,a.P.symm,a.P.compl.symm]
  diagonalSum := by
    let x := a.value-b.value
    let y := a.e*x*a.e+(1-a.e)*x*(1-a.e)
    have h : x+(a.e-(1-a.e))*x*(a.e-(1-a.e)) = y+y := by
      unfold y
      noncomm_ring
    rw [h,L.twice,L.orthogonal a.P]
    rfl

def mixed (a b : Parts L) :
    MixedPair (2*L.τ (a.u*b.u)) (leak L b.e a.u) (leak L a.e b.u) where
  space := L.H
  add := L.group
  ip := L.space
  u := L.embed (a.u*b.e)
  v := L.embed (a.e*b.u)
  first := by
    letI := L.group
    letI := L.space
    rw [← real_inner_self_eq_norm_sq,L.inner,star_mul,b.P.symm,L.self a.pos,
      ← mul_assoc, mul_assoc b.e a.u a.u,L.compress b.P]
    rfl
  second := by
    letI := L.group
    letI := L.space
    rw [← real_inner_self_eq_norm_sq,L.inner,star_mul,a.P.symm,L.self b.pos,
      ← mul_assoc,mul_assoc b.u a.e a.e,a.P.square,L.cyclic (b.u*a.e) b.u,
      ← mul_assoc,L.cyclic (b.u*b.u)]
    rfl
  product := by
    rw [L.inner,star_mul,b.P.symm,L.self a.pos,← mul_assoc,mul_assoc b.e a.u a.e,
      a.supp,mul_assoc,L.cyclic b.e,mul_assoc,b.supp]

def eval (L : Laws R) (e : R) : R →+ ℝ where
  toFun x := L.τ (e*x)
  map_zero' := by simp
  map_add' x y := by rw [mul_add,map_add]

theorem diffContract (a b : Parts L) : L.pos (1-(a.e-b.e)*(a.e-b.e)) := by
  have eq : 1-(a.e-b.e)*(a.e-b.e) = star (1-a.e-b.e)*(1-a.e-b.e) := by
    rw [star_sub,star_sub,star_one,a.P.symm,b.P.symm]
    simp only [mul_sub,sub_mul,one_mul,mul_one,a.P.square,b.P.square]
    abel
  rw [eq]
  exact L.square _

def backward (a b : Parts L) : Blocks (same a b) (L.N (a.value-b.value)) :=
  { blocks b a with
    split := (sameSymm a b).symm
    original := by
      change L.N (b.value-a.value) = _
      rw [← neg_sub,L.even]
    invariant := (blocks b a).invariant.trans (by rw [← neg_sub a.value b.value,L.even]) }

def projTest (a b : Parts L) : ProjectionTest (leak L (1-a.e) b.u) (leak L a.e b.v)
    (leak L (1-b.e) a.u) (leak L b.e a.v) (L.N (a.value-b.value)) where
  algebra := R
  e := eval L a.e
  h := eval L b.e
  xp := a.u*a.u
  xn := a.v*a.v
  yp := b.u*b.u
  yn := b.v*b.v
  eNeg := by change L.τ _ = _; rw [← mul_assoc,a.right,zero_mul,map_zero]
  hNeg := by change L.τ _ = _; rw [← mul_assoc,b.right,zero_mul,map_zero]
  first := by
    change L.τ ((1-a.e)*(b.u*b.u)) = L.τ (b.e*(b.u*b.u))-L.τ (a.e*(b.u*b.u))
    rw [sub_mul,one_mul,map_sub,← mul_assoc b.e,b.left]
  second := rfl
  third := by
    change L.τ ((1-b.e)*(a.u*a.u)) = L.τ (a.e*(a.u*a.u))-L.τ (b.e*(a.u*a.u))
    rw [sub_mul,one_mul,map_sub,← mul_assoc a.e,a.left]
  fourth := rfl
  dual := by
    have h := L.dual (show star (a.e-b.e)=a.e-b.e by rw [star_sub,a.P.symm,b.P.symm])
      (diffContract a b) (a.value-b.value)
    rw [sub_mul,map_sub] at h
    exact h

def tests (a b : Parts L) :
    TraceTests (sqDist L a.root b.root) (L.N (a.value-b.value)) where
  same := same a b
  forward := blocks a b
  backward := backward a b
  mixed₁ := 2*L.τ (a.u*b.v)
  mixed₂ := 2*L.τ (b.u*a.v)
  expand := by
    simp only [same,sqDist,Parts.root,sub_mul,mul_sub,map_sub,a.disjoint,b.disjoint,
      map_zero,L.cyclic a.v a.u,L.cyclic b.v b.u,L.cyclic b.v a.u,L.cyclic a.v b.u]
    ring
  test := projTest a b
  young₁ := mixed a b.flip
  young₂ := mixed b a.flip

theorem signedSquareRoot (a b : Parts L) :
    sqDist L a.root b.root ≤ 4*L.N (a.value-b.value) :=
  signedRootEstimate (tests a b)

/-- The analytic data of a finite trace layer: the trace power, its
directional derivative, existence of a minimum, and spectral truncation.
All bounded tests are constructed in a common tracial algebra. -/
structure Layer (V X H D : Type*) [Fintype V] [NormedAddCommGroup X]
    [NormedAddCommGroup H] [NormedAddCommGroup D] [NormedSpace ℝ D] where
  algebra : Type
  [ring : Ring algebra]
  [star : StarRing algebra]
  laws : Laws algebra
  inc : D →+ X
  dense : DenseRange inc
  root : D → H
  power : D → ℝ
  bounded : Set D
  pairing : bounded → H →+ ℝ
  separates : ∀ z, (∀ u, pairing u z = 0) → z = 0
  derivative : ∀ x (u : bounded), HasDerivAt (fun t : ℝ => power (x + t • (u : D)))
    (pairing u (root x)) 0
  minimum : ∀ x : V → D, ∃ c : D, ∀ d : D,
    ∑ v, power (x v - c) ≤ ∑ v, power (x v - d)
  square : ∀ x, ‖root x‖ ^ 2 = ‖inc x‖
  cut : D → ℕ → Parts laws
  rootLimit : ∀ x y, Tendsto (fun n => sqDist laws (cut x n).root (cut y n).root)
    atTop (𝓝 (‖root x - root y‖ ^ 2))
  normLimit : ∀ x y, Tendsto (fun n => laws.N ((cut x n).value - (cut y n).value))
    atTop (𝓝 ‖inc (x-y)‖)

def Layer.toPower {V X H D : Type*} [Fintype V] [NormedAddCommGroup X]
    [NormedAddCommGroup H] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (T : Layer V X H D) : TracePower V X H D where
  inc := T.inc
  dense := T.dense
  root := T.root
  power := T.power
  bounded := T.bounded
  pairing := T.pairing
  separates := T.separates
  derivative := T.derivative
  minimum := T.minimum
  square := T.square
  tests x y := by
    letI := T.ring
    letI := T.star
    exact {
      sq := fun n => sqDist T.laws (T.cut x n).root (T.cut y n).root
      delta := fun n => T.laws.N ((T.cut x n).value - (T.cut y n).value)
      tests := fun n => tests (T.cut x n) (T.cut y n)
      sqLimit := T.rootLimit x y
      normLimit := T.normLimit x y }

end Spectral
end ConeStability.Center
