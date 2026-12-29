import NoncommutativeConeStability.Spectral

noncomputable section
namespace ConeStability.Center.Spectral
open scoped RealInnerProductSpace
variable {R : Type} [Ring R] [StarRing R] {L : Laws R}

/-- Elementary spectral operations used in the discrete proof. -/
structure Calculus (L : Laws R) : Prop where
  cayley : ∀ u, L.pos u → ∃ x, star x = x ∧ (1+u)*x = 1-u
  sqrt : ∀ p, L.pos p → ∃ r, star r = r ∧ p = r*r
  decompose : ∀ z, star z = z → ∃ a : Parts L, a.root = z

namespace Discrete

def weight (L : Laws R) (p A u : R) := L.τ (p*(A*u*star A))
def mass (L : Laws R) (A u : R) := L.τ (A*u*star A)
def reserve (L : Laws R) (A u : R) := mass L (A*(1+u)) u

theorem weight_pos {p u : R} (hp : L.pos p) (hu : L.pos u) (A : R) :
    0 ≤ weight L p A u := by
  apply L.product hp
  simpa using L.sandwich hu (star A)

theorem reserve_pos {u : R} (hu : L.pos u) (A : R) : 0 ≤ reserve L A u := by
  apply L.positive
  simpa using L.sandwich hu (star (A*(1+u)))

structure Transform (u x : R) : Prop where
  self : star x = x
  right : (1+u)*x = 1-u
  left : x*(1+u) = 1-u

theorem transform (F : Calculus L) {u : R} (h : L.pos u) :
    ∃ x, Transform u x := by
  obtain ⟨x,s,e⟩ := F.cayley u h
  exact ⟨x,s,e,by simpa only [star_mul,star_add,star_sub,star_one,s,L.self h] using congrArg star e⟩

variable {u v x y : R}

theorem Transform.comm (h : Transform u x) : u*x = x*u := by
  have e := h.right.trans h.left.symm
  rwa [add_mul,one_mul,mul_add,mul_one,add_right_inj] at e

theorem Transform.drop (h : Transform u x) :
    u - x*u*x = (1-x)*(1-x) := by
  have e : u + x*u = 1-x := by
    rw [← h.comm]
    have d := h.right
    rw [add_mul,one_mul] at d
    apply eq_sub_iff_add_eq.mpr
    rw [add_assoc,add_comm (u*x),d,add_sub_cancel]
  calc
    _ = (u+x*u)*(1-x) := by rw [mul_sub,mul_one,add_mul,h.comm]; abel
    _ = _ := by rw [e]

theorem weight_drop (h : Transform u x) (p A : R) :
    weight L p A u - weight L p (A*x) u = weight L p A ((1-x)*(1-x)) := by
  unfold weight
  rw [← map_sub,← mul_sub,star_mul,h.self,← h.drop,mul_sub A,sub_mul,mul_sub p]
  simp only [mul_assoc,mul_sub]

theorem reserve_drop (h : Transform u x) (hu : L.pos u) (A : R) :
    reserve L A u - reserve L (A*x) u = 4*mass L A (u*u) := by
  unfold reserve mass
  rw [mul_assoc A x,h.left,star_mul,star_mul,star_add,star_sub,star_one,L.self hu,← map_sub]
  have eq : A*(1+u)*u*((1+u)*star A)-A*(1-u)*u*((1-u)*star A) =
      (A*(u*u)*star A+A*(u*u)*star A)+(A*(u*u)*star A+A*(u*u)*star A) := by noncomm_ring
  rw [eq,map_add,map_add]
  ring

theorem cross_drop (h : Transform u x) (g : Transform v y) {D : R}
    (eq : u*D*v = u*u*v+u*v*v) :
    (1-x)*D*(1-y) = (u*v-x*u*v*y)+(u*v-x*u*v*y) := by
  have hx : 1-x = (1+x)*u := by
    have e := h.left
    rw [mul_add,mul_one] at e
    rw [add_mul,one_mul]
    exact sub_eq_iff_eq_add.mpr (by rw [add_assoc, add_comm (x*u),e,add_sub_cancel])
  have hy : 1-y = v*(1+y) := by
    have e := g.right
    rw [add_mul,one_mul] at e
    rw [mul_add,mul_one]
    exact sub_eq_iff_eq_add.mpr (by rw [add_assoc, add_comm (v*y),e,add_sub_cancel])
  calc
    _ = (1+x)*(u*D*v)*(1+y) := by rw [hx,hy]; simp only [mul_assoc]
    _ = (1-x)*u*v*(1+y) + (1+x)*u*v*(1-y) := by
      rw [eq, mul_add (1+x) (u*u*v), add_mul, hx, hy]
      simp only [mul_assoc]
    _ = _ := by noncomm_ring

theorem trace_cs (L : Laws R) (a b : R) :
    L.τ (a*b) ^ 2 ≤ L.τ (a*star a) * L.τ (star b*b) := by
  letI := L.group
  letI := L.space
  have h := real_inner_mul_inner_self_le (L.embed (star a)) (L.embed b)
  simpa only [L.inner,star_star,pow_two] using h


variable {K : R}

theorem cs_contraction (hs : star K = K) (hc : L.pos (1-K*K)) (a b : R) :
    L.τ (K*a*b) ^ 2 ≤ L.τ (a*star a) * L.τ (star b*b) := by
  apply (trace_cs L (K*a) b).trans
  apply mul_le_mul_of_nonneg_right _ (L.positive (L.square b))
  have j := L.positive (L.sandwich hc a)
  rw [mul_sub, mul_one,sub_mul,map_sub,← mul_assoc _ K K,mul_assoc (star a*K)] at j
  rw [star_mul,hs,L.cyclic (K*a),L.cyclic a,mul_assoc (star a)]
  simp only [mul_assoc] at j
  linarith

theorem young {a b z P N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a*b = 1)
    (hp : 0 ≤ P) (hn : 0 ≤ N) (h : z^2 ≤ P*N) : 2*|z| ≤ a*P+b*N := by
  have g : a*P*(b*N) = P*N := by rw [mul_mul_mul_comm,e,one_mul]
  have f : 0 ≤ a*P+b*N := by positivity
  nlinarith [sq_nonneg (a*P-b*N),sq_abs z]

theorem weighted (F : Calculus L) (hs : star K = K) (hc : L.pos (1-K*K))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a*b = 1)
    {p : R} (hp : L.pos p) (A B : R) (sa : star A = A) (sb : star B = B) :
    2 * |L.τ (K*A*p*star B)| ≤ a*weight L p A 1 + b*weight L p B 1 := by
  have hu : L.pos 1 := by simpa using L.square 1
  apply young ha hb e (weight_pos hp hu A) (weight_pos hp hu B)
  obtain ⟨r,h,hr⟩ := F.sqrt p hp
  rw [hr]
  have c := cs_contraction hs hc (A*r) (r*star B)
  rw [star_mul,star_mul,star_star,h] at c
  unfold weight
  rw [mul_one,mul_one]
  have t (x : R) (sx : star x = x) : L.τ (r*r*(x*star x)) = L.τ (x*r*(r*star x)) := by
    rw [sx,← mul_assoc,L.cyclic (r*r*x)]
    simp only [mul_assoc]
  rw [t A sa,t B sb]
  simp only [mul_assoc] at c ⊢
  exact c

def budget (L : Laws R) (p n A u : R) (a b : ℝ) :=
  a*weight L p A u + b*weight L n A u

theorem step (F : Calculus L) (hs : star K = K) (hc : L.pos (1-K*K))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a*b = 1)
    {p n : R} (hp : L.pos p) (hn : L.pos n)
    (h : Transform u x) (g : Transform v y)
    (eq : u*(p-n)*v = u*u*v+u*v*v) (A B : R) (sa : star (A*(1-x)) = A*(1-x)) (sb : star (B*(1-y)) = B*(1-y)) :
    4*L.τ (K*A*u*v*star B) - budget L p n A u a b - budget L p n B v b a ≤
    4*L.τ (K*(A*x)*u*v*star (B*y)) - budget L p n (A*x) u a b - budget L p n (B*y) v b a := by
  have w := weighted F hs hc ha hb e hp (A*(1-x)) (B*(1-y)) sa sb
  have z := weighted F hs hc hb ha (by rwa [mul_comm]) hn (A*(1-x)) (B*(1-y)) sa sb
  have dr (d : R) {w t : R} (T : Transform w t) (S : R) :
      weight L d (S*(1-t)) 1 = weight L d S w-weight L d (S*t) w := by
    rw [weight_drop T]
    simp only [weight,star_mul,star_sub,star_one,T.self,mul_one,mul_assoc]
  rw [dr _ h,dr _ g] at w z
  have eq' : L.τ (K*(A*(1-x))*p*star (B*(1-y)))-L.τ (K*(A*(1-x))*n*star (B*(1-y))) =
      2*(L.τ (K*A*u*v*star B)-L.τ (K*(A*x)*u*v*star (B*y))) := by
    rw [← map_sub,two_mul,← map_sub,← map_add,star_mul,star_mul,star_sub,star_one,g.self]
    congr 1
    have t := congrArg (fun z => K*A*z*star B) (cross_drop h g eq)
    dsimp only at t
    simp only [sub_mul,mul_sub,add_mul,mul_add,mul_assoc] at t ⊢
    rw [← t]
    abel
  unfold budget
  linarith only [w,z,eq',le_abs_self (L.τ (K*(A*(1-x))*p*star (B*(1-y)))), neg_le_abs (L.τ (K*(A*(1-x))*n*star (B*(1-y))))]

theorem tail (hs : star K = K) (hc : L.pos (1-K*K))
    (hu : L.pos u) (hv : L.pos v) (A B : R) :
    2*L.τ (K*A*u*v*star B) ≤ mass L A (u*u) + mass L B (v*v) := by
  have c := cs_contraction hs hc (A*u) (v*star B)
  rw [star_mul,star_mul,star_star,L.self hu,L.self hv] at c
  unfold mass
  simp only [mul_assoc] at c ⊢
  have p := L.positive (L.sandwich (L.squareOf hu) (star A))
  have q := L.positive (L.sandwich (L.squareOf hv) (star B))
  simp only [star_star,mul_assoc] at p q
  nlinarith [sq_nonneg (L.τ (A*(u*(u*star A)))-L.τ (B*(v*(v*star B))))]

theorem cross (F : Calculus L) (hs : star K = K) (hc : L.pos (1-K*K))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a*b = 1)
    {p n : R} (hp : L.pos p) (hn : L.pos n) (hu : L.pos u) (hv : L.pos v)
    (eq : u*(p-n)*v = u*u*v+u*v*v) :
    4*L.τ (K*u*v) ≤ (a*L.τ (p*u)+b*L.τ (n*u)) + (b*L.τ (p*v)+a*L.τ (n*v)) := by
  obtain ⟨x,h⟩ := transform F hu
  obtain ⟨y,g⟩ := transform F hv
  let d (i : ℕ) := 4*L.τ (K*x^i*u*v*star (y^i)) - budget L p n (x^i) u a b -
    budget L p n (y^i) v b a
  let r (i : ℕ) := reserve L (x^i) u + reserve L (y^i) v
  have inc (i : ℕ) : d i ≤ d (i+1) := by
    simp only [d,pow_succ]
    apply step F hs hc ha hb e hp hn h g eq
    · rw [star_mul,star_pow,star_sub,star_one,h.self,sub_mul,mul_sub,mul_one,one_mul,
        ← pow_succ',← pow_succ]
    · rw [star_mul,star_pow,star_sub,star_one,g.self,sub_mul,mul_sub,mul_one,one_mul,
        ← pow_succ',← pow_succ]
  have bound (i : ℕ) : 2*d 0 ≤ r i - r (i+1) := by
    have m := monotone_nat_of_le_succ inc (Nat.zero_le i)
    have j := tail hs hc hu hv (x^i) (y^i)
    unfold r
    rw [pow_succ,pow_succ]
    have bx : 0 ≤ budget L p n (x^i) u a b := add_nonneg
      (mul_nonneg ha (weight_pos hp hu _)) (mul_nonneg hb (weight_pos hn hu _))
    have by' : 0 ≤ budget L p n (y^i) v b a := add_nonneg
      (mul_nonneg hb (weight_pos hp hv _)) (mul_nonneg ha (weight_pos hn hv _))
    change d 0 ≤ 4*L.τ (K*x^i*u*v*star (y^i)) - _ - _ at m
    linarith only [m,j,bx,by',reserve_drop (L:=L) h hu (x^i),reserve_drop (L:=L) g hv (y^i)]
  have z : d 0 ≤ 0 := by
    by_contra! bad
    obtain ⟨i,hi⟩ := exists_nat_gt (r 0 / (2*d 0))
    rw [div_lt_iff₀ (by positivity : 0 < 2*d 0)] at hi
    have nn : 0 ≤ r i := add_nonneg (reserve_pos hu _) (reserve_pos hv _)
    have sum : ∀ j : ℕ, j*(2*d 0) ≤ r 0 - r j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => push_cast; linarith only [ih,bound j]
    linarith only [hi,nn,sum i]
  simp only [d,pow_zero,budget,weight,star_one,one_mul,mul_one] at z
  linarith only [z]

end Discrete
end ConeStability.Center.Spectral
