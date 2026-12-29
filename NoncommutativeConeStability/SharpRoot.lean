import NoncommutativeConeStability.Cayley

noncomputable section
namespace ConeStability.Center.Spectral
variable {R : Type} [Ring R] [StarRing R] {L : Laws R}
namespace Discrete
variable {K p n : R}

theorem orth (a : Parts L) : a.v*a.u = 0 := by
  simpa only [star_mul,L.self a.pos,L.self a.neg,star_zero] using congrArg star a.disjoint

theorem mixed (a b : Parts L) :
    a.u*(a.root-b.root)*b.v = a.u*a.u*b.v+a.u*b.v*b.v := by
  rw [Parts.root,Parts.root,mul_sub,mul_sub,mul_sub,a.disjoint,sub_zero,sub_mul,sub_mul,
    mul_assoc a.u b.u,b.disjoint,mul_zero]
  abel

theorem identity (a b : Parts L)
    (hl : K*(a.root-b.root) = p+n) (hr : (a.root-b.root)*K = p+n) :
    L.τ (K*(a.value-b.value)) =
      L.τ ((p+n)*(a.u+a.v)) + L.τ ((p+n)*(b.u+b.v)) -
        2*L.τ (K*a.u*b.v)+2*L.τ (K*a.v*b.u) := by
  have eq : a.value-b.value =
      ((a.u+a.v)*(a.root-b.root)+(a.root-b.root)*(b.u+b.v)) -
      (a.u*b.v+a.u*b.v)+(a.v*b.u+a.v*b.u) := by
    simp only [Parts.value,Parts.root,sub_mul,add_mul,mul_sub,mul_add,
      a.disjoint,b.disjoint,orth a,orth b]
    abel
  rw [eq,mul_add,mul_sub,mul_add,map_add,map_sub,map_add,← mul_assoc K _ (b.u+b.v),hl,
    ← mul_assoc K _ (a.root-b.root),L.cyclic (K*(a.u+a.v)),← mul_assoc,hr]
  simp only [mul_add,map_add,mul_assoc]
  ring

theorem endpoint (F : Calculus L) (hs : star K = K) (hc : L.pos (1-K*K))
    (hp : L.pos p) (hn : L.pos n) (a b : Parts L)
    (d : p-n = a.root-b.root)
    (hl : K*(a.root-b.root) = p+n) (hr : (a.root-b.root)*K = p+n) :
    Real.sqrt 3 * |L.τ ((p-n)*(a.root+b.root))| ≤ 2*L.τ (K*(a.value-b.value)) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have rs := Real.sqrt_nonneg 3
  have z (r : ℝ) (r2 : r^2 = 3) :
      r * L.τ ((p-n)*(a.root+b.root)) ≤ 2*L.τ (K*(a.value-b.value)) := by
    have ha : 0 ≤ 2-r := by nlinarith
    have hb : 0 ≤ 2+r := by nlinarith
    have e : (2-r)*(2+r) = 1 := by nlinarith
    have u := cross F hs hc ha hb e hp hn a.pos b.neg (by rw [d]; exact mixed a b)
    have v := cross F (K := -K) (by rw [star_neg,hs]) (by rw [neg_mul_neg]; exact hc)
      ha hb e hn hp a.neg b.pos (by
        have neg : n-p = a.flip.root-b.flip.root := by
          rw [← neg_sub,d]; simp only [Parts.root,Parts.flip]; abel
        rw [neg]; exact mixed a.flip b.flip)
    rw [neg_mul,neg_mul,map_neg] at v
    rw [identity a b hl hr]
    simp only [Parts.root,sub_mul,add_mul,mul_add,mul_sub,map_add,map_sub]
    linarith only [u,v]
  rcases le_total 0 (L.τ ((p-n)*(a.root+b.root))) with h|h
  · rw [abs_of_nonneg h]; exact z _ sq
  rw [abs_of_nonpos h,mul_neg,← neg_mul]
  exact z _ (by rwa [neg_sq])

theorem root_self (a : Parts L) : star a.root = a.root := by
  rw [Parts.root,star_sub,L.self a.pos,L.self a.neg]

theorem two_steps (F : Calculus L) (a b m : Parts L)
    (hm : m.root + m.root = a.root + b.root) :
    Real.sqrt 3 * sqDist L a.root b.root ≤ 4 * L.N (a.value-b.value) := by
  have sd : star (a.root-m.root) = a.root-m.root := by rw [star_sub,root_self,root_self]
  obtain ⟨k,p,n,hp,hn,d,hr,hl,hs,hc⟩ := L.sign sd
  have j : m.root-b.root = a.root-m.root :=
    sub_eq_sub_iff_add_eq_add.mpr hm
  have r := endpoint F hs hc hp hn a m d hl hr
  have s := endpoint F hs hc hp hn m b (d.trans j.symm) (by rw [j,hl]) (by rw [j,hr])
  have t := L.dual hs hc (a.value-b.value)
  have i : sqDist L a.root b.root =
      2 * (L.τ ((p-n)*(a.root+m.root))-L.τ ((p-n)*(m.root+b.root))) := by
    rw [← map_sub,← mul_sub,show a.root+m.root-(m.root+b.root)=a.root-b.root by abel,
      two_mul,← map_add,← add_mul,d,sqDist,show a.root-m.root+(a.root-m.root) = a.root-b.root by
        conv_lhs => rhs; rw [← j]
        abel]
  rw [i]
  have e : L.τ (k*(a.value-b.value)) =
      L.τ (k*(a.value-m.value))+L.τ (k*(m.value-b.value)) := by
    rw [← map_add,← mul_add,sub_add_sub_cancel]
  rw [e] at t
  have u := mul_le_mul_of_nonneg_left (le_abs_self (L.τ ((p-n)*(a.root+m.root))))
    (Real.sqrt_nonneg 3)
  have v := mul_le_mul_of_nonneg_left (neg_le_abs (L.τ ((p-n)*(m.root+b.root))))
    (Real.sqrt_nonneg 3)
  linarith only [r,s,t,u,v]

end Discrete

structure Operations (L : Laws R) : Prop extends Calculus L where
  half : ∀ x : R, star x = x → ∃ y : R, star y = y ∧ y+y = x

theorem sharpRoot (F : Operations L) (a b : Parts L) :
    sqDist L a.root b.root ≤ 4 / Real.sqrt 3 * L.N (a.value-b.value) := by
  obtain ⟨y,hy,e⟩ := F.half (a.root+b.root) (by rw [star_add,Discrete.root_self,Discrete.root_self])
  obtain ⟨m,h⟩ := F.decompose y hy
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < Real.sqrt 3),mul_comm]
  exact Discrete.two_steps F.toCalculus a b m (by rw [h,e])

end ConeStability.Center.Spectral
