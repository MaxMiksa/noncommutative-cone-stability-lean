import NoncommutativeConeStability.CycleTransport

noncomputable section
namespace ConeStability.Diagonal.Cycle

variable {a d u v w : V} {p q r s t x y : ℝ} {k : Fin 4}

theorem subtractionFace (pa : ‖a‖ ≤ p) (ak : p-0.032 ≤ a k)
    (wk : 0.988 ≤ w k) (hw : ‖w‖ ≤ 1) (lo : 1.4 ≤ p) (hi : p ≤ 1.62)
    (test : ∀ i, i ≠ k → 0 ≤ 20*a i-19*w i ∧ 20*a i-19*w i ≤ 19+5*p-0.825) :
    Plan a d u v w := by
  refine Plan.subtract (ak.trans (coord a k)) ?_ ?_
  · intro i
    by_cases e : i = k
    · subst i
      linarith only [ak,lo,(coord w k).trans hw]
    exact (test i e).1
  intro i
  by_cases e : i = k
  · subst i
    linarith only [wk,hi,(coord a k).trans pa]
  exact (test i e).2

theorem regroupFace (pa : ‖a‖ ≤ p) (pu : 1 ≤ p) (qd : ‖d‖ ≤ q) (qv : 2 ≤ q)
    (rv : 1 ≤ r) (wk : 0.988 ≤ w k) (top : q-0.988 ≤ r)
    (test : ∀ i, i ≠ k → d i-w i ≤ r) (cost : 2*p+2*q+r ≤ 7.973) :
    Plan a d u v w := by
  refine Plan.regroup pa pu qd qv rv ?_ cost
  intro i
  by_cases e : i = k
  · subst i
    linarith only [top,wk,(coord d k).trans qd]
  exact test i e

theorem shortFace (pa : ‖a‖ ≤ p) (qd : ‖d‖ ≤ q)
    (uk : 0.988 ≤ u k) (vk : 0.988 ≤ v k) (wk : 0.988 ≤ w k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (split : x+y = 1)
    (pr : p ≤ r) (ur : 1 ≤ r) (tr : p+y*q-0.988 ≤ r)
    (ps : x*q ≤ s) (vs : 1 ≤ s) (ts : p+x*q-0.988 ≤ s)
    (pt : y*q ≤ t) (wt : 1 ≤ t) (tt : q-0.988 ≤ t)
    (test : ∀ i, i ≠ k → a i+y*d i-w i ≤ r ∧ a i+x*d i-u i ≤ s ∧ d i-v i ≤ t)
    (cost : 2*(r+s+t) ≤ 7.973) : Plan a d u v w := by
  have xd := mul_le_mul_of_nonneg_left qd hx
  have yd := mul_le_mul_of_nonneg_left qd hy
  refine Plan.short hx hy split (pa.trans pr) ur ?_ (xd.trans ps) vs ?_ (yd.trans pt) wt ?_ cost
  · intro i
    by_cases e : i = k
    · subst i
      linarith only [tr,wk,(coord a k).trans pa,mul_le_mul_of_nonneg_left ((coord d k).trans qd) hy]
    exact (test i e).1
  · intro i
    by_cases e : i = k
    · subst i
      linarith only [ts,uk,(coord a k).trans pa,mul_le_mul_of_nonneg_left ((coord d k).trans qd) hx]
    exact (test i e).2.1
  intro i
  by_cases e : i = k
  · subst i
    linarith only [tt,vk,(coord d k).trans qd]
  exact (test i e).2.2

theorem stageFace {b c z : V}
    (pa : ‖a‖ ≤ p) (qb : ‖b‖ ≤ q) (sc : ‖c‖ ≤ s)
    (uz : ‖u‖ ≤ r) (pr : p ≤ r) (wq : x ≤ w k) (zy : y ≤ z k)
    (one : p+s-y ≤ r) (two : p+s+q-y-x ≤ r)
    (test : ∀ i, i ≠ k → a i+c i-z i ≤ r ∧ a i+c i+b i-z i-w i ≤ r)
    (cost : 2*r ≤ t ∨ (u = 0 ∧ r ≤ t)) :
    Stage a b c u w z t := by
  refine ⟨r,pa.trans pr,uz,?_,?_,cost⟩
  · intro i
    by_cases e : i = k
    · subst i
      linarith only [one,zy,(coord a k).trans pa,(coord c k).trans sc]
    exact (test i e).1
  intro i
  by_cases e : i = k
  · subst i
    linarith only [two,zy,wq,(coord a k).trans pa,(coord c k).trans sc,(coord b k).trans qb]
  exact (test i e).2

def WindowCover :=
  ∀ (i : Fin 75) (k : Fin 4) (a d u v w : V),
    (4 ≤ i.val ∧ i.val ≤ 40 ∨ 65 ≤ i.val) →
    (‖a‖ < 0.82 ∨ 1.31 < ‖a‖) → Difficult a d u v w →
    Box a d u v w k (i.val/50 : ℝ) → Plan a d u v w

theorem ofWindowCover (cover : WindowCover) :
    ConeBound (fun x : Fin 4 → ℝ => 0 ≤ x) (7997/6000) := by
  apply ofDifficultCover
  intro i m a d u v w low outer difficult box
  refine cover i m a d u v w ?_ outer difficult box
  rcases outer with e|e
  · left
    have z : (i.val:ℝ) < 41 := by linarith only [box.lower,e]
    have z' : i.val < 41 := by exact_mod_cast z
    exact ⟨low,by omega⟩
  right
  have z : (64:ℝ) < i.val := by linarith only [box.upper,e]
  have z' : 64 < i.val := by exact_mod_cast z
  omega

end ConeStability.Diagonal.Cycle
