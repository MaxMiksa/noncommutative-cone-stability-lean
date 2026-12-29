import NoncommutativeConeStability.ChordsValues
import NoncommutativeConeStability.ChordsCross

noncomputable section
namespace ConeStability.FiveRays.Bloch.Chords
set_option maxHeartbeats 1200000
variable {h : ℝ} {i : Bool} {x y : H}

theorem opposite (d : Small h) (hx : cone x) (hy : cone y) (f : Tip h i x)
    (g : Face h (!i) (x+y)) :
    F h i x + F h i y ≤ (2*c-1)*T (x+y)+11*h*T (x+y) := by
  have hw := cone_add hx hy
  have pos := mul_nonneg d.pos.le (tn hw)
  have posy := mul_nonneg d.pos.le (tn hy)
  have ht := map_add T x y
  have eq : X i y = -X i x := by
    have k := g.axis
    rw [Bool.not_not,map_add] at k
    linarith
  have ne : ¬ Face h (!i) y := by
    intro k
    have j := k.axis
    rw [Bool.not_not,eq,neg_eq_zero] at j
    exact f.nonzero d j
  have ea : |X i y| = |X i x| := by rw [eq,abs_neg]
  have xl : s*T x-h*T (x+y) ≤ |X i y| := by
    rw [ht,ea]
    linarith only [f.far,posy]
  have xu : |X i y| ≤ s*T x+h*T (x+y) := by
    rw [ht,ea]
    linarith only [f.side,posy]
  have zl : q*T y-2*(h*T (x+y)) ≤ Z y := by
    have l := g.lo
    rw [ht,map_add] at l
    rw [ht]
    linarith only [l,f.hi,posy]
  have sp : s*|X i y|+q*Z y ≤ R y := by
    simpa only [zero_mul,add_zero] using support hy i s 0 q (by linarith [circle])
  obtain ⟨ratio,cost,low,high⟩ := extraction (tn hx) (tn hy) pos xl xu zl sp (rt hy)
  rw [tipValue f]
  by_cases k : Face h i y
  · have n : ¬Tip h i y := by
      intro t
      exact (f.join d t).disjoint g
    rw [faceValue k n]
    unfold R at cost
    rw [ht] at cost pos ⊢
    linarith only [cost,pos]
  rw [generic k ne]
  have est : base i y ≤ 2*(c-1)*T x+2*(h*T (x+y)) := by
    have u0 := mul_nonneg (sub_nonneg.mpr cb.1.le) (tn hx)
    rcases base_alt i y with p|p|p
    · linarith only [p,u0,pos]
    · exact p.trans low
    · unfold M at p
      linarith only [p,u0,high,mul_le_mul_of_nonneg_left ((coord hy (!i)).trans (rt hy)) ap.le]
  have mult := mul_le_mul_of_nonneg_left ratio (show 0 ≤ 2*c-1 by linarith [cb.1])
  have loss := mul_le_mul_of_nonneg_right (show 7*(2*c-1)+2 ≤ 11 by linarith [cb.2]) pos
  rw [ht] at est mult loss ⊢
  linarith only [est,mult,loss]

def Good (h : ℝ) (i : Bool) (x y : H) : Prop :=
  F h i x+F h i y ≤ 2*‖x+y‖+F h i (x+y)+14*h*T (x+y)

theorem mixed (d : Small h) (hx : cone x) (hy : cone y) (f : Tip h i x)
    (n : ¬Tip h (!i) (x+y)) : Good h i x y := by
  unfold Good
  have hw := cone_add hx hy
  have pos := mul_nonneg d.pos.le (tn hw)
  have ht := map_add T x y
  have ex : h*T x ≤ h*T (x+y) := by
    rw [ht]; linarith only [mul_nonneg d.pos.le (tn hy)]
  by_cases g : Tip h i y
  · have k := f.join d g
    rw [tipValue f,tipValue g]
    by_cases l : Tip h i (x+y)
    · rw [tipValue l,ht]
      rw [ht] at pos
      linarith only [pos,norm_nonneg (x+y)]
    rw [faceValue k l,ht]
    rw [ht] at pos
    linarith only [pos]
  have bound := f.sum d hy g
  by_cases k : Face h i (x+y)
  · have e : 2*c*T (x+y) ≤ 2*‖x+y‖+F h i (x+y) := by
      by_cases l : Tip h i (x+y)
      · rw [tipValue l]; linarith only [norm_nonneg (x+y)]
      rw [faceValue k l]; linarith
    linarith only [bound,e,k.upper d,ex,pos]
  by_cases l : Face h (!i) (x+y)
  · rw [otherValue l n hw]
    linarith only [opposite d hx hy f l,l.norm hw,pos,congrArg (fun t => t*T (x+y)) ce]
  rw [generic k l]
  rcases base_lower hw i with m|m
  · unfold L R at m
    linarith only [bound,m,pos,ex]
  rw [← m,tipValue f]
  have zl : (q-h)*T x-T y ≤ Z (x+y) := by
    rw [map_add]
    linarith only [f.lo,(abs_le.mp ((height hy).trans (rt hy))).1]
  have rr := rt hw
  rw [ht] at rr
  have e := conflict (tn hx) (tn hy) d.top (coord hw i) rr zl
  unfold R at e
  unfold M
  rw [ht] at e pos ⊢
  linarith only [e,pos,ordinary d hy g]

theorem oneSide (d : Small h) (i : Bool) (hx : cone x) (hy : cone y) : Good h i x y := by
  have hw := cone_add hx hy
  have pos := mul_nonneg d.pos.le (tn hw)
  have ht := map_add T x y
  by_cases n : Tip h (!i) (x+y)
  · unfold Good
    have valn (w : H) (hw' : cone w) (hn : Tip h (!i) w) : F h i w = -2*c*T w := by
      linarith only [swap h i hw',tipValue hn]
    by_cases j : x = 0
    · subst x
      have k : F h i (0:H) = 0 := by simpa using homogeneous h i (le_refl (0:ℝ)) y
      rw [zero_add,k,zero_add]
      rw [zero_add] at pos
      linarith only [pos,norm_nonneg y]
    by_cases k : y = 0
    · subst y
      have l : F h i (0:H) = 0 := by simpa using homogeneous h i (le_refl (0:ℝ)) x
      rw [add_zero,l,add_zero]
      rw [add_zero] at pos
      linarith only [pos,norm_nonneg x]
    have nx := n.part hx hy j
    have ny := (show Tip h (!i) (y+x) by rw [add_comm]; exact n).part hy hx k
    rw [valn x hx nx,valn y hy ny,valn _ hw n,ht]
    rw [ht] at pos
    linarith only [pos,norm_nonneg (x+y)]
  by_cases f : Tip h i x
  · exact mixed d hx hy f n
  by_cases g : Tip h i y
  · have j := mixed d hy hx g (show ¬Tip h (!i) (y+x) by rw [add_comm]; exact n)
    unfold Good at j ⊢
    rwa [add_comm y x,add_comm (F h i y)] at j
  unfold Good
  have k : F h i x+F h i y ≤ 0.502*T (x+y) := by
    rw [ht]; linarith only [ordinary d hx f,ordinary d hy g]
  have r := (range hw).2
  change T (x+y) ≤ _ at r
  have m := swap h i hw
  by_cases l : Face h (!i) (x+y)
  · have p := mul_le_mul_of_nonneg_right
      (show 1.004 ≤ 1+q-h by linarith [d.top,qb.1]) (tn hw)
    linarith only [l.norm hw,ordinary d hw n,k,m,pos,p]
  by_cases j : Face h i (x+y)
  · by_cases t : Tip h i (x+y)
    · rw [tipValue t]
      linarith only [k,r,pos,mul_nonneg (show 0 ≤ c by linarith [cb.1]) (tn hw),tn hw]
    rw [faceValue j t]
    linarith only [k,r,pos,(j.cost d hw).1,tn hw]
  rw [generic j l]
  linarith only [k,r,pos,base_bound hw (!i),base_flip hw i,tn hw]

theorem defect (d : Small h) (hx : cone x) (hy : cone y) :
    |F h true (x+y)/2-F h true x/2-F h true y/2| ≤ (1+14*h)*‖x+y‖ := by
  have p := oneSide d true hx hy
  have m := oneSide d false hx hy
  have hw := cone_add hx hy
  unfold Good at p m
  change F h (!true) x+F h (!true) y ≤ 2*‖x+y‖+F h (!true) (x+y)+14*h*T (x+y) at m
  rw [swap h true hx,swap h true hy,swap h true hw] at m
  have k := mul_le_mul_of_nonneg_left (show T (x+y) ≤ 2*‖x+y‖ from (range hw).2) d.pos.le
  exact abs_le.mpr ⟨by linarith only [p,k],by linarith only [m,k]⟩

end ConeStability.FiveRays.Bloch.Chords
