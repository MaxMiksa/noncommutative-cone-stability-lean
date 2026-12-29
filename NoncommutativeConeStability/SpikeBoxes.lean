import NoncommutativeConeStability.SpikeSubdivision
import NoncommutativeConeStability.SpikeFive

noncomputable section
namespace ConeStability.Spike

def corners (r : Space) (f : Space → Vertex) : Set Vertex :=
  Set.range (fun b : Fin 5 → Bool => f (fun i => if b i then r i else 0))

theorem boxMixture (r : Space) (f : Space → Vertex)
    (aff : ∀ (t : ℝ) (x y : Space), f ((1-t) • x + t • y) = (1-t) • f x + t • f y)
    (z : Space) (hz : 0 ≤ z) (hr : z ≤ r) : Mixture (corners r f) 1 (f z) := by
  suffices h : ∀ s : Finset (Fin 5), ∀ x : Space, 0 ≤ x → x ≤ r →
      (∀ i, i ∉ s → x i = 0 ∨ x i = r i) → Mixture (corners r f) 1 (f x) from
    h Finset.univ z hz hr (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x _ _ h
    apply Mixture.one
    refine ⟨fun i => decide (x i = r i),congrArg f ?_⟩
    funext i
    rcases h i (by simp) with e|e <;> simp [e]
    exact Eq.symm
  | @insert i s _ ih =>
    intro x hx hxr h
    have a : 0 ≤ x i := hx i
    have b : x i ≤ r i := hxr i
    have c := a.trans b
    have ext (j : Fin 5) (hj : j ≠ i) (hs : j ∉ s) : x j = 0 ∨ x j = r j :=
      h j (by simp [hj,hs])
    rcases c.eq_or_lt with e|e
    · apply ih x hx hxr
      intro j hj
      by_cases g : j = i
      · subst j; left; linarith
      exact ext j g hj
    let y : Space := fun j => if j = i then 0 else x j
    let w : Space := fun j => if j = i then r i else x j
    have q : Mixture (corners r f) 1 (f y) := by
      apply ih
      · intro j
        change 0 ≤ y j
        by_cases g : j = i <;> simp [y,g,show 0 ≤ x j from hx j]
      · intro j
        by_cases g : j = i
        · subst j; simpa [y] using c
        simpa [y,g] using hxr j
      · intro j hj
        by_cases g : j = i
        · simp [y,g]
        simpa [y,g] using ext j g hj
    have u : Mixture (corners r f) 1 (f w) := by
      apply ih
      · intro j
        change 0 ≤ w j
        by_cases g : j = i
        · subst j; simpa [w] using c
        simpa [w,g] using (show 0 ≤ x j from hx j)
      · intro j
        by_cases g : j = i
        · simp [w,g]
        simpa [w,g] using hxr j
      · intro j hj
        by_cases g : j = i
        · simp [w,g]
        simpa [w,g] using ext j g hj
    let t := x i / r i
    have ht : 0 ≤ t := div_nonneg a c
    have lt : t ≤ 1 := (div_le_iff₀ e).mpr (by simpa using b)
    have eq : (1-t) • y + t • w = x := by
      funext j
      by_cases g : j = i
      · subst j; simp [y,w,t,div_mul_cancel₀ _ e.ne']
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,y,w,if_neg g]
      ring
    have m := (q.scale (sub_nonneg.mpr lt)).add (u.scale ht)
    rw [← aff,eq,mul_one,mul_one,sub_add_cancel] at m
    exact m

def splitPair (i : Fin 3) (z : Space) : Vertex := (z,leaf i - z)
def shiftPair (i : Fin 3) (z : Space) : Vertex := (leaf i + z,flipPoint z)
def room (i : Fin 3) : Space := fun j => 1 - leaf i j

theorem splitMixture (i : Fin 3) (z : Space) (h : 0 ≤ z) (g : z ≤ leaf i) :
    Mixture (corners (leaf i) (splitPair i)) 1 (splitPair i z) := by
  refine boxMixture _ _ ?_ z h g
  intro t x y
  refine Prod.ext rfl ?_
  funext j
  change leaf i j - ((1-t)*x j + t*y j) =
    (1-t)*(leaf i j - x j) + t*(leaf i j - y j)
  ring

theorem shiftMixture (i : Fin 3) (z : Space) (h : 0 ≤ z) (g : z ≤ room i) :
    Mixture (corners (room i) (shiftPair i)) 1 (shiftPair i z) := by
  refine boxMixture _ _ ?_ z h g
  intro t x y
  refine Prod.ext ?_ rfl
  funext j
  change leaf i j + ((1-t)*x j + t*y j) =
    (1-t)*(leaf i j + x j) + t*(leaf i j + y j)
  ring

namespace Panels
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

structure Certificate (P : Panels I J) : Prop where
  parts : ∀ i, P.Covered (corners (leaf i) (splitPair i))
  additions : ∀ i, P.Covered (corners (room i) (shiftPair i))
  segments : ∀ i k, P.Covered {(leaf i,0),(leaf k,0)}

theorem background {P : Panels I J} (h : P.Certificate) : Background P.value := by
  refine ⟨fun a x ha _ => P.valueScale a x ha,fun x _ => P.valueOdd x,
    fun x _ => P.valueSmall x,fun x y _ _ => P.valueLip x y,?_,?_,?_⟩
  · intro i z hz hr
    simpa only [one_mul,splitPair] using (h.parts i).sound (splitMixture i z hz hr)
  · intro i z hz hr
    simpa only [one_mul,shiftPair,P.valueOdd,sub_eq_add_neg] using
      (h.additions i).sound (shiftMixture i z hz hr)
  · intro i k u hu hv
    let S : Set Vertex := {(leaf i,0),(leaf k,0)}
    have a := Mixture.point (show (leaf i,0) ∈ S by simp [S]) (sub_nonneg.mpr hv)
    have b := Mixture.point (show (leaf k,0) ∈ S by simp [S]) hu
    have e : P.value 0 = 0 := by simpa using P.valueScale 0 0 le_rfl
    simpa only [sub_add_cancel,one_mul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_zero,add_zero,e] using (h.segments i k).sound (a.add b)

theorem certificateBound {P : Panels I J} (h : P.Certificate) {K : ℝ}
    (hk : ConeBound (fun x : Space => 0 ≤ x) K) : 800437/799904 ≤ K :=
  fiveCone (background h) hk

end Panels
end ConeStability.Spike
