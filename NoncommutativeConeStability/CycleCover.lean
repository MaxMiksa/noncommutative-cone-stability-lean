import NoncommutativeConeStability.CycleSmall

noncomputable section
namespace ConeStability.Diagonal.Cycle

def Witness (x b : V) (k : Fin 4) := ∃ i, i ≠ k ∧ x i < b i

structure Box (a d u v w : V) (k : Fin 4) (l : ℝ) : Prop extends Frame a d u v w where
  lower : l ≤ ‖a‖
  upper : ‖a‖ ≤ l+0.02
  other : ‖d‖ ≤ 3-l
  small : l+0.02-0.032 < a k
  large : 3-l-0.032 < d k
  firstTop : 0.988 < u k
  secondTop : 0.988 < v k
  thirdTop : 0.988 < w k
  rightMiss : Witness d u k ∧ Witness d v k ∧ Witness d w k
  leftMiss : 1.015 < l → Witness a u k ∧ Witness a v k ∧ Witness a w k

variable {a d u v w : V} {k : Fin 4} {l : ℝ}

theorem miss (bad : ¬ Plan a d u v w)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : 1 ≤ a k) :
    Witness a u k ∧ Witness a v k ∧ Witness a w k := by
  have aux (b : V) (hb : ‖b‖ ≤ 1) (e : b ≤ a → Plan a d u v w) : Witness a b k := by
    have f : ¬ ∀ i, b i ≤ a i := fun z => bad (e z)
    push_neg at f
    obtain ⟨i,hi⟩ := f
    refine ⟨i,?_,hi⟩
    intro eq
    subst i
    exact (not_le.mpr hi) (((coord b k).trans hb).trans h)
  exact ⟨aux u hu (fun z => .rotate (.contained z)),
    aux v hv (fun z => .rotate (.rotate (.contained z))),aux w hw (fun z => .contained z)⟩

theorem localization (h : Near a d u v w) (bad : ¬ Plan a d u v w) :
    ∃ (i : Fin 75) (k : Fin 4), 4 ≤ i.val ∧ Box a d u v w k (i.val/50 : ℝ) := by
  have lo : 0.08 < ‖a‖ := lt_of_not_ge fun e => bad (smallRow h.frame e)
  have hi : ‖a‖ ≤ 1.5 := by linarith only [h.rows,h.order]
  have bin : ∃ i : ℕ, 4 ≤ i ∧ i < 75 ∧ (i:ℝ)/50 ≤ ‖a‖ ∧ ‖a‖ ≤ (i:ℝ)/50+0.02 := by
    by_cases e : ‖a‖ = 1.5
    · refine ⟨74,by decide,by decide,?_⟩; rw [e]; norm_num
    let i := ⌊50*‖a‖⌋₊
    have l : (i:ℝ) ≤ 50*‖a‖ := Nat.floor_le (by positivity)
    have r : 50*‖a‖ < (i:ℝ)+1 := Nat.lt_floor_add_one _
    have p : (4:ℝ) ≤ i := by
      have b : (3:ℝ) < i := by linarith only [lo,r]
      have c : 3 < i := by exact_mod_cast b
      exact_mod_cast (show 4 ≤ i by omega)
    have q : (i:ℝ) < 75 := by linarith only [l,lt_of_le_of_ne hi e]
    exact ⟨i,by exact_mod_cast p,by exact_mod_cast q,by linarith only [l],by linarith only [r]⟩
  obtain ⟨i,ii,it,b,c⟩ := bin
  obtain ⟨k,ek⟩ := peak (a+d) (add_nonneg h.left h.right)
  change a k+d k = _ at ek
  have ak : ‖a‖-0.012 < a k := by linarith only [ek,h.high,h.rows,coord d k]
  have big : 3-(i:ℝ)/50-0.032 < d k := by linarith only [ek,h.high,coord a k,c]
  have eq : a k+d k = u k+v k+w k := congrFun h.balance k
  have tops : 0.988 < u k ∧ 0.988 < v k ∧ 0.988 < w k := by
    refine ⟨?_,?_,?_⟩ <;> linarith only [eq,ek,h.high,(coord u k).trans h.one,
      (coord v k).trans h.two,(coord w k).trans h.three]
  obtain ⟨uk,vk,wk⟩ := tops
  refine ⟨⟨i,it⟩,k,ii,⟨h.frame,b,c,?_,?_,big,uk,vk,wk,?_,?_⟩⟩
  · change ‖d‖ ≤ 3-(i:ℝ)/50
    linarith only [h.rows,b]
  · change (i:ℝ)/50+0.02-0.032 < a k
    linarith only [ak,b]
  · exact miss (fun e => bad (.flip e)) h.one h.two h.three (by linarith only [big,b,hi])
  intro m
  change 1.015 < (i:ℝ)/50 at m
  exact miss bad h.one h.two h.three (by linarith only [ak,b,m])

def RemainingCover :=
  ∀ (i : Fin 75) (k : Fin 4) (a d u v w : V), 4 ≤ i.val →
    Box a d u v w k (i.val/50 : ℝ) → Plan a d u v w

theorem ofRemainingCover (cover : RemainingCover) :
    ConeBound (fun x : Fin 4 → ℝ => 0 ≤ x) (7997/6000) := by
  apply ofCover
  intro a d u v w h
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,k,e,b⟩ := localization h bad
  exact bad (cover i k a d u v w e b)

end ConeStability.Diagonal.Cycle
