import NoncommutativeConeStability.SpikeBackground

noncomputable section
namespace ConeStability.Spike

open Classical in
def extend (G : Space → ℝ) (x : Space) :=
  if Ray x then peak * ‖x‖ else if Ray (flipPoint x) then -(peak * ‖x‖) else G x

variable {G : Space → ℝ} {x y : Space}

theorem valueRay (h : Ray x) : extend G x = peak * ‖x‖ := by simp [extend,h]

theorem valueOrdinary (h : ¬Ray x) (k : ¬Ray (flipPoint x)) : extend G x = G x := by
  simp [extend,h,k]

theorem extendScale (b : Background G) (a : ℝ) (z : Space) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    extend G (a • z) = a * extend G z := by
  rcases ha.eq_or_lt with e|h
  · subst a
    simp [valueRay rayZero]
  unfold extend
  rw [show flipPoint (a • z) = a • flipPoint z by rfl]
  simp only [norm_smul,Real.norm_of_nonneg ha,b.scale a z ha hz]
  split_ifs <;> first | (simp only [rayScale h] at *; contradiction) | ring

theorem extendOdd (b : Background G) (hx : 0 ≤ x) :
    extend G (flipPoint x) = -extend G x := by
  by_cases h : Ray x
  · rw [valueRay h]
    by_cases k : Ray (flipPoint x)
    · have e := exclude k h le_rfl
      rw [valueRay k,flipNorm,e,norm_zero]
      ring
    simp [extend,k,h,flipNorm]
  by_cases k : Ray (flipPoint x)
  · simp [extend,h,k,flipNorm]
  simp [extend,h,k,b.odd x hx]

theorem atMost (b : Background G) (hx : 0 ≤ x) (h : ¬Ray x) :
    extend G x ≤ G x := by
  have a := (abs_le.mp (b.small x hx)).1
  unfold extend
  rw [if_neg h]
  split
  · unfold peak cost gain
    linarith [norm_nonneg x]
  · exact le_rfl

theorem rayDefect (b : Background G) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Ray (x+y)) :
    |extend G (x+y) - extend G x - extend G y| ≤ cost * ‖x+y‖ := by
  have a := belowSum (x := x) hy
  have c : y ≤ x+y := by rw [add_comm]; exact belowSum hx
  have both (p : Ray x) (q : Ray y) :
      |extend G (x+y) - extend G x - extend G y| ≤ cost * ‖x+y‖ := by
    rw [valueRay h,valueRay p,valueRay q,jointNorm p q]
    rw [show peak * (‖x‖ + ‖y‖) - peak * ‖x‖ - peak * ‖y‖ = 0 by ring,abs_zero]
    exact mul_nonneg (by norm_num) (by positivity)
  by_cases p : Ray x
  · exact both p (by simpa using sameFace p h a)
  by_cases q : Ray y
  · exact both (by simpa using sameFace q h c) q
  have r : ¬Ray (flipPoint x) := fun e => p (by rw [exclude e h a]; exact rayZero)
  have s : ¬Ray (flipPoint y) := fun e => q (by rw [exclude e h c]; exact rayZero)
  rw [valueRay h,valueOrdinary p r,valueOrdinary q s]
  have t := b.parts hx hy h
  have u := sumNorm hy hx
  rw [add_comm y x] at u
  unfold peak cost gain
  unfold gain at t
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (b.small x hx)).2,
    (abs_le.mp (b.small y hy)).2,sumNorm hx hy,norm_nonneg (x+y)],by linarith⟩

theorem ordinaryUpper (b : Background G) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    extend G x + extend G y - G (x+y) ≤ cost * ‖x+y‖ := by
  by_cases p : Ray x
  · rw [valueRay p]
    by_cases q : Ray y
    · rw [valueRay q,← mul_add,← jointNorm p q]
      unfold peak
      linarith only [b.segment p q]
    linarith only [atMost b hy q,b.translate p hy]
  by_cases q : Ray y
  · rw [valueRay q,add_comm x y]
    linarith only [atMost b hx p,b.translate q hx]
  have u := sumNorm hy hx
  rw [add_comm y x] at u
  unfold cost
  linarith only [atMost b hx p,atMost b hy q,(abs_le.mp (b.small x hx)).2,
    (abs_le.mp (b.small y hy)).2,(abs_le.mp (b.small _ (positiveSum hx hy))).1,
    sumNorm hx hy,u,norm_nonneg (x+y)]

theorem extendDefect (b : Background G) (x y : Space) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |extend G (x+y) - extend G x - extend G y| ≤ cost * ‖x+y‖ := by
  by_cases p : Ray (x+y)
  · exact rayDefect b hx hy p
  have eq : flipPoint x + flipPoint y = flipPoint (x+y) := rfl
  by_cases q : Ray (flipPoint (x+y))
  · have r := rayDefect b (flipPos hx) (flipPos hy) (eq.symm ▸ q)
    rw [eq,extendOdd b (positiveSum hx hy),extendOdd b hx,extendOdd b hy,flipNorm,
      show -extend G (x+y) - -extend G x - -extend G y =
        -(extend G (x+y) - extend G x - extend G y) by ring,abs_neg] at r
    exact r
  have t := ordinaryUpper b (flipPos hx) (flipPos hy)
  rw [eq,extendOdd b hx,extendOdd b hy,b.odd _ (positiveSum hx hy),flipNorm] at t
  rw [valueOrdinary p q]
  exact abs_le.mpr ⟨by linarith only [ordinaryUpper b hx hy],by linarith only [t]⟩

end ConeStability.Spike
