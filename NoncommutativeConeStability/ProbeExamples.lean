import NoncommutativeConeStability.ProbeDistance

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset Incidence
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
variable {P : I → Matrix J J ℂ} {p : ℝ} {r : ℕ}

variable [Nonempty J]

theorem Flat.many {L : ℕ} (h : Flat P p (2^L)) (hl : 1 ≤ L) :
    Obstruction J ((3-4*p)*L/(L+1)) := by
  classical
  let D := fun s : SampleSet I (2^L) => s.val
  have m : Meets D (2^L) := covers
  apply h.transfer (A := 3*L) (B := L) zero_le_one le_rfl
    (show (0:ℝ)<L+1 by positivity) _ (multi D L) _
    (fun _ x ht => scaleSmul m x ht) (fun _ _ => multiDefect m hl)
    (multiHigh m) (multiLow m hl)
  · apply le_of_eq
    field_simp
    ring
  · intro x y hx hy
    apply add_le_add
    · exact sum_le_sum fun j hj => levelMono
        ((room m (mem_range.mp hj)).down (Nat.le_succ _)) le_rfl hy
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact max_le_max (mul_le_mul_of_nonneg_left (normMono hx hy) zero_le_one)
      (mul_le_mul_of_nonneg_left (levelMono (first m) le_rfl hy) (by norm_num))

theorem Flat.three (h : Flat P (1/8) 3) :
    Obstruction J (7*(1+Real.sqrt 2)/(7+Real.sqrt 2)) := by
  classical
  let D := fun s : SampleSet I 3 => s.val
  let a := Real.sqrt 2 - 1
  have m : Meets D 3 := covers
  have m1 := m.down (by decide : 1 ≤ 3)
  have m2 := m.down (by decide : 2 ≤ 3)
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ha : 0 ≤ a := by unfold a; nlinarith [Real.sqrt_nonneg 2]
  have hb : a ≤ 1/2 := by unfold a; nlinarith
  have eq : a^2+2*a=1 := by unfold a; nlinarith
  have hc : 0 ≤ 1-a := sub_nonneg.mpr (hb.trans (by norm_num))
  have hd : 1-a ≤ 1 := by linarith
  refine h.transfer (A := 2+a) (B := 1) hc hd zero_lt_one ?_ (triple D a)
    (fun hx hy => tripleMono m ha hx hy) (fun _ x ht => blendSmul m x a ht)
    (fun _ _ => tripleDefect m ha hb eq) ?_ ?_
  · unfold a
    rw [mul_one,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have z := congrArg (fun u : ℝ => u*Real.sqrt 2) sq
    dsimp only at z
    linarith only [sq,z]
  · intro i
    apply le_trans _ (le_max_right ..)
    unfold blend
    linarith only [blockHigh m1 le_rfl i,
      mul_le_mul_of_nonneg_left (blockHigh m2 (by decide) i) ha]
  · intro i
    apply max_le (Incidence.otherUnit D hc hd i).2
    unfold blend
    linarith only [eq,otherLow (n := 1) m2 (1-a) i,
      mul_le_mul_of_nonneg_left (otherLow (n := 2) m (1-a) i) ha]

theorem threeGain : 2.008 < 7*(1+Real.sqrt 2)/(7+Real.sqrt 2) := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end ConeStability.Wedge
