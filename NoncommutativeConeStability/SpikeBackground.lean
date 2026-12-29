import NoncommutativeConeStability.SpikeRays

noncomputable section
namespace ConeStability.Spike
open Incidence

abbrev cost : ℝ := 1499820
abbrev gain : ℝ := 7995/8
abbrev peak : ℝ := cost + gain

structure Background (G : Space → ℝ) : Prop where
  scale : ∀ (a : ℝ) (x : Space), 0 ≤ a → 0 ≤ x → G (a • x) = a * G x
  odd : ∀ x, 0 ≤ x → G (flipPoint x) = -G x
  small : ∀ x, 0 ≤ x → |G x| ≤ 35710 * ‖x‖
  lip : ∀ x y, 0 ≤ x → 0 ≤ y → |G x - G y| ≤ 749910 * ‖x-y‖
  split : ∀ i z, 0 ≤ z → z ≤ leaf i → gain ≤ G z + G (leaf i - z)
  shift : ∀ i z, 0 ≤ z → (∀ j, z j ≤ 1 - leaf i j) → gain ≤ G (leaf i + z) - G z
  edge : ∀ i k (u : ℝ), 0 ≤ u → u ≤ 1 →
    gain ≤ G ((1-u) • leaf i + u • leaf k)

variable {G : Space → ℝ}

theorem positiveSum {x y : Space} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x+y :=
  fun i => add_nonneg (hx i) (hy i)

theorem belowSum {x y : Space} (hy : 0 ≤ y) : x ≤ x+y :=
  fun i => le_add_of_nonneg_right (hy i)

theorem sumNorm {x y : Space} (hx : 0 ≤ x) (hy : 0 ≤ y) : ‖x‖ ≤ ‖x+y‖ :=
  normMono hx (belowSum hy)

theorem posScale {x : Space} {a : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ a • x :=
  fun i => mul_nonneg ha (hx i)

theorem Background.zero (b : Background G) : G 0 = 0 := by
  simpa using b.scale 0 0 le_rfl le_rfl

theorem Background.parts (b : Background G) {x y : Space} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : Ray (x+y)) : gain * ‖x+y‖ ≤ G x + G y := by
  obtain ⟨i,hi⟩ := hw
  by_cases hn : x+y = 0
  · have a := sumNorm hx hy
    have c := sumNorm hy hx
    rw [add_comm y x,hn,norm_zero] at c
    rw [hn,norm_zero] at a
    rw [hn,norm_zero,norm_le_zero_iff.mp a,norm_le_zero_iff.mp c,b.zero]
    simp
  have ht := norm_pos_iff.mpr hn
  let t := ‖x+y‖
  have eq : t⁻¹ • x + t⁻¹ • y = leaf i := by
    rw [← smul_add]
    calc
      _ = t⁻¹ • (t • leaf i) := congrArg (t⁻¹ • ·) hi
      _ = _ := inv_smul_smul₀ ht.ne' _
  have u := posScale (inv_pos.mpr ht).le hx
  have v := posScale (inv_pos.mpr ht).le hy
  have q := b.split i _ u (eq ▸ belowSum v : t⁻¹ • x ≤ leaf i)
  rw [show leaf i - t⁻¹ • x = t⁻¹ • y by rw [← eq,add_sub_cancel_left],
    b.scale _ _ (inv_pos.mpr ht).le hx,b.scale _ _ (inv_pos.mpr ht).le hy,← mul_add] at q
  exact (le_inv_mul_iff₀ ht).mp q |>.trans' (le_of_eq (mul_comm ..))

theorem Background.segment (b : Background G) {x y : Space} (hx : Ray x) (hy : Ray y) :
    gain * ‖x+y‖ ≤ G (x+y) := by
  have eq := jointNorm hx hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨k,hk⟩ := hy
  by_cases hn : x+y = 0
  · simp [hn,b.zero]
  have ht := norm_pos_iff.mpr hn
  let u := ‖y‖ / ‖x+y‖
  have a : 0 ≤ u := div_nonneg (norm_nonneg _) ht.le
  have c : u ≤ 1 := (div_le_iff₀ ht).mpr (by linarith [norm_nonneg x])
  have r : ‖x+y‖ * u = ‖y‖ := mul_div_cancel₀ _ ht.ne'
  have s : ‖x+y‖ * (1-u) = ‖x‖ := by linarith
  have e := mul_le_mul_of_nonneg_left (b.edge i k u a c) ht.le
  rw [← b.scale _ _ ht.le (positiveSum (posScale (sub_nonneg.mpr c) (leafPos i))
    (posScale a (leafPos k))),smul_add,smul_smul,smul_smul,r,s,← hi,← hk,mul_comm] at e
  exact e

theorem Background.translate (b : Background G) {x y : Space} (hx : Ray x) (hy : 0 ≤ y) :
    peak * ‖x‖ + G y - G (x+y) ≤ cost * ‖x+y‖ := by
  obtain ⟨i,hi⟩ := hx
  by_cases hn : x = 0
  · simp only [hn,norm_zero,mul_zero,zero_add,sub_self]
    exact mul_nonneg (by norm_num) (norm_nonneg _)
  have ht := norm_pos_iff.mpr hn
  have px : 0 ≤ x := by rw [hi]; exact posScale ht.le (leafPos i)
  have h := sumNorm px hy
  let z : Space := fun j => min (y j) (‖x‖ - x j)
  have pz : 0 ≤ z := fun j => le_min (hy j) (sub_nonneg.mpr (coord x j))
  have bound : ‖y-z‖ ≤ ‖x+y‖ - ‖x‖ := by
    refine (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr h)).mpr fun j => ?_
    have a := coord (x+y) j
    rw [Pi.add_apply] at a
    rw [Pi.sub_apply,Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left ..))]
    rcases le_total (y j) (‖x‖ - x j) with e|e
    · rw [min_eq_left e]; linarith
    · rw [min_eq_right e]; linarith
  have box (j : Fin 5) : (‖x‖⁻¹ • z) j ≤ 1 - leaf i j := by
    rw [Pi.smul_apply,smul_eq_mul,inv_mul_le_iff₀ ht]
    have a := congrFun hi j
    rw [Pi.smul_apply,smul_eq_mul] at a
    linarith [show z j ≤ ‖x‖ - x j from min_le_right ..]
  have p := posScale (inv_pos.mpr ht).le pz
  have q := mul_le_mul_of_nonneg_left (b.shift i _ p box) ht.le
  rw [mul_sub,← b.scale _ _ ht.le (positiveSum (leafPos i) p),← b.scale _ _ ht.le p,
    smul_add,smul_inv_smul₀ ht.ne',← hi] at q
  have r := (abs_le.mp (b.lip y z hy pz)).2
  have s := (abs_le.mp (b.lip (x+y) (x+z) (positiveSum px hy) (positiveSum px pz))).1
  rw [add_sub_add_left_eq_sub] at s
  unfold peak cost gain
  unfold gain at q
  linarith only [r,s,q,bound]

end ConeStability.Spike
