import NoncommutativeConeStability.IncidencePairs

noncomputable section
namespace ConeStability.Hitting
open Finset Incidence

variable {α I : Type} [Fintype α] [Fintype I] {D : α → Finset I}
  {c : ℝ} {P : (α → ℝ) → ℝ} {x y : α → ℝ}

/-- The cost includes the scale factor. -/
def envelope (D : α → Finset I) (c : ℝ) (P : (α → ℝ) → ℝ) (x : α → ℝ) :=
  max ‖x‖ (max (c * level D 1 x) (min (2 * ‖x‖) (2 * level D 1 x + P x)))

theorem homogeneous (h : Meets D 1) (t : ℝ) (ht : 0 ≤ t)
    (hp : P (t • x) = t * P x) :
    envelope D c P (t • x) = t * envelope D c P x := by
  unfold envelope
  rw [norm_smul,Real.norm_of_nonneg ht,levelSmul h x ht,hp,
    mul_max_of_nonneg _ _ ht,mul_max_of_nonneg _ _ ht,mul_min_of_nonneg _ _ ht,
    mul_add,mul_left_comm c t,mul_left_comm (2 : ℝ) t,mul_left_comm (2 : ℝ) t]

theorem increasing (h : Meets D 1) (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hp : P x ≤ P y) : envelope D c P x ≤ envelope D c P y := by
  have u := levelMono h le_rfl hxy
  have v := normMono hx hxy
  exact max_le_max v (max_le_max (mul_le_mul_of_nonneg_left u hc)
    (min_le_min (by linarith) (by linarith)))

private theorem excess (h : Meets D 1) (hc : 2 ≤ c) (hs : c*(c-1) ≤ 1+c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    envelope D c P (x+y) ≤ envelope D c P x + envelope D c P y + ‖x+y‖ := by
  have hsum : ‖x‖ + ‖y‖ ≤ envelope D c P x + envelope D c P y :=
    add_le_add (le_max_left ..) (le_max_left ..)
  have u := (norm_add_le x y).trans hsum
  have v := norm_nonneg (x+y)
  apply max_le (by linarith)
  apply max_le _ ((min_le_left ..).trans (by linarith))
  have hpeak (z : α → ℝ) : c * level D 1 z ≤ envelope D c P z :=
    (le_max_left ..).trans (le_max_right ..)
  have w := levelLip h y x
  rw [add_comm y x] at w
  have cp : 0 ≤ c := by linarith
  have ht := (basic h (show 0 ≤ x+y from fun i => add_nonneg (hx i) (hy i))).2
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1+c)
  linarith only [mul_le_mul_of_nonneg_left hsum cp,hpeak x,hpeak y,
    mul_le_mul_of_nonneg_left w cp,mul_le_mul_of_nonneg_left (levelLip h x y) cp,
    mul_le_mul_of_nonneg_left ht (mul_nonneg cp (by linarith : 0 ≤ c-1)),
    mul_le_mul_of_nonneg_right hs v]

private theorem shortfall (h : Meets D 2) (hc : 2 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lower : ∀ z, 0 ≤ z → (c-2) * level D 1 z ≤ P z)
    (upper : P (x+y) ≤ ‖x+y‖) (supAdd : P x + P y ≤ P (x+y)) :
    envelope D c P x + envelope D c P y ≤ envelope D c P (x+y) + ‖x+y‖ := by
  have hsingle := h.down (show 1 ≤ 2 by decide)
  have cp : 0 ≤ c := by linarith
  have pos (z : α → ℝ) (hz : 0 ≤ z) : 0 ≤ P z :=
    (mul_nonneg (by linarith : 0 ≤ c-2) (basic hsingle hz).1).trans (lower z hz)
  have ux : x ≤ x+y := fun i => le_add_of_nonneg_right (hy i)
  have uy : y ≤ x+y := fun i => le_add_of_nonneg_left (hx i)
  have branch (z : α → ℝ) (hz : 0 ≤ z) :
      envelope D c P z = ‖z‖ ∨ envelope D c P z ≤ 2 * level D 1 z + P z := by
    unfold envelope
    rcases max_choice ‖z‖ (max (c * level D 1 z)
      (min (2 * ‖z‖) (2 * level D 1 z + P z))) with e|e
    · exact Or.inl e
    exact Or.inr (e.le.trans (max_le (by linarith [lower z hz]) (min_le_right ..)))
  rcases branch x hx with ex|ex
  · have m := increasing (P := P) hsingle cp hy uy (by linarith [pos x hx])
    linarith [normMono hx ux]
  rcases branch y hy with ey|ey
  · have m := increasing (P := P) hsingle cp hx ux (by linarith [pos y hy])
    linarith [normMono hy uy]
  have u := (levelAdd (n := 1) h x y).trans (basic h (x := x+y) (fun i => add_nonneg (hx i) (hy i))).2
  have v : min (2 * ‖x+y‖) (2 * level D 1 (x+y) + P (x+y)) ≤ envelope D c P (x+y) :=
    (le_max_right ..).trans (le_max_right ..)
  apply sub_le_iff_le_add.mp
  refine le_trans ?_ v
  apply le_min
  · linarith
  · linarith [levelMono hsingle le_rfl ux,levelMono hsingle le_rfl uy]

theorem defect (h : Meets D 2) (hc : 2 ≤ c) (hs : c*(c-1) ≤ 1+c)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lower : ∀ z, 0 ≤ z → (c-2) * level D 1 z ≤ P z)
    (upper : P (x+y) ≤ ‖x+y‖) (supAdd : P x + P y ≤ P (x+y)) :
    |envelope D c P (x+y) - envelope D c P x - envelope D c P y| ≤ 1 * ‖x+y‖ := by
  apply abs_le.mpr
  constructor
  · linarith only [shortfall h hc hx hy lower upper supAdd]
  · linarith only [excess (P := P) (h.down (by decide : 1 ≤ 2)) hc hs hx hy]

end ConeStability.Hitting
