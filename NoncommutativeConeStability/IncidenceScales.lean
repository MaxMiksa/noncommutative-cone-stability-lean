import NoncommutativeConeStability.IncidenceLeaves

noncomputable section
namespace ConeStability.Incidence
open Finset

variable {α I : Type} [Fintype α] [Fintype I]
variable {D : α → Finset I} {L : ℕ} {x y : α → ℝ}

/-- The sum is left unnormalized; the resulting defect is at most L + 1. -/
def scales (D : α → Finset I) (L : ℕ) (x : α → ℝ) :=
  ∑ j ∈ range L, level D (2^j) x

def multi (D : α → Finset I) (L : ℕ) (x : α → ℝ) :=
  scales D L x + L * peak D 1 x

omit [Fintype α] [Fintype I] in
theorem room (h : Meets D (2^L)) {j : ℕ} (hj : j < L) : Meets D (2^j+1) := by
  apply h.down
  have p : 1 ≤ 2^j := Nat.one_le_pow j 2 (by decide)
  calc
    _ ≤ 2^j+2^j := Nat.add_le_add_left p _
    _ = 2^(j+1) := by rw [pow_succ,Nat.mul_two]
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hj

omit [Fintype α] [Fintype I] in
theorem first (h : Meets D (2^L)) : Meets D 1 :=
  h.down (Nat.one_le_pow _ _ (by decide))

theorem scaleSmul (h : Meets D (2^L)) (x : α → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    multi D L (t • x) = t * multi D L x := by
  have he : scales D L (t • x) = t * scales D L x := by
    unfold scales
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    exact levelSmul ((room h (mem_range.mp hj)).down (Nat.le_succ _)) x ht
  unfold multi
  rw [he,peakSmul (first h) 1 x ht,mul_add,mul_left_comm t (L : ℝ)]

theorem scaleLip (h : Meets D (2^L)) (x y : α → ℝ) :
    scales D L (x+y) ≤ scales D L x + L * ‖y‖ := by
  have u := sum_le_sum (s := range L) fun j hj =>
    levelLip ((room h (mem_range.mp hj)).down (Nat.le_succ _)) x y
  simpa [sum_add_distrib,scales] using u

theorem scaleFloor (h : Meets D (2^L)) (x : α → ℝ) :
    L * level D 1 x ≤ scales D L x := by
  have u := sum_le_sum (s := range L) fun j hj =>
    levelMono ((room h (mem_range.mp hj)).down (Nat.le_succ _))
      (Nat.one_le_pow j 2 (by decide)) (le_refl x)
  simpa [scales] using u

theorem telescope (h : Meets D (2^L)) (x y : α → ℝ) :
    scales D L x + scales D L y + level D 1 (x+y) ≤
      scales D L (x+y) + level D (2^L) (x+y) := by
  induction L with
  | zero => simp [scales]
  | succ L ih =>
    rw [pow_succ,Nat.mul_two] at h ⊢
    have t := ih (h.down (Nat.le_add_right _ _))
    have a := levelAdd (n := 2^L) h x y
    simp only [scales,sum_range_succ] at t ⊢
    linarith only [a,t]

theorem multiDefect (h : Meets D (2^L)) (hl : 1 ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |multi D L (x+y) - multi D L x - multi D L y| ≤ ((L : ℝ)+1) * ‖x+y‖ := by
  have hw : 0 ≤ x+y := fun a => add_nonneg (hx a) (hy a)
  have hL := Nat.cast_nonneg (α := ℝ) L
  unfold multi
  apply abs_le.mpr
  constructor
  · have h2 := room h (j := 0) hl
    have e := peakDown (D := D) (by simpa using h2) zero_le_one le_rfl hx hy
    linarith only [telescope h x y,(basic h hw).2,(basic (first h) hw).1,
      mul_le_mul_of_nonneg_left e hL]
  have a := scaleLip h x y
  have b := scaleLip h y x
  rw [add_comm y x] at b
  have c : ‖x‖ ≤ peak D 1 x := by simp [peak]
  have d : ‖y‖ ≤ peak D 1 y := by simp [peak]
  have e := scaleFloor h (x+y)
  have f := mul_le_mul_of_nonneg_left c hL
  have g := mul_le_mul_of_nonneg_left d hL
  have u := mul_nonneg hL (basic (first h) hw).1
  have v := mul_nonneg hL (norm_nonneg (x+y))
  have z := mul_le_mul_of_nonneg_left (basic (first h) hw).2 hL
  have w := norm_nonneg (x+y)
  unfold peak at *
  rcases max_choice (1 * ‖x+y‖) (2 * level D 1 (x+y)) with q|q <;>
    rw [q] <;> linarith only [a,b,e,f,g,u,v,w,z]

variable [DecidableEq I]

theorem multiHigh (h : Meets D (2^L)) (i : I) :
    3 * (L : ℝ) ≤ multi D L (block D i) := by
  have u := blockHigh (first h) le_rfl i
  have v := le_max_right (1 * ‖block D i‖) (2 * level D 1 (block D i))
  have a := Nat.cast_nonneg (α := ℝ) L
  unfold multi peak
  linarith only [scaleFloor h (block D i),mul_le_mul_of_nonneg_left u a,
    mul_le_mul_of_nonneg_left v a]

theorem multiLow (h : Meets D (2^L)) (hl : 1 ≤ L) (i : I) :
    multi D L (other D 1 i) ≤ L := by
  have s : scales D L (other D 1 i) ≤ 0 := by
    apply sum_nonpos
    intro j hj
    simpa using otherLow (room h (mem_range.mp hj)) 1 i
  have t : peak D 1 (other D 1 i) ≤ 1 := by
    apply max_le
    · simpa using (otherUnit D zero_le_one le_rfl i).2
    · have h2 : Meets D (1+1) := by simpa using room h (j := 0) hl
      linarith [otherLow (n := 1) h2 1 i]
  unfold multi
  linarith only [s,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) L)]

theorem multiBound [Nonempty α] [Nonempty I] (h : Meets D (2^L)) (hl : 1 ≤ L)
    {k : ℕ} (reg : ∀ a, (D a).card = k) {K : ℝ} (hk : ClassicalBound α K) :
    (3 * (Fintype.card I : ℝ) - 4*k) * L ≤ Fintype.card I * ((L : ℝ)+1) * K := by
  have hkn : (k : ℝ) ≤ Fintype.card I := by
    exact_mod_cast ((reg (Classical.arbitrary α)) ▸ card_le_univ (D (Classical.arbitrary α)) :
      k ≤ Fintype.card I)
  have u := certificate (A := 3*L) (B := L) (b := 1) (δ := L+1) reg
    zero_le_one le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by linarith)
    (multi D L) (fun _ x ht _ => scaleSmul h x ht) (fun _ _ => multiDefect h hl)
    (multiHigh h) (multiLow h hl) hk
  linarith only [u]

end ConeStability.Incidence
