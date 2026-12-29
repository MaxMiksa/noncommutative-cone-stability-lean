import NoncommutativeConeStability.IncidenceResults

noncomputable section
namespace ConeStability.Incidence
open Finset
variable {α I : Type} [Fintype α] [Fintype I]
variable {D : α → Finset I} {x y : α → ℝ} {a : ℝ}

def blend (D : α → Finset I) (a : ℝ) (x : α → ℝ) :=
  2 * level D 1 x + a * level D 2 x

def triple (D : α → Finset I) (a : ℝ) (x : α → ℝ) :=
  max ‖x‖ (blend D a x)

theorem blendSmul (h : Meets D 3) (x : α → ℝ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    triple D a (t • x) = t * triple D a x := by
  unfold triple blend
  rw [norm_smul,Real.norm_of_nonneg ht,levelSmul (h.down (by decide : 1 ≤ 3)) _ ht,
    levelSmul (h.down (by decide : 2 ≤ 3)) _ ht,mul_max_of_nonneg _ _ ht,
    mul_add t,mul_left_comm (2:ℝ) t,mul_left_comm a t]

theorem cross (h : Meets D 3) (x y : α → ℝ) :
    level D 2 x + level D 1 y ≤ ‖x+y‖ := by
  classical
  obtain ⟨S,hs,u⟩ := attained (h.down (by decide : 2 ≤ 3)) x
  obtain ⟨T,ht,v⟩ := attained (h.down (by decide : 1 ≤ 3)) y
  obtain ⟨i,hi⟩ := h (S ∪ T) ((card_union_le ..).trans (Nat.add_le_add hs ht))
  exact le_trans (add_le_add (u i (union_subset_iff.mp hi).1)
    (v i (union_subset_iff.mp hi).2)) (coord (x+y) i)

theorem tripleMono (h : Meets D 3) (ha : 0 ≤ a) (hx : 0 ≤ x) (hxy : x ≤ y) :
    triple D a x ≤ triple D a y := by
  exact max_le_max (normMono hx hxy)
    (add_le_add (mul_le_mul_of_nonneg_left
      (levelMono (h.down (by decide : 1 ≤ 3)) le_rfl hxy) (by norm_num))
      (mul_le_mul_of_nonneg_left (levelMono (h.down (by decide : 2 ≤ 3)) le_rfl hxy) ha))

theorem tripleDown (h : Meets D 3) (ha : 0 ≤ a) (hb : a ≤ 1/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    triple D a x + triple D a y ≤ triple D a (x+y) + ‖x+y‖ := by
  have xw : x ≤ x+y := fun i => le_add_of_nonneg_right (hy i)
  have yw : y ≤ x+y := fun i => le_add_of_nonneg_left (hx i)
  rcases max_choice ‖x‖ (blend D a x) with u|u
  · change triple D a x = ‖x‖ at u
    rw [u,add_comm]
    exact add_le_add (tripleMono h ha hy yw) (normMono hx xw)
  rcases max_choice ‖y‖ (blend D a y) with v|v
  · change triple D a y = ‖y‖ at v
    rw [v]
    exact add_le_add (tripleMono h ha hx xw) (normMono hy yw)
  change triple D a x = blend D a x at u
  change triple D a y = blend D a y at v
  rw [u,v]
  apply le_trans _ (add_le_add_right (le_max_right ‖x+y‖ (blend D a (x+y))) ‖x+y‖)
  have h1 := h.down (by decide : 1 ≤ 3)
  have h2 := h.down (by decide : 2 ≤ 3)
  have hxw := levelMono h1 le_rfl xw
  have hyw := levelMono h1 le_rfl yw
  have p := levelAdd (n := 1) h2 x y
  have hw : 0 ≤ x+y := fun i => add_nonneg (hx i) (hy i)
  have q := (basic h2 hw).2
  have b := cross h y x
  rw [add_comm y x] at b
  have t := mul_le_mul_of_nonneg_left (cross h x y) ha
  have s := mul_le_mul_of_nonneg_left b ha
  have r := mul_le_mul_of_nonneg_left p ha
  have k := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (p.trans q))
  unfold blend
  linarith only [hxw,hyw,t,s,r,k]

theorem blendLip (h : Meets D 3) (ha : 0 ≤ a) (x y : α → ℝ) :
    blend D a (x+y) ≤ triple D a x + (2+a) * ‖y‖ := by
  have p := levelLip (h.down (by decide : 1 ≤ 3)) x y
  have q := mul_le_mul_of_nonneg_left (levelLip (h.down (by decide : 2 ≤ 3)) x y) ha
  have r : blend D a x ≤ triple D a x := le_max_right ..
  unfold blend at r ⊢
  linarith only [p,q,r]

theorem tripleUp (h : Meets D 3) (ha : 0 ≤ a) (eq : a^2 + 2*a = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    triple D a (x+y) ≤ triple D a x + triple D a y + ‖x+y‖ := by
  have hn : ‖x‖+‖y‖ ≤ triple D a x + triple D a y :=
    add_le_add (le_max_left ..) (le_max_left ..)
  apply max_le
  · linarith only [hn,norm_nonneg x,norm_nonneg y]
  have hw : 0 ≤ x+y := fun i => add_nonneg (hx i) (hy i)
  have c : blend D a (x+y) ≤ (2+a)*‖x+y‖ := by
    unfold blend
    linarith only [(basic (h.down (by decide : 1 ≤ 3)) hw).2,
      mul_le_mul_of_nonneg_left (basic (h.down (by decide : 2 ≤ 3)) hw).2 ha]
  have b := blendLip h ha y x
  rw [add_comm y x] at b
  have u := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ 2+a)
  have v := mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 1+a)
  have w := congrArg (fun t : ℝ => t * ‖x+y‖) eq
  dsimp only at w
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 3+a)
  linarith only [u,v,w,b,blendLip h ha x y]

theorem tripleDefect (h : Meets D 3) (ha : 0 ≤ a) (hb : a ≤ 1/2)
    (eq : a^2 + 2*a = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |triple D a (x+y) - triple D a x - triple D a y| ≤ 1 * ‖x+y‖ := by
  apply abs_le.mpr
  constructor
  · linarith only [tripleDown h ha hb hx hy]
  · linarith only [tripleUp h ha eq hx hy]

theorem tripleBound [DecidableEq I] [Nonempty α] [Nonempty I] (h : Meets D 3)
    (ha : 0 ≤ a) (hb : a ≤ 1/2) (eq : a^2 + 2*a = 1)
    {k : ℕ} (reg : ∀ i, (D i).card = k)
    {K : ℝ} (hk : ClassicalBound α K) :
    (2+a)*((Fintype.card I : ℝ)-k) ≤ (Fintype.card I + a*(k : ℝ))*K := by
  have h1 := h.down (by decide : 1 ≤ 3)
  have h2 := h.down (by decide : 2 ≤ 3)
  have hkn : (k : ℝ) ≤ Fintype.card I := by
    exact_mod_cast ((reg (Classical.arbitrary α)) ▸ card_le_univ (D (Classical.arbitrary α)) :
      k ≤ Fintype.card I)
  have hc : 0 ≤ 1-a := by linarith
  have hd : 1-a ≤ 1 := by linarith
  have hm : 0 ≤ (Fintype.card I : ℝ) - (1-a)*k := by
    linarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) k)]
  have high (i : I) : 2+a ≤ triple D a (block D i) := by
    apply le_trans _ (le_max_right ..)
    unfold blend
    linarith only [blockHigh h1 le_rfl i,
      mul_le_mul_of_nonneg_left (blockHigh h2 (by decide) i) ha]
  have low (i : I) : triple D a (other D (1-a) i) ≤ 1 := by
    apply max_le (otherUnit D hc hd i).2
    unfold blend
    linarith only [eq,otherLow (n := 1) h2 (1-a) i,
      mul_le_mul_of_nonneg_left (otherLow (n := 2) h (1-a) i) ha]
  have t := certificate reg hc hd zero_le_one hm (triple D a)
    (fun _ x ht _ => blendSmul h x a ht) (fun _ _ => tripleDefect h ha hb eq)
    high low hk
  have e := congrArg (fun z : ℝ => z * k) eq
  dsimp only at e
  linarith only [t,e]

end ConeStability.Incidence
