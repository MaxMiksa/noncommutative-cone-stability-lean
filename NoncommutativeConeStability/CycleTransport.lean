import NoncommutativeConeStability.CycleMiddle

noncomputable section
namespace ConeStability.Diagonal.Cycle

variable {a d u v w : V} {F : V → ℝ} {δ : ℝ}

def residual (a u : V) := a - (a ⊓ u)

theorem transport (hd : 0 ≤ δ) (df : Defect F δ) (h : Frame a d u v w) :
    |F a+F d-(F u+F v+F w)| ≤ δ*(6+‖residual a u‖+‖residual d w‖) := by
  let x := a ⊓ u
  let y := d ⊓ w
  let b := residual a u
  let c := residual d w
  let z := b-(w-y)
  let t := c-(u-x)
  have hx : 0 ≤ x := le_inf h.left h.first
  have hy : 0 ≤ y := le_inf h.right h.third
  have hw : 0 ≤ w-y := sub_nonneg.mpr inf_le_right
  have hu : 0 ≤ u-x := sub_nonneg.mpr inf_le_right
  have hb : 0 ≤ b := sub_nonneg.mpr inf_le_left
  have hc : 0 ≤ c := sub_nonneg.mpr inf_le_left
  have hz : 0 ≤ z := by
    apply sub_nonneg.mpr
    rw [sub_le_comm]
    apply le_inf _ (sub_le_self _ hb)
    rw [sub_le_iff_le_add]
    have e : w ≤ a+d-u := by
      rw [h.balance,add_assoc,add_sub_cancel_left]
      exact le_add_of_nonneg_left h.second
    apply e.trans
    rw [add_comm d b]
    change a+d-u ≤ a-x+d
    rw [sub_add_eq_add_sub]
    exact sub_le_sub_left inf_le_right _
  have ht : 0 ≤ t := by
    apply sub_nonneg.mpr
    rw [sub_le_comm]
    apply le_inf _ (sub_le_self _ hc)
    rw [sub_le_iff_le_add]
    have e : u ≤ a+d-w := by
      rw [h.balance,add_sub_cancel_right]
      exact le_add_of_nonneg_right h.second
    apply e.trans
    rw [add_comm a c]
    change a+d-w ≤ d-y+a
    rw [sub_add_eq_add_sub,add_comm d a]
    exact sub_le_sub_left inf_le_right _
  have eq : z+t = v := by
    change a-x-(w-y)+(d-y-(u-x)) = v
    calc
      _ = a+d-(u+ w) := by abel
      _ = v := by rw [h.balance]; abel
  have A := splitRoot df hx hb (show x+b = a from add_sub_cancel _ _)
  have D := splitRoot df hy hc (show y+c = d from add_sub_cancel _ _)
  have B := splitRoot df hw hz (show w-y+z = b from add_sub_cancel _ _)
  have C := splitRoot df hu ht (show u-x+t = c from add_sub_cancel _ _)
  have U := splitRoot df hx hu (add_sub_cancel x u)
  have W := splitRoot df hy hw (add_sub_cancel y w)
  have V' := splitRoot df hz ht eq
  have cost : ‖a‖+‖d‖+‖u‖+‖v‖+‖w‖ ≤ 6 := by
    linarith only [h.rows,h.one,h.two,h.three]
  change _ ≤ δ*(6+‖b‖+‖c‖)
  rw [abs_le] at A D B C U W V' ⊢
  constructor <;> linarith only [A,D,B,C,U,W,V',mul_le_mul_of_nonneg_left cost hd]

def Obstruction (a d u w : V) :=
  1.973 < ‖residual a u‖+‖residual d w‖

theorem obstructed (hd : 0 ≤ δ) (df : Defect F δ) (h : Frame a d u v w)
    (e : δ*7.973 < |F a+F d-(F u+F v+F w)|) : Obstruction a d u w := by
  apply lt_of_not_ge
  intro z
  have p : 6+‖residual a u‖+‖residual d w‖ ≤ 7.973 := by linarith only [z]
  exact (not_le.mpr e) ((transport hd df h).trans (mul_le_mul_of_nonneg_left p hd))

def Difficult (a d u v w : V) :=
  Obstruction a d u w ∧ Obstruction a d v u ∧ Obstruction a d w v ∧
  Obstruction a d v w ∧ Obstruction a d u v ∧ Obstruction a d w u

theorem difficult (hd : 0 ≤ δ) (df : Defect F δ) (h : Frame a d u v w)
    (e : δ*7.973 < |F a+F d-(F u+F v+F w)|) : Difficult a d u v w := by
  have cyc {x y z : V} (g : Frame a d x y z)
      (b : δ*7.973 < |F a+F d-(F x+F y+F z)|) :
      Obstruction a d x z ∧ Obstruction a d y x ∧ Obstruction a d z y := by
    refine ⟨obstructed hd df g b, obstructed hd df g.rotate ?_, obstructed hd df g.rotate.rotate ?_⟩
    · rw [add_comm (F y+F z),← add_assoc (F x)]; exact b
    · rw [add_assoc (F z),add_comm (F z)]; exact b
  obtain ⟨p,q,r⟩ := cyc h e
  exact ⟨p,q,r,cyc h.swap (by rw [add_comm (F v) (F u)]; exact e)⟩

theorem ofDifficultCover
    (cover : ∀ (i : Fin 75) (k : Fin 4) (a d u v w : V), 4 ≤ i.val →
      (‖a‖ < 0.82 ∨ 1.31 < ‖a‖) → Difficult a d u v w →
      Box a d u v w k (i.val/50 : ℝ) → Plan a d u v w) :
    ConeBound (fun x : Fin 4 → ℝ => 0 ≤ x) (7997/6000) := by
  apply ofLocal
  intro F δ hd hom df a d u v w h
  apply le_of_not_gt
  intro e
  have bad : ¬ Plan a d u v w := fun p => (not_le.mpr e) (p.sound hd hom df h.frame)
  obtain ⟨i,k,ii,b⟩ := localization h bad
  have outer : ‖a‖ < 0.82 ∨ 1.31 < ‖a‖ := by
    by_cases z : ‖a‖ < 0.82
    · exact Or.inl z
    exact Or.inr (lt_of_not_ge fun t => bad (middleRow h (le_of_not_gt z) t))
  exact bad (cover i k a d u v w ii outer (difficult hd df h.frame e) b)

end ConeStability.Diagonal.Cycle
