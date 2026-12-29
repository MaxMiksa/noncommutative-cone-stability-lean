import NoncommutativeConeStability.FlagCore

noncomputable section
namespace ConeStability.Flag
variable {X Ω : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {s : ℕ} {d : Tests X Ω (s+s)} {q p : ℕ → X} {a : ℕ → ℝ}
variable {F : X → ℝ} {x : X}

theorem profile (hs : 1 ≤ s) (c : Chain d q) (l : Levels s a)
    {j : ℕ} (hj : j ≤ s) : d.stat (pack a q s) (s+j) = a j := by
  have pos := packed c l le_rfl
  apply le_antisymm
  · by_cases e : j = s
    · subst j
      exact ((d.range pos _ (by omega) le_rfl).2).trans (size c l le_rfl)
    apply d.upper pos (by omega) (by omega)
    intro S hS
    obtain ⟨w,hw,h⟩ := c.outside j (by omega) S hS
    refine ⟨w,hw,?_⟩
    rw [tail d a q w hj h]
    exact (d.bound (packed c l hj) w).trans (size c l hj)
  · by_cases e : j = 0
    · subst j
      rw [l.start]
      exact (d.range pos _ (by omega) (by omega)).1
    obtain ⟨S,hS,h⟩ := c.inside j (by omega) hj
    apply d.lower pos (by omega) (by omega) hS
    intro w hw
    exact (initial c l hj w (h w hw)).symm.le.trans (extend c l w hj le_rfl)

theorem copyMiddle (hs : 1 ≤ s) (c : Chain d q) (l : Levels s a) :
    Middle d s (pack a q s) := by
  have e := (profile hs c l (j := s) le_rfl).trans l.finish
  have z := packed c l le_rfl
  refine ⟨z,le_antisymm ((size c l le_rfl).trans_eq l.finish)
    (e.symm.le.trans (d.range z _ (by omega) le_rfl).2),?_,e⟩
  exact (profile hs c l (j := 0) (by omega)).trans l.start

theorem bothMiddle (hs : 1 ≤ s) (g : Pair d q p) (l : Levels s a) :
    Middle d s (pack a q s + pack a p s) := by
  have t := d.add (packed g.left l le_rfl) (packed g.right l le_rfl)
  have cap : ‖pack a q s + pack a p s‖ ≤ 1 := by
    apply d.norm t
    intro w
    obtain ⟨b,_,_,h⟩ := g.orth w
    have u := evaluate g.left l le_rfl w b (fun i hi hj => (h i hi hj).1)
    have v := evaluate g.right l le_rfl w (1-b) (fun i hi hj => (h i hi hj).2)
    rw [l.finish] at u v
    rw [map_add]
    linarith
  have top : 1 ≤ d.stat (pack a q s + pack a p s) (s+s) := by
    obtain ⟨S,hS,h⟩ := g.left.inside s hs le_rfl
    apply d.lower t (by omega) le_rfl hS
    intro w hw
    rw [map_add,initial g.left l le_rfl w (h w hw),l.finish]
    exact le_add_of_nonneg_right (d.nn (packed g.right l le_rfl) w)
  have r := (d.range t _ (by omega : 1 ≤ s+s) le_rfl).2
  refine ⟨t,le_antisymm cap (top.trans r),?_,le_antisymm (r.trans cap) top⟩
  apply le_antisymm _ (d.range t s hs (by omega)).1
  apply d.upper t hs (by omega)
  intro S hS
  obtain ⟨w,hw,h⟩ := g.escape S hS
  refine ⟨w,hw,?_⟩
  rw [map_add,tail d a q w (Nat.zero_le s) (fun i hi hj => (h i hi hj).1),
    tail d a p w (Nat.zero_le s) (fun i hi hj => (h i hi hj).2)]
  simp [pack]

theorem levels (hs : 1 ≤ s) (m : Middle d s x) :
    Levels s (fun i => d.stat x (s+i)) :=
  ⟨m.low,m.high,fun _ _ h k => d.mono m.pos (by omega) (by omega) (by omega)⟩

theorem duplicate (hs : 1 ≤ s) (f : Certificate d F) (c : Chain d q) (m : Middle d s x) :
    F (pack (fun i => d.stat x (s+i)) q s) = F x := by
  have l := levels hs m
  have t := copyMiddle hs c l
  apply f.same t.pos m.pos (t.norm.trans m.norm.symm)
  intro j hj hj'
  by_cases e : j ≤ s
  · have z {y : X} (u : Middle d s y) : d.stat y j = 0 :=
      le_antisymm ((d.mono u.pos hj e (by omega)).trans_eq u.low)
        (d.range u.pos j hj hj').1
    exact (z t).trans (z m).symm
  · have r := profile hs c l (j := j-s) (by omega)
    simp only [Nat.add_sub_of_le (by omega : s ≤ j)] at r
    exact r

theorem doubleFlag (hs : 1 ≤ s) (f : Certificate d F) (g : Pair d q p)
    (m : Middle d s x) : |F x| ≤ 1 := by
  let S := {t : ℝ | ∃ y, Middle d s y ∧ |F y| = t}
  have b : BddAbove S := by
    refine ⟨cost F q s,?_⟩
    rintro _ ⟨y,my,rfl⟩
    rw [← duplicate hs f g.left my]
    exact bounded f g.left (levels hs my) le_rfl
  have hx : |F x| ∈ S := ⟨x,m,rfl⟩
  have step : sSup S ≤ (sSup S+1)/2 := by
    apply csSup_le ⟨_,hx⟩
    rintro _ ⟨y,my,rfl⟩
    have l := levels hs my
    have u := bothMiddle hs g l
    have k := f.defect (packed g.left l le_rfl) (packed g.right l le_rfl)
    rw [duplicate hs f g.left my,duplicate hs f g.right my,u.norm] at k
    have h := le_csSup b (show |F _| ∈ S from ⟨_,u,rfl⟩)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp k,abs_le.mp h]
  linarith [le_csSup b hx]

theorem positiveLeaf (hs : 1 ≤ s) (f : Certificate d F) (g : Pair d q p)
    {y : X} (m : Middle d s x) (n : Middle d s y) (unit : ‖x+y‖ = 1) :
    |F (x+y)| ≤ 3 := by
  have h := f.defect m.pos n.pos
  rw [unit] at h
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h,abs_le.mp (doubleFlag hs f g m),
    abs_le.mp (doubleFlag hs f g n)]

end ConeStability.Flag
