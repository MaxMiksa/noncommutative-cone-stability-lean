import NoncommutativeConeStability.FlagCore

noncomputable section
namespace ConeStability.Flag

variable {X Ω : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {r : ℕ} {d : Tests X Ω r} {b : ℝ} {F : X → ℝ}

/-- Squared coefficient of the complex unit vector made from two real axes. -/
def energy (a c : ℂ) : ℝ := Complex.normSq (a + Complex.I*c) / 2

theorem energy_le (a c : ℂ) : energy a c ≤ Complex.normSq a + Complex.normSq c := by
  simp [energy,Complex.normSq_apply]
  nlinarith [sq_nonneg (a.re+c.im),sq_nonneg (a.im-c.re)]

theorem energy_real (a c : ℂ) (ha : a.im = 0) (hc : c.im = 0) :
    energy a c = (Complex.normSq a + Complex.normSq c)/2 := by
  simp [energy,Complex.normSq_apply,ha,hc]

/-- A real six-frame, with two designated top lines and two complex
directions constructed from the other four axes. -/
structure Frame (d : Tests X Ω r) where
  z : Bool → X
  h : Bool → X
  a : Bool → Ω → ℂ
  c : Bool → Ω → ℂ
  zp : ∀ i, d.pos (z i)
  hp : ∀ i, d.pos (h i)
  formula : ∀ i w, d.ev w (h i) = energy (a i w) (c i w)
  bessel : ∀ w, d.ev w (z true) + d.ev w (z false) +
    (Complex.normSq (a true w) + Complex.normSq (c true w)) +
    (Complex.normSq (a false w) + Complex.normSq (c false w)) ≤ 1
  peak : ∀ i, ∃ w, d.ev w (h i) = 1
  line : ∀ i, ∃ S ∈ d.family r, ∀ w ∈ S, d.ev w (z i) = 1
  probes : ∀ j, 1 ≤ j → j ≤ r → ∀ S ∈ d.family j,
    ∃ w ∈ S, (∀ i, d.ev w (z i) = 0 ∧ d.ev w (h i) = 0) ∨
      (j = r ∧ ∀ i, (a i w).im = 0 ∧ (c i w).im = 0)

namespace Frame

variable (g : Frame d)

theorem residual (w : Ω) (real : ∀ i, (g.a i w).im = 0 ∧ (g.c i w).im = 0)
    (hb : 1/2 ≤ b) : d.ev w (g.h true) + d.ev w (g.h false) ≤
      b * (1 - (d.ev w (g.z true) + d.ev w (g.z false))) := by
  rw [g.formula,g.formula,energy_real _ _ (real true).1 (real true).2,
    energy_real _ _ (real false).1 (real false).2]
  have e := g.bessel w
  have t : 0 ≤ 1 - (d.ev w (g.z true) + d.ev w (g.z false)) := by
    linarith [Complex.normSq_nonneg (g.a true w),Complex.normSq_nonneg (g.a false w),
      Complex.normSq_nonneg (g.c true w),Complex.normSq_nonneg (g.c false w)]
  linarith [mul_le_mul_of_nonneg_right hb t]

def piece (b : ℝ) (i : Bool) := b • g.z i + g.h i

def total (b : ℝ) := g.piece b true + g.piece b false

theorem positive (hb : 1/2 ≤ b) (i : Bool) : d.pos (g.piece b i) :=
  d.add (d.scale (by linarith : 0 ≤ b) (g.zp i)) (g.hp i)

theorem totalPos (hb : 1/2 ≤ b) : d.pos (g.total b) :=
  d.add (g.positive hb true) (g.positive hb false)

theorem cap (hb : b ≤ 1) (w : Ω) : d.ev w (g.total b) ≤ 1 := by
  simp only [total,piece,map_add,map_smul,smul_eq_mul,g.formula]
  linarith only [g.bessel w, energy_le (g.a true w) (g.c true w),
    energy_le (g.a false w) (g.c false w),
    mul_le_mul_of_nonneg_right hb (d.nn (g.zp true) w),
    mul_le_mul_of_nonneg_right hb (d.nn (g.zp false) w)]

theorem sandwich (hb : 1/2 ≤ b) (i : Bool) (w : Ω) :
    d.ev w (g.piece b i) ≤ d.ev w (g.total b) := by
  rw [total,map_add]
  cases i
  · exact le_add_of_nonneg_left (d.nn (g.positive hb true) w)
  · exact le_add_of_nonneg_right (d.nn (g.positive hb false) w)

theorem testCap (hb : 1/2 ≤ b) (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ r)
    (S : Set Ω) (hS : S ∈ d.family j) :
    ∃ w ∈ S, d.ev w (g.total b) ≤ if j = r then b else 0 := by
  obtain ⟨w,hw,h⟩ := g.probes j lo hi S hS
  refine ⟨w,hw,?_⟩
  rcases h with z | ⟨e,real⟩
  · simp only [total,piece,map_add,map_smul,smul_eq_mul,(z true).1,(z true).2,
      (z false).1,(z false).2,mul_zero,add_zero]
    split <;> linarith
  · rw [if_pos e]
    simp only [total,piece,map_add,map_smul,smul_eq_mul]
    linarith only [g.residual w real hb]

theorem reproduces (hr : 1 ≤ r) (hb : 1/2 ≤ b) (hu : b ≤ 1)
    {x : X} (hx : d.pos x) (i : Bool)
    (lo : ∀ w, d.ev w (g.piece b i) ≤ d.ev w x)
    (hi : ∀ w, d.ev w x ≤ d.ev w (g.total b)) :
    ‖x‖ = 1 ∧ ∀ j, 1 ≤ j → j ≤ r → d.stat x j = if j = r then b else 0 := by
  constructor
  · apply le_antisymm (d.norm hx (fun w => (hi w).trans (g.cap hu w)))
    obtain ⟨w,hw⟩ := g.peak i
    apply le_trans _ ((lo w).trans (d.bound hx w))
    rw [piece,map_add,map_smul,smul_eq_mul,hw]
    exact le_add_of_nonneg_left (mul_nonneg (by linarith) (d.nn (g.zp i) w))
  intro j hj hj'
  apply le_antisymm
  · apply d.upper hx hj hj'
    intro S hS
    obtain ⟨w,hw,h⟩ := g.testCap hb j hj hj' S hS
    exact ⟨w,hw,(hi w).trans h⟩
  split
  · next e =>
      subst j
      obtain ⟨S,hS,h⟩ := g.line i
      apply d.lower hx hr le_rfl hS
      intro w hw
      apply le_trans _ (lo w)
      rw [piece,map_add,map_smul,smul_eq_mul,h w hw,mul_one]
      exact le_add_of_nonneg_right (d.nn (g.hp i) w)
  · exact (d.range hx j hj hj').1

include g in
theorem complement (hr : 1 ≤ r) (f : Certificate d F) (hb : 1/2 ≤ b)
    {x : X} (hx : d.pos x) (unit : ‖x‖ = 1) (top : d.stat x r = b)
    (low : ∀ j, 1 ≤ j → j < r → ∀ S ∈ d.family j, ∃ w ∈ S, d.ev w x = 0) :
    |F x| ≤ 1 := by
  have hu := (top.symm.le.trans (d.range hx r hr le_rfl).2).trans_eq unit
  have prof (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ r) :
      d.stat x j = if j = r then b else 0 := by
    split
    · next e => exact e.symm ▸ top
    apply le_antisymm _ (d.range hx j hj hk).1
    apply d.upper hx hj hk
    intro S hS
    obtain ⟨w,hw,h⟩ := low j hj (by omega) S hS
    exact ⟨w,hw,h.le⟩
  have same {y : X} (hy : d.pos y) (i : Bool)
      (lo : ∀ w, d.ev w (g.piece b i) ≤ d.ev w y)
      (hi : ∀ w, d.ev w y ≤ d.ev w (g.total b)) : F y = F x ∧ ‖y‖ = 1 := by
    obtain ⟨n,m⟩ := g.reproduces hr hb hu hy i lo hi
    exact ⟨f.same hy hx (n.trans unit.symm) (fun j hj hk => (m j hj hk).trans
      (prof j hj hk).symm),n⟩
  have leaf (i : Bool) := (same (g.positive hb i) i (fun _ => le_rfl) (g.sandwich hb i)).1
  obtain ⟨eq,n⟩ := same (g.totalPos hb) true (g.sandwich hb true) (fun _ => le_rfl)
  have t := f.defect (g.positive hb true) (g.positive hb false)
  change |F (g.total b) - F (g.piece b true) - F (g.piece b false)| ≤ ‖g.total b‖ at t
  rwa [eq,leaf,leaf,n,sub_self,zero_sub,abs_neg] at t

end Frame
end ConeStability.Flag
