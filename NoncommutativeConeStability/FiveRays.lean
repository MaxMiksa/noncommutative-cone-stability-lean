import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FinCases
import NoncommutativeConeStability.Base

noncomputable section
namespace ConeStability.FiveRays

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : X → Prop}

abbrev Index := Fin 3

def orient (s : Bool) (v : ℝ) := if s then v else -v

@[simp] theorem flip (s : Bool) (v : ℝ) : orient (!s) v = -orient s v := by
  cases s <;> simp [orient]

@[simp] theorem twice (s : Bool) (v : ℝ) : orient s (orient s v) = v := by
  cases s <;> simp [orient]

theorem scale (s : Bool) (a v : ℝ) : orient s (a * v) = a * orient s v := by
  cases s <;> simp [orient]

structure Frame (C : X → Prop) where
  add : ∀ {x y}, C x → C y → C (x+y)
  mul : ∀ {a : ℝ} {x}, 0 ≤ a → C x → C (a • x)
  mono : ∀ {x y}, C x → C y → ‖x‖ ≤ ‖x+y‖
  P : Bool → Index → X
  pos : ∀ s i, C (P s i)
  unit : ∀ s i, ‖P s i‖ = 1
  tr : X →ₗ[ℝ] ℝ
  trace : ∀ s i, tr (P s i) = 1
  range : ∀ {x}, C x → ‖x‖ ≤ tr x ∧ tr x ≤ 2 * ‖x‖
  E : Bool → Index → X →ₗ[ℝ] ℝ
  eval : ∀ s i {x}, C x → 0 ≤ E s i x ∧ E s i x ≤ ‖x‖ ∧ tr x - E s i x ≤ ‖x‖
  self : ∀ s i, E s i (P s i) = 1

namespace Frame
variable (f : Frame C)

def Leaf (s : Bool) (x : X) := ∃ i, x = ‖x‖ • f.P s i

def Pair (s : Bool) (x : X) :=
  ∃ y z, f.Leaf s y ∧ f.Leaf s z ∧ x = y+z

structure Geometry : Prop where
  extreme : ∀ s i {x y} (a : ℝ), C x → C y → x+y = a • f.P s i →
    x = ‖x‖ • f.P s i
  cross : ∀ s i j {x}, C x →
    (f.tr x / 8 ≤ f.E s i x + f.E (!s) j x) ∧
    ((2 * ‖x‖ - f.tr x) / 8 ≤ 2 * ‖x‖ - f.E s i x - f.E (!s) j x)
  spread : ∀ s i j {x}, C x → f.E s i x - f.E s j x ≤ 0.85 * ‖x‖
  disjoint : ∀ s {x}, x ≠ 0 → f.Pair s x → ¬ f.Pair (!s) x
  thin : ∀ s {x}, f.Pair s x → f.tr x ≤ 1.161 * ‖x‖
  near : ∀ s i {x}, f.Pair s x → 0.36 * ‖x‖ ≤ f.E s i x
  extract : ∀ s {x y}, f.Leaf s x → C y → f.Pair (!s) (x+y) →
    ‖x‖ ≤ 0.583 * ‖x+y‖

theorem leaf_trace {s x} (h : f.Leaf s x) : f.tr x = ‖x‖ := by
  obtain ⟨i, hi⟩ := h
  calc
    _ = f.tr (‖x‖ • f.P s i) := congrArg _ hi
    _ = _ := by simp [f.trace]

theorem single {s x} (h : f.Leaf s x) : f.Pair s x :=
  ⟨x, 0, h, ⟨0, by simp⟩, by simp⟩

def low (s : Bool) (i : Index) (x : X) :=
  0.025 * (2 * ‖x‖ - f.tr x) - 0.4 * (‖x‖ - f.E s i x)

def high (s : Bool) (i : Index) (x : X) :=
  0.625 * f.E s i x - 0.025 * ‖x‖

def Fits (x : X) (v : ℝ) : Prop :=
  ∀ s, orient s v ≤ 1.025 * ‖x‖ ∧
    (f.Leaf s x → orient s v = 1.025 * ‖x‖) ∧
    (¬ f.Leaf s x → orient s v ≤ 0.195 * ‖x‖ ∧ ∀ i, orient s v ≤ f.high s i x) ∧
    (¬ f.Pair (!s) x → ∀ i, f.low s i x ≤ orient s v) ∧
    (f.Pair s x → 0.195 * ‖x‖ ≤ orient s v)

theorem regular (g : f.Geometry) {x} (hx : C x) :
    ∃ v : ℝ, ∀ s, orient s v ≤ 0.025 * ‖x‖ ∧
      ∀ i, f.low s i x ≤ orient s v ∧ orient s v ≤ f.high s i x := by
  have hn := norm_nonneg x
  obtain ⟨ht, hu⟩ := f.range hx
  have lo (s i) : f.low s i x ≤ 0.025 * ‖x‖ := by
    unfold low
    linarith [(f.eval s i hx).2.1]
  have hi (s i) : -0.025 * ‖x‖ ≤ f.high s i x := by
    unfold high
    linarith [(f.eval s i hx).1]
  have same (s i j) : f.low s i x ≤ f.high s j x := by
    unfold low high
    linarith [g.spread s i j hx, (f.eval s j hx).1]
  have ll (i j) : f.low true i x ≤ -f.low false j x := by
    unfold low
    have h := (g.cross true i j hx).2
    simp only [Bool.not_true] at h
    linarith
  have hh (i j) : -f.high false i x ≤ f.high true j x := by
    unfold high
    have h := (g.cross true j i hx).1
    simp only [Bool.not_true] at h
    linarith
  let S : Set ℝ := {a | a = -0.025 * ‖x‖ ∨ (∃ i, a = f.low true i x) ∨
    ∃ i, a = -f.high false i x}
  have hnS : S.Nonempty := ⟨_, Or.inl rfl⟩
  have ub : ∀ a ∈ S, a ≤ 0.025 * ‖x‖ := by
    rintro a (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · linarith
    · exact lo true i
    · linarith [hi false i]
  have hb : BddAbove S := ⟨_, ub⟩
  refine ⟨sSup S, ?_⟩
  intro s
  cases s
  · simp only [orient, Bool.false_eq_true, if_false]
    constructor
    · have h := le_csSup hb (show -0.025 * ‖x‖ ∈ S from Or.inl rfl)
      linarith
    intro i
    constructor
    · apply le_neg.mpr
      apply csSup_le hnS
      rintro a (rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
      · linarith [lo false i]
      · exact ll j i
      · exact neg_le_neg (same false i j)
    · have h := le_csSup hb (show -f.high false i x ∈ S from Or.inr (Or.inr ⟨i,rfl⟩))
      linarith
  · simp only [orient, if_true]
    refine ⟨csSup_le hnS ub, fun i => ⟨le_csSup hb (Or.inr (Or.inl ⟨i,rfl⟩)), ?_⟩⟩
    apply csSup_le hnS
    rintro a (rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact hi true i
    · exact same true j i
    · exact hh j i

open scoped Classical
theorem onPair (g : f.Geometry) {s x} (hx : C x) (hne : x ≠ 0) (hp : f.Pair s x) :
    ∃ v, f.Fits x v := by
  have hn := norm_nonneg x
  have hd := g.disjoint s hne hp
  let v := if f.Leaf s x then 1.025 * ‖x‖ else 0.195 * ‖x‖
  have hv : 0.195 * ‖x‖ ≤ v ∧ v ≤ 1.025 * ‖x‖ := by
    unfold v
    split <;> constructor <;> linarith
  refine ⟨orient s v, fun t => ?_⟩
  by_cases h : t = s
  · subst t
    rw [twice]
    refine ⟨hv.2, fun hl => if_pos hl, ?_, ?_, fun _ => hv.1⟩
    · intro hl
      have he : v = 0.195 * ‖x‖ := if_neg hl
      refine ⟨he.le, fun i => ?_⟩
      unfold high
      linarith [g.near s i hp]
    · intro _ i
      unfold low
      linarith [hv.1, (f.range hx).1, (f.eval s i hx).2.1]
  · have he : t = !s := by cases t <;> cases s <;> simp_all
    subst t
    rw [flip, twice, Bool.not_not]
    refine ⟨by linarith [hv.1], fun hl => (hd (f.single hl)).elim,
      fun _ => ⟨by linarith [hv.1], fun i => ?_⟩, fun hh => (hh hp).elim,
      fun hh => (hd hh).elim⟩
    unfold high
    linarith [hv.1, (f.eval (!s) i hx).1]

theorem feasible (g : f.Geometry) {x} (hx : C x) : ∃ v, f.Fits x v := by
  by_cases hz : x = 0
  · subst x
    exact ⟨0, by intro s; cases s <;> simp [orient, high, low]⟩
  by_cases h : ∃ s, f.Pair s x
  · obtain ⟨s, hs⟩ := h
    exact f.onPair g hx hz hs
  obtain ⟨v,hv⟩ := f.regular g hx
  refine ⟨v, fun s => ?_⟩
  have hn := norm_nonneg x
  have hb := (hv s).1
  exact ⟨by linarith, fun hl => (h ⟨s,f.single hl⟩).elim,
    fun _ => ⟨by linarith, fun i => ((hv s).2 i).2⟩,
    fun _ i => ((hv s).2 i).1, fun hp => (h ⟨s,hp⟩).elim⟩

theorem leaf_scale {s x} {a : ℝ} (ha : 0 ≤ a) (h : f.Leaf s x) : f.Leaf s (a • x) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ha, mul_smul]
  exact congrArg (a • ·) hi

theorem pair_scale {s x} {a : ℝ} (ha : 0 ≤ a) (h : f.Pair s x) : f.Pair s (a • x) := by
  obtain ⟨y,z,hy,hz,rfl⟩ := h
  exact ⟨_,_,f.leaf_scale ha hy,f.leaf_scale ha hz,smul_add _ _ _⟩

theorem fits_scale {x v} {a : ℝ} (ha : 0 < a) (h : f.Fits x v) :
    f.Fits (a • x) (a*v) := by
  intro s
  have leaf : f.Leaf s (a • x) ↔ f.Leaf s x := by
    refine ⟨fun hh => ?_, f.leaf_scale ha.le⟩
    simpa [inv_smul_smul₀ ha.ne'] using f.leaf_scale (inv_pos.mpr ha).le hh
  have pair (t) : f.Pair t (a • x) ↔ f.Pair t x := by
    refine ⟨fun hh => ?_, f.pair_scale ha.le⟩
    simpa [inv_smul_smul₀ ha.ne'] using f.pair_scale (inv_pos.mpr ha).le hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h s
  simp only [leaf, pair, scale, low, high, map_smul, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg ha.le]
  refine ⟨?_, fun hl => ?_, fun hl => ⟨?_, fun i => ?_⟩, fun hp i => ?_, fun hp => ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h₁ ha.le]
  · rw [h₂ hl]; ring
  · linarith only [mul_le_mul_of_nonneg_left (h₃ hl).1 ha.le]
  · have ht := mul_le_mul_of_nonneg_left ((h₃ hl).2 i) ha.le
    unfold high at ht
    linarith only [ht]
  · have ht := mul_le_mul_of_nonneg_left (h₄ hp i) ha.le
    unfold low at ht
    linarith only [ht]
  · linarith only [mul_le_mul_of_nonneg_left (h₅ hp) ha.le]

theorem extension (g : f.Geometry) :
    ∃ F : X → ℝ, (∀ x, C x → f.Fits x (F x)) ∧
      ∀ (a : ℝ) x, 0 ≤ a → C x → F (a • x) = a * F x := by
  classical
  let u (x : X) := if hx : C x then Classical.choose (f.feasible g hx) else 0
  refine ⟨fun x => ‖x‖ * u (‖x‖⁻¹ • x), ?_, ?_⟩
  · intro x hx
    by_cases hz : x = 0
    · subst x
      intro s
      cases s <;> simp [orient, high, low]
    have hn := norm_pos_iff.mpr hz
    have hp := f.mul (inv_pos.mpr hn).le hx
    have hv : f.Fits (‖x‖⁻¹ • x) (u (‖x‖⁻¹ • x)) := by
      unfold u
      rw [dif_pos hp]
      exact Classical.choose_spec (f.feasible g hp)
    simpa only [smul_inv_smul₀ hn.ne'] using f.fits_scale hn hv
  · intro a x ha _
    rcases ha.eq_or_lt with h | h
    · simp [← h]
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg ha, mul_inv_rev, mul_smul,
      inv_smul_smul₀ h.ne', mul_assoc]

variable {F : X → ℝ}

theorem mixed (g : f.Geometry) (hf : ∀ x, C x → f.Fits x (F x)) (s : Bool)
    {x y} (hx : C x) (hy : C y) (hl : f.Leaf s x) (ho : ¬ f.Leaf s y)
    (hw : ¬ f.Leaf (!s) (x+y)) :
    orient s (F x) + orient s (F y) - orient s (F (x+y)) ≤ ‖x+y‖ := by
  have hz := f.add hx hy
  have ex := (hf x hx s).2.1 hl
  have ey := (hf y hy s).2.2.1 ho
  by_cases hp : f.Pair (!s) (x+y)
  · have ez := ((hf _ hz (!s)).2.2.1 hw).1
    rw [flip] at ez
    have hm := f.mono hy hx
    rw [add_comm] at hm
    linarith only [ex, ey.1, ez, hm, g.extract s hl hy hp, norm_nonneg (x+y)]
  obtain ⟨i,hi⟩ := hl
  have he : f.E s i x = ‖x‖ := by
    calc
      _ = f.E s i (‖x‖ • f.P s i) := congrArg _ hi
      _ = _ := by simp [f.self]
  have et := (f.eval s i hz).2.1
  have eu := (f.eval s i hy).2.2
  have ew := (hf _ hz s).2.2.2.1 hp i
  have ev := ey.2 i
  unfold high at ev
  unfold low at ew
  rw [map_add, he] at et
  rw [map_add, map_add, he, f.leaf_trace ⟨i,hi⟩] at ew
  linarith only [et, eu, ew, ev, ex, f.mono hx hy]

theorem oneSide (g : f.Geometry) (hf : ∀ x, C x → f.Fits x (F x)) (s : Bool)
    {x y} (hx : C x) (hy : C y) :
    orient s (F x) + orient s (F y) - orient s (F (x+y)) ≤ ‖x+y‖ := by
  have hz := f.add hx hy
  have hn := norm_nonneg (x+y)
  by_cases hw : f.Leaf (!s) (x+y)
  · obtain ⟨i,hi⟩ := hw
    have lx : f.Leaf (!s) x := ⟨i, g.extreme _ _ _ hx hy hi⟩
    have ly : f.Leaf (!s) y := ⟨i, g.extreme _ _ _ hy hx ((add_comm y x).trans hi)⟩
    have ex := (hf x hx (!s)).2.1 lx
    have ey := (hf y hy (!s)).2.1 ly
    have ez := (hf _ hz (!s)).2.1 ⟨i,hi⟩
    rw [flip] at ex ey ez
    linarith only [ex,ey,ez,hn,norm_add_le x y]
  by_cases lx : f.Leaf s x
  · by_cases ly : f.Leaf s y
    · have hp : f.Pair s (x+y) := ⟨x,y,lx,ly,rfl⟩
      have ht := g.thin s hp
      rw [map_add, f.leaf_trace lx, f.leaf_trace ly] at ht
      linarith only [ht,hn,(hf _ hx s).1,(hf _ hy s).1,(hf _ hz s).2.2.2.2 hp]
    exact f.mixed g hf s hx hy lx ly hw
  by_cases ly : f.Leaf s y
  · rw [add_comm x y, add_comm (orient s (F x))]
    exact f.mixed g hf s hy hx ly lx (by rwa [add_comm])
  have ez := ((hf _ hz (!s)).2.2.1 hw).1
  rw [flip] at ez
  have hm := f.mono hy hx
  rw [add_comm] at hm
  linarith only [hn,ez,hm,f.mono hx hy,((hf _ hx s).2.2.1 lx).1,((hf _ hy s).2.2.1 ly).1]

theorem defect (g : f.Geometry) (hf : ∀ x, C x → f.Fits x (F x))
    {x y} (hx : C x) (hy : C y) : |F (x+y) - F x - F y| ≤ ‖x+y‖ := by
  have a := f.oneSide g hf true hx hy
  have b := f.oneSide g hf false hx hy
  simp [orient] at a b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/- A rational chart: adjust the second horizontal coordinate so that
   the last vertical coordinate can be rational as well. -/
def re (s : Bool) (i : Index) : ℝ :=
  if s then (if i.val = 0 then 2/5 else -2/5)
  else if i.val = 0 then 1/2500 else if i.val = 1 then -(2/5)*(1999999/999999000) else 0

def im (s : Bool) (i : Index) : ℝ :=
  if s then 0 else if i.val = 2 then -(2/5)*(999999/1000000) else 2/5

def mass (s : Bool) (i : Index) : ℝ := 1 + re s i ^ 2 + im s i ^ 2

def overlap (a b c d : ℝ) : ℝ :=
  (1 + 2*(a*c+b*d) + (a^2+b^2)*(c^2+d^2)) /
  ((1+a^2+b^2)*(1+c^2+d^2))

def L (s : Bool) (i : Index) := mass s i • f.P s i

/-- Coordinates, rank-one evaluations and the spectral bounds for
    traceless sums and differences of two rank-one projections. -/
structure Chart where
  p : X →ₗ[ℝ] ℝ
  u : X →ₗ[ℝ] ℝ
  v : X →ₗ[ℝ] ℝ
  ext : ∀ {x y}, p x = p y → u x = u y → v x = v y → f.tr x = f.tr y → x = y
  bound : ∀ {x}, C x → p x ≤ ‖x‖
  first : ∀ s i, p (f.L s i) = 1
  realPart : ∀ s i, u (f.L s i) = re s i
  imagPart : ∀ s i, v (f.L s i) = im s i
  test : ℝ → ℝ → X →ₗ[ℝ] ℝ
  positive : ∀ a b {x}, C x → 0 ≤ test a b x
  born : ∀ a b s i, test a b (f.P s i) = overlap a b (re s i) (im s i)
  identify : ∀ s i, f.E s i = test (re s i) (im s i)
  B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  symm : ∀ x y, B x y = B y x
  nonneg : ∀ x, 0 ≤ B x x
  faithful : ∀ x, f.tr x = 0 → B x x = 0 → x = 0
  radius : ∀ {x}, C x → B x x = (2 * ‖x‖ - f.tr x)^2
  pairing : ∀ s i x, B (f.P s i) x = 2 * f.E s i x - f.tr x

theorem rigid (d : f.Chart) (s i) {x y} (a : ℝ) (hx : C x) (hy : C y)
    (he : x+y = a • f.P s i) : x = ‖x‖ • f.P s i := by
  have ht := congrArg f.tr he
  have hu := congrArg (f.E s i) he
  simp only [map_add,map_smul,smul_eq_mul,f.self,f.trace,mul_one] at ht hu
  have h1 := (f.range hx).1
  have h2 := (f.range hy).1
  have h3 := (f.eval s i hx).2.1
  have h4 := (f.eval s i hy).2.1
  have tx : f.tr x = ‖x‖ := by linarith
  have ex : f.E s i x = ‖x‖ := by linarith
  apply sub_eq_zero.mp
  apply d.faithful
  · simp [tx,f.trace]
  · simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [d.symm x (f.P s i),d.radius hx,d.pairing,d.pairing,f.trace,f.self,tx,ex]
    ring

theorem cauchy (d : f.Chart) (z x : X) :
    d.B z x ^ 2 ≤ d.B z z * d.B x x := by
  have h : ∀ a : ℝ, 0 ≤ d.B z z * (a*a) + 2*d.B z x*a + d.B x x := by
    intro a
    have ha := d.nonneg (a • z + x)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at ha
    rw [d.symm x z] at ha
    linarith only [ha]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

theorem radius_bound (d : f.Chart) {x} (hx : C x) (z : X) {r : ℝ} (hr : 0 ≤ r)
    (hz : d.B z z ≤ 4*r^2) :
    |d.B z x| ≤ 2 * (r * min (f.tr x) (2*‖x‖ - f.tr x)) := by
  have ht := (f.range hx).1
  have hu := (f.range hx).2
  rw [min_eq_right (by linarith : 2*‖x‖ - f.tr x ≤ f.tr x)]
  have h := (f.cauchy d z x).trans (mul_le_mul_of_nonneg_right hz (d.nonneg x))
  rw [d.radius hx] at h
  have hn := mul_nonneg hr (show 0 ≤ 2*‖x‖ - f.tr x by linarith)
  apply le_of_sq_le_sq _ (by linarith only [hn])
  rw [sq_abs]
  linarith only [h]

theorem spectral (d : f.Chart) : ∀ s i t j (r : ℝ) {x}, C x → 0 ≤ r →
    (f.E s i (f.P t j) ≤ r^2 →
      |f.E s i x + f.E t j x - f.tr x| ≤ r * min (f.tr x) (2*‖x‖ - f.tr x)) ∧
    (1 - f.E s i (f.P t j) ≤ r^2 →
      |f.E s i x - f.E t j x| ≤ r * min (f.tr x) (2*‖x‖ - f.tr x)) := by
  intro s i t j r x hx hr
  have hp : d.B (f.P s i) (f.P s i) = 1 := by rw [d.pairing,f.self,f.trace]; norm_num
  have hq : d.B (f.P t j) (f.P t j) = 1 := by rw [d.pairing,f.self,f.trace]; norm_num
  constructor
  · intro h
    have hz : d.B (f.P s i + f.P t j) (f.P s i + f.P t j) ≤ 4*r^2 := by
      simp only [map_add,LinearMap.add_apply,hp,hq]
      rw [d.symm (f.P t j) (f.P s i),d.pairing,f.trace]
      linarith only [h]
    have he := f.radius_bound d hx _ hr hz
    rw [map_add,LinearMap.add_apply,d.pairing,d.pairing] at he
    obtain ⟨ha,hb⟩ := abs_le.mp he
    exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩
  · intro h
    have hz : d.B (f.P s i - f.P t j) (f.P s i - f.P t j) ≤ 4*r^2 := by
      simp only [map_sub,LinearMap.sub_apply,hp,hq]
      rw [d.symm (f.P t j) (f.P s i),d.pairing,f.trace]
      linarith only [h]
    have he := f.radius_bound d hx _ hr hz
    rw [map_sub,LinearMap.sub_apply,d.pairing,d.pairing] at he
    obtain ⟨ha,hb⟩ := abs_le.mp he
    exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩

theorem mass_bounds (s i) : 1 ≤ mass s i ∧ mass s i ≤ 1.161 := by
  cases s <;> fin_cases i <;> norm_num [mass, re, im]

set_option maxHeartbeats 2000000 in
theorem cross_numbers (s i j) :
    overlap (re s i) (im s i) (re (!s) j) (im (!s) j) ≤ (7/8)^2 ∧
    overlap (6.25*re s i) (6.25*im s i) (re (!s) j) (im (!s) j) ≤ 0.2383 := by
  cases s <;> fin_cases i <;> fin_cases j <;> norm_num [overlap, re, im]

set_option maxHeartbeats 2000000 in
theorem within_numbers (s i j) :
    0.36 ≤ overlap (re s i) (im s i) (re s j) (im s j) := by
  cases s <;> fin_cases i <;> fin_cases j <;> norm_num [overlap, re, im]

set_option maxHeartbeats 1000000 in
theorem test_numbers (s i) :
    0.4756 ≤ overlap (6.25*re s i) (6.25*im s i) (re s i) (im s i) := by
  cases s <;> fin_cases i <;> norm_num [overlap, re, im]

theorem trace_L (s i) : f.tr (f.L s i) = mass s i := by simp [L, f.trace]

theorem pair_form {s x} (hp : f.Pair s x) :
    ∃ (i j : Index) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ x = a • f.L s i + b • f.L s j := by
  obtain ⟨y,z,⟨i,hi⟩,⟨j,hj⟩,rfl⟩ := hp
  have hi' : 0 < mass s i := lt_of_lt_of_le zero_lt_one (mass_bounds s i).1
  have hj' : 0 < mass s j := lt_of_lt_of_le zero_lt_one (mass_bounds s j).1
  refine ⟨i,j,‖y‖ / mass s i,‖z‖ / mass s j,div_nonneg (norm_nonneg _) hi'.le,
    div_nonneg (norm_nonneg _) hj'.le,?_⟩
  rw [L,L,smul_smul,smul_smul,div_mul_cancel₀ _ hi'.ne',div_mul_cancel₀ _ hj'.ne']
  exact congrArg₂ (· + ·) hi hj

theorem positive_plane (d : f.Chart) {x} (hp : f.Pair true x) :
    d.v x = 0 ∧ f.tr x = 1.16 * d.p x := by
  obtain ⟨i,j,a,b,_,_,rfl⟩ := f.pair_form hp
  simp only [map_add,map_smul,smul_eq_mul,d.imagPart,d.first,f.trace_L]
  fin_cases i <;> fin_cases j <;> norm_num [mass,re,im] <;> ring

set_option maxHeartbeats 1500000 in
theorem separate (d : f.Chart) {x} (hp : f.Pair true x) (hm : f.Pair false x) :
    x = 0 := by
  obtain ⟨hv,ht⟩ := f.positive_plane d hp
  obtain ⟨i,j,a,b,ha,hb,rfl⟩ := f.pair_form hm
  simp only [map_add,map_smul,smul_eq_mul,d.imagPart,d.first,f.trace_L] at hv ht
  have h : a + b = 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [mass,re,im] at hv ht <;>
      linarith only [hv,ht,ha,hb]
  rw [show a = 0 by linarith, show b = 0 by linarith]
  simp

theorem thin (d : f.Chart) {s x} (hp : f.Pair s x) :
    f.tr x ≤ 1.161 * ‖x‖ := by
  have hx : C x := by
    obtain ⟨y,z,⟨i,hi⟩,⟨j,hj⟩,rfl⟩ := hp
    exact f.add (hi.symm ▸ f.mul (norm_nonneg y) (f.pos s i) : C y)
      (hj.symm ▸ f.mul (norm_nonneg z) (f.pos s j) : C z)
  have h := d.bound hx
  obtain ⟨i,j,a,b,ha,hb,rfl⟩ := f.pair_form hp
  simp only [map_add,map_smul,smul_eq_mul,d.first,f.trace_L] at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left (mass_bounds s i).2 ha,
    mul_le_mul_of_nonneg_left (mass_bounds s j).2 hb]

theorem pair_estimate {s x} (hp : f.Pair s x) (T : X →ₗ[ℝ] ℝ) (k : ℝ)
    (ht : ∀ i, T (f.P s i) ≤ k) : T x ≤ k * f.tr x := by
  obtain ⟨y,z,⟨i,hi⟩,⟨j,hj⟩,rfl⟩ := hp
  rw [hi,hj]
  simp only [map_add,map_smul,smul_eq_mul,f.trace]
  linarith only [mul_le_mul_of_nonneg_left (ht i) (norm_nonneg y),
    mul_le_mul_of_nonneg_left (ht j) (norm_nonneg z)]

theorem extraction (d : f.Chart) (s) {x y} (hl : f.Leaf s x) (hy : C y)
    (hp : f.Pair (!s) (x+y)) : ‖x‖ ≤ 0.583 * ‖x+y‖ := by
  obtain ⟨i,hi⟩ := hl
  let T := d.test (6.25 * re s i) (6.25 * im s i)
  have h := f.pair_estimate hp T 0.2383 (fun j => by
    unfold T
    rw [d.born]
    exact (cross_numbers s i j).2)
  have ht : 0.4756 * ‖x‖ ≤ T x := by
    calc
      _ ≤ ‖x‖ * T (f.P s i) := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        unfold T
        rw [d.born]
        exact test_numbers s i
      _ = T x := by conv => rhs; rw [hi,map_smul,smul_eq_mul]
  rw [map_add] at h
  have hy' : 0 ≤ T y := d.positive _ _ hy
  linarith only [ht,h,hy',f.thin d hp,norm_nonneg (x+y)]

theorem geometry (d : f.Chart) : f.Geometry where
  extreme := f.rigid d
  cross := by
    intro s i j x hx
    have h := (f.spectral d s i (!s) j (7/8) hx (by norm_num)).1 (by
      rw [d.identify,d.born]
      exact (cross_numbers s i j).1)
    obtain ⟨ha,hb⟩ := abs_le.mp h
    constructor
    · linarith only [ha,min_le_left (f.tr x) (2*‖x‖ - f.tr x)]
    · linarith only [hb,min_le_right (f.tr x) (2*‖x‖ - f.tr x)]
  spread := by
    intro s i j x hx
    have h := (f.spectral d s i s j 0.85 hx (by norm_num)).2 (by
      rw [d.identify,d.born]
      linarith only [within_numbers s i j])
    linarith only [(abs_le.mp h).2,min_le_left (f.tr x) (2*‖x‖ - f.tr x),
      min_le_right (f.tr x) (2*‖x‖ - f.tr x)]
  disjoint := by
    intro s x hn hp hm
    cases s
    · exact hn (f.separate d hm hp)
    · exact hn (f.separate d hp hm)
  thin := fun _ _ hp => f.thin d hp
  near := by
    intro s i x hp
    have h := f.pair_estimate hp (-f.E s i) (-0.36) (fun j => by
      rw [LinearMap.neg_apply,d.identify,d.born]
      exact neg_le_neg (within_numbers s i j))
    rw [LinearMap.neg_apply] at h
    obtain ⟨y,z,hy,hz,rfl⟩ := hp
    rw [map_add,map_add,f.leaf_trace hy,f.leaf_trace hz] at h
    rw [map_add]
    linarith only [h,norm_add_le y z]
  extract := fun s _ _ hl hy hp => f.extraction d s hl hy hp

def weight : ℝ := 2999998 * 1000000 / 999999
def half : ℝ := (2999998 + weight) / 2

theorem balance (d : f.Chart) :
    half • f.L true 0 + half • f.L true 1 =
    (1999999 : ℝ) • f.L false 0 + (999999 : ℝ) • f.L false 1 +
    weight • f.L false 2 := by
  apply d.ext <;>
    simp only [map_add,map_smul,smul_eq_mul,d.first,d.realPart,d.imagPart,f.trace_L] <;>
    norm_num [mass,re,im,half,weight]

theorem distance (d : f.Chart) (hf : ∀ x, C x → f.Fits x (F x)) (l : X →ₗ[ℝ] ℝ) :
    ∃ x, C x ∧ ‖x‖ = 1 ∧ 41/40 ≤ |F x - l x| := by
  by_contra h
  have sign (s i) : 0 < orient s (l (f.L s i)) := by
    have hl : f.Leaf s (f.P s i) := ⟨i, by rw [f.unit, one_smul]⟩
    have he := (hf _ (f.pos s i) s).2.1 hl
    rw [f.unit] at he
    have hlt : |F (f.P s i) - l (f.P s i)| < 41/40 :=
      lt_of_not_ge (fun hh => h ⟨_, f.pos s i, f.unit s i, hh⟩)
    rw [L,map_smul,smul_eq_mul,scale]
    apply mul_pos (lt_of_lt_of_le zero_lt_one (mass_bounds s i).1)
    obtain ⟨ha,hb⟩ := abs_lt.mp hlt
    cases s <;> simp only [orient, Bool.false_eq_true, if_false, if_true] at he ⊢ <;> linarith
  have hp (i) : 0 < l (f.L true i) := sign true i
  have hm (i) : l (f.L false i) < 0 := neg_pos.mp (sign false i)
  have hb := congrArg l (f.balance d)
  simp only [map_add,map_smul,smul_eq_mul] at hb
  have hw : 0 < weight := by norm_num [weight]
  have hh : 0 < half := by unfold half; linarith
  linarith only [hb,mul_pos hh (hp 0),mul_pos hh (hp 1),hm 0,hm 1,
    mul_neg_of_pos_of_neg hw (hm 2)]

theorem witness (d : f.Chart) :
    ∃ F : X → ℝ,
      (∀ (a : ℝ) x, 0 ≤ a → C x → F (a • x) = a * F x) ∧
      (∀ x y, C x → C y → |F (x+y) - F x - F y| ≤ ‖x+y‖) ∧
      (∀ x, C x → |F x| ≤ 41/40 * ‖x‖) ∧
      (∀ l : X →ₗ[ℝ] ℝ, ∃ x, C x ∧ ‖x‖ = 1 ∧ 41/40 ≤ |F x - l x|) := by
  have g := f.geometry d
  obtain ⟨F,hf,hh⟩ := f.extension g
  refine ⟨F,hh,fun _ _ hx hy => f.defect g hf hx hy,?_,f.distance d hf⟩
  intro x hx
  have hp := (hf _ hx true).1
  have hm := (hf _ hx false).1
  simp [orient] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem lower (d : f.Chart) {K : ℝ} (hk : ConeBound C K) : 41/40 ≤ K := by
  obtain ⟨F,hh,hd,_,hl⟩ := f.witness d
  obtain ⟨l,h⟩ := hk F 1 zero_le_one hh (by simpa using hd)
  obtain ⟨x,hx,hu,he⟩ := hl l
  have ht := h x hx
  rw [hu,mul_one,mul_one] at ht
  exact he.trans ht

end Frame

open Frame

/-- Standard two-by-two Hermitian coordinate identities. No selected
    directions or stability estimates occur in this interface.
    The bilinear form is twice the trace pairing minus the product of traces. -/
structure Model (C : X → Prop) where
  add : ∀ {x y}, C x → C y → C (x+y)
  mul : ∀ {a : ℝ} {x}, 0 ≤ a → C x → C (a • x)
  mono : ∀ {x y}, C x → C y → ‖x‖ ≤ ‖x+y‖
  tr : X →ₗ[ℝ] ℝ
  p : X →ₗ[ℝ] ℝ
  u : X →ₗ[ℝ] ℝ
  v : X →ₗ[ℝ] ℝ
  ext : ∀ {x y}, p x = p y → u x = u y → v x = v y → tr x = tr y → x = y
  bound : ∀ {x}, C x → p x ≤ ‖x‖
  range : ∀ {x}, C x → ‖x‖ ≤ tr x ∧ tr x ≤ 2 * ‖x‖
  rank : ℝ → ℝ → X
  pos : ∀ a b, C (rank a b)
  first : ∀ a b, p (rank a b) = 1
  realPart : ∀ a b, u (rank a b) = a
  imagPart : ∀ a b, v (rank a b) = b
  trace : ∀ a b, tr (rank a b) = 1+a^2+b^2
  size : ∀ a b, ‖rank a b‖ = 1+a^2+b^2
  test : ℝ → ℝ → X →ₗ[ℝ] ℝ
  value : ∀ a b x, (1+a^2+b^2) * test a b x =
    p x + 2*(a*u x+b*v x) + (a^2+b^2)*(tr x - p x)
  eval : ∀ a b {x}, C x → 0 ≤ test a b x ∧ test a b x ≤ ‖x‖ ∧ tr x - test a b x ≤ ‖x‖
  B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  symm : ∀ x y, B x y = B y x
  nonneg : ∀ x, 0 ≤ B x x
  faithful : ∀ x, tr x = 0 → B x x = 0 → x = 0
  radius : ∀ {x}, C x → B x x = (2 * ‖x‖ - tr x)^2
  pairing : ∀ a b x, B (rank a b) x = (1+a^2+b^2)*(2*test a b x - tr x)

namespace Model
variable (m : Model C)

def projection (a b : ℝ) := (1+a^2+b^2)⁻¹ • m.rank a b

theorem denominator (a b : ℝ) : 0 < 1+a^2+b^2 := by
  linarith [sq_nonneg a, sq_nonneg b]

theorem evaluate (a b c d : ℝ) :
    m.test a b (m.projection c d) = overlap a b c d := by
  unfold overlap projection
  rw [map_smul,smul_eq_mul,eq_div_iff (mul_pos (denominator a b) (denominator c d)).ne']
  have h := m.value a b (m.rank c d)
  rw [m.first,m.realPart,m.imagPart,m.trace] at h
  rw [mul_comm (_⁻¹ * _),mul_assoc,← mul_assoc (1+c^2+d^2),mul_inv_cancel₀
    (denominator c d).ne',one_mul,h]
  ring

def frame : Frame C where
  add := m.add
  mul := m.mul
  mono := m.mono
  P := fun s i => m.projection (re s i) (im s i)
  pos := fun _ _ => m.mul (inv_pos.mpr (denominator _ _)).le (m.pos _ _)
  unit := by
    intro s i
    rw [projection,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (denominator _ _)).le,
      m.size,inv_mul_cancel₀ (denominator _ _).ne']
  tr := m.tr
  trace := by
    intro s i
    rw [projection,map_smul,smul_eq_mul,m.trace,inv_mul_cancel₀ (denominator _ _).ne']
  range := m.range
  E := fun s i => m.test (re s i) (im s i)
  eval := fun _ _ => m.eval _ _
  self := by
    intro s i
    rw [m.evaluate,overlap,div_eq_iff (mul_pos (denominator _ _) (denominator _ _)).ne']
    ring

theorem recover (s i) : m.frame.L s i = m.rank (re s i) (im s i) := by
  change mass s i • m.projection (re s i) (im s i) = _
  rw [mass,projection,smul_inv_smul₀ (denominator _ _).ne']

def chart : m.frame.Chart where
  p := m.p
  u := m.u
  v := m.v
  ext := m.ext
  bound := m.bound
  first := by intro s i; rw [m.recover,m.first]
  realPart := by intro s i; rw [m.recover,m.realPart]
  imagPart := by intro s i; rw [m.recover,m.imagPart]
  test := m.test
  positive := fun a b _ hx => (m.eval a b hx).1
  born := fun _ _ _ _ => m.evaluate _ _ _ _
  identify := fun _ _ => rfl
  B := m.B
  symm := m.symm
  nonneg := m.nonneg
  faithful := m.faithful
  radius := m.radius
  pairing := by
    intro s i x
    change m.B (m.projection (re s i) (im s i)) x = _
    rw [projection,map_smul,LinearMap.smul_apply,smul_eq_mul,m.pairing,
      inv_mul_cancel_left₀ (denominator _ _).ne']
    rfl

theorem lower {K : ℝ} (hk : ConeBound C K) (model : Model C) : 41/40 ≤ K :=
  model.frame.lower model.chart hk

end Model
end ConeStability.FiveRays
