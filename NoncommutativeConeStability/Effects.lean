import NoncommutativeConeStability.Base
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace ConeStability.Effects
open Set

section Ray

variable {f : ℝ → ℝ} {ε B : ℝ}

def RayDefect (f : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → |f (x + y) - f x - f y| ≤ ε

private def excess (f : ℝ → ℝ) (ε s t : ℝ) :=
  |s * f t - t * f s| - (s + t) * ε

private theorem swap (s t : ℝ) : excess f ε s t = excess f ε t s := by
  unfold excess
  rw [abs_sub_comm, add_comm s]

private theorem step (hd : RayDefect f ε) {s t : ℝ} (ht : 0 < t) (hle : t < s)
    (hs : s ≤ 1) : excess f ε s t ≤ excess f ε (s-t) t := by
  have d := hd (s-t) t (by linarith) ht.le (by linarith)
  rw [sub_add_cancel] at d
  have m := mul_le_mul_of_nonneg_left d ht.le
  rw [← abs_of_pos ht, ← abs_mul] at m
  unfold excess
  have a := abs_sub ((s-t) * f t - t * f (s-t)) (t * (f s - f (s-t) - f t))
  rw [show (s-t) * f t - t * f (s-t) - t * (f s - f (s-t) - f t) =
    s * f t - t * f s by ring] at a
  rw [abs_of_pos ht] at m
  linarith

private theorem reduce (hd : RayDefect f ε) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (s : ℝ) (hs : 0 < s) (hu : s ≤ 1) (hn : s ≤ n * t) :
    ∃ u, 0 < u ∧ u ≤ t ∧ excess f ε s t ≤ excess f ε u t := by
  induction n generalizing s with
  | zero => simp at hn; linarith
  | succ n ih =>
    rcases le_or_gt s t with h|h
    · exact ⟨s, hs, h, le_rfl⟩
    push_cast at hn
    obtain ⟨u,h₁,h₂,h₃⟩ := ih (s-t) (by linarith) (by linarith) (by linarith)
    exact ⟨u,h₁,h₂,(step hd ht h hu).trans h₃⟩

private theorem small (hd : RayDefect f ε) (he : 0 ≤ ε)
    (hb : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ B) (hB : 0 < B)
    {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    excess f ε s t ≤ 2 * B * t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (s/t)
  obtain ⟨u,hu,hut,hr⟩ := reduce hd ht.1 n s hs.1 hs.2 ((div_lt_iff₀ ht.1).mp hn).le
  apply hr.trans
  have a := abs_sub (u * f t) (t * f u)
  rw [abs_mul,abs_mul,abs_of_pos hu,abs_of_pos ht.1] at a
  unfold excess
  nlinarith [mul_le_mul_of_nonneg_left (hb t ht) hu.le,
    mul_le_mul_of_nonneg_left (hb u ⟨hu,hut.trans ht.2⟩) ht.1.le,
    mul_nonneg (add_nonneg hu.le ht.1.le) he]

private theorem descend (hd : RayDefect f ε) (he : 0 ≤ ε)
    (hb : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ B) (hB : 0 < B)
    {r : ℝ} (hr : 0 < r) (n : ℕ) (s t : ℝ)
    (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (hn : s+t ≤ n*r) :
    excess f ε s t ≤ 2 * B * r := by
  induction n generalizing s t with
  | zero => simp at hn; linarith [hs.1, ht.1]
  | succ n ih =>
    push_cast at hn
    have aux : ∀ x y : ℝ, x ∈ Ioc (0 : ℝ) 1 → y ∈ Ioc (0 : ℝ) 1 →
        x+y ≤ (n+1 : ℝ)*r → y ≤ x → excess f ε x y ≤ 2 * B * r := by
      intro x y hx hy hxy h
      rcases le_or_gt y r with l|l
      · exact (small hd he hb hB hx hy).trans (by nlinarith)
      rcases h.eq_or_lt with e|e
      · subst x
        simp only [excess, sub_self, abs_zero]
        nlinarith [hy.1]
      apply (step hd hy.1 e hx.2).trans
      exact ih (x-y) y ⟨by linarith, by linarith [hx.2,hy.1]⟩ hy (by linarith)
    rcases le_total t s with h|h
    · exact aux s t hs ht hn h
    rw [swap]
    exact aux t s ht hs (by linarith) h

theorem ray_cross (hd : RayDefect f ε) (he : 0 ≤ ε)
    (hb : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ B)
    {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    |s * f t - t * f s| ≤ (s+t)*ε := by
  by_contra! h
  have hp : 0 < excess f ε s t := sub_pos.mpr h
  have hB : 0 < B+1 := by linarith [hb s hs,abs_nonneg (f s)]
  let r := excess f ε s t / (4*(B+1))
  have hr : 0 < r := div_pos hp (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt ((s+t)/r)
  have k := descend hd he (B := B+1) (fun x hx => by linarith [hb x hx]) hB hr n s t
    hs ht ((div_lt_iff₀ hr).mp hn).le
  have eq : r * (4*(B+1)) = excess f ε s t := div_mul_cancel₀ _ (by linarith)
  linarith

theorem ray_slope (hd : RayDefect f ε) (he : 0 ≤ ε)
    (hb : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ B) :
    ∃ a : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |f t - t*a| ≤ ε := by
  let S := (fun t => (f t - ε) / t) '' Ioc (0 : ℝ) 1
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have ub : ∀ t ∈ Ioc (0 : ℝ) 1, (f t + ε) / t ∈ upperBounds S := by
    rintro t ht _ ⟨s,hs,rfl⟩
    apply (div_le_div_iff₀ hs.1 ht.1).mpr
    linarith [(abs_le.mp (ray_cross hd he hb ht hs)).2]
  refine ⟨sSup S, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with e|e
  · subst t
    simpa using hd 0 0 le_rfl le_rfl (by norm_num)
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨e,ht.2⟩
  have h := le_csSup (show BddAbove S from ⟨_,ub 1 h1⟩)
    (show (f t - ε)/t ∈ S from ⟨t,ht',rfl⟩)
  have k := csSup_le (show S.Nonempty from ⟨_,1,h1,rfl⟩) (ub t ht')
  exact abs_le.mpr (by constructor <;> linarith [(div_le_iff₀ e).mp h,(le_div_iff₀ e).mp k])

end Ray

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E P : X → Prop} {u : X} {v : X → ℝ} {ε c : ℝ}

def Defect (E : X → Prop) (v : X → ℝ) (ε : ℝ) : Prop :=
  ∀ x y, E x → E y → E (x+y) → |v (x+y) - v x - v y| ≤ ε

structure IntervalData (E : X → Prop) (u : X) : Prop where
  zero : E 0
  unit : E u
  ne : u ≠ 0
  compl : ∀ x, E x → E (u-x)
  half : ∀ x, E x → E ((2:ℝ)⁻¹ • x)
  pointed : ∀ x y, E x → E y → x+y = 0 → x = 0

structure Input (E : X → Prop) (u : X) (v : X → ℝ) (ε : ℝ) : Prop where
  nonneg : ∀ x, E x → 0 ≤ v x
  near : |v u - 1| ≤ ε
  defect : Defect E v ε

theorem Input.upper (a : IntervalData E u) (h : Input E u v ε) (x : X) (hx : E x) :
    v x ≤ 1 + 2*ε := by
  have d := h.defect (u-x) x (a.compl x hx) hx (by simpa using a.unit)
  rw [sub_add_cancel] at d
  linarith [(abs_le.mp d).1, (abs_le.mp h.near).2,h.nonneg _ (a.compl x hx)]

noncomputable def reset (v : X → ℝ) (x : X) : ℝ := by
  classical
  exact if x = 0 then 0 else v x

omit [NormedSpace ℝ X] in
@[simp] theorem reset_zero : reset v 0 = 0 := by simp [reset]

omit [NormedSpace ℝ X] in
theorem reset_of_ne {x : X} (hx : x ≠ 0) : reset v x = v x := by simp [reset,hx]

theorem reset_input (a : IntervalData E u) (h : Input E u v ε) :
    Input E u (reset v) ε := by
  have he := (abs_nonneg _).trans h.near
  refine ⟨?_, by rw [reset_of_ne a.ne]; exact h.near, ?_⟩
  · intro x hx
    by_cases e : x = 0
    · simp [e]
    rw [reset_of_ne e]
    exact h.nonneg _ hx
  intro x y hx hy hxy
  by_cases e : x = 0
  · simpa [e] using he
  by_cases d : y = 0
  · simpa [d] using he
  rw [reset_of_ne (show x+y ≠ 0 from fun k => e (a.pointed x y hx hy k)),
    reset_of_ne e,reset_of_ne d]
  exact h.defect x y hx hy hxy

def DigitStep (E P : X → Prop) : Prop :=
  ∀ x, E x → ∃ p y, P p ∧ E y ∧ (2 : ℝ) • x = p+y

/-- A spectral chart reconstructs effects from coordinates and projections from bits. -/
theorem spectral_digit {ι : Type*}
    (spec : ∀ x, E x → ∃ (L : (ι → ℝ) →ₗ[ℝ] X) (s : ι → ℝ),
      L s = x ∧ (∀ i, s i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, (∀ i, t i ∈ Icc (0 : ℝ) 1) → E (L t)) ∧
      (∀ t, (∀ i, t i = 0 ∨ t i = 1) → P (L t))) :
    DigitStep E P := by
  intro x hx
  obtain ⟨L,s,rfl,hs,hE,hP⟩ := spec x hx
  let b : ι → ℝ := fun i => if 1/2 ≤ s i then 1 else 0
  refine ⟨L b, L ((2:ℝ) • s - b), hP b ?_, hE _ ?_, ?_⟩
  · intro i
    unfold b
    split <;> simp
  · intro i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mem_Icc, b]
    split <;> constructor <;> linarith [(hs i).1,(hs i).2]
  rw [map_sub,map_smul,add_sub_cancel]

theorem midpoint (a : IntervalData E u) (hd : Defect E v ε)
    {x p y : X} (hx : E x) (hp : E p) (hy : E y) (eq : (2:ℝ) • x = p+y) :
    |2*v x - v p - v y| ≤ 4*ε := by
  have twice (z : X) : (2:ℝ)⁻¹ • z + (2:ℝ)⁻¹ • z = z := by
    rw [← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
  have d (z : X) (hz : E z) := hd _ _ (a.half _ hz) (a.half _ hz) (by rwa [twice])
  have dp := d p hp
  have dy := d y hy
  rw [twice] at dp dy
  have m : (2:ℝ)⁻¹ • p + (2:ℝ)⁻¹ • y = x := by
    rw [← smul_add, ← eq, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have dm := hd _ _ (a.half _ hp) (a.half _ hy) (by rwa [m])
  rw [m] at dm
  rw [abs_le] at dp dy dm ⊢
  constructor <;> linarith

theorem projection_lift (a : IntervalData E u) (hd : Defect E v ε)
    (inc : ∀ x, P x → E x) (digits : DigitStep E P)
    (φ : X →ₗ[ℝ] ℝ) {b M : ℝ}
    (hp : ∀ p, P p → |v p - φ p| ≤ b)
    (bounded : ∀ x, E x → |v x - φ x| ≤ M) :
    ∀ x, E x → |v x - φ x| ≤ b + 4*ε := by
  let S := (fun x => |v x - φ x|) '' {x | E x}
  have ne : S.Nonempty := ⟨_,u,a.unit,rfl⟩
  have bd : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact bounded x hx
  have ub (x : X) (hx : E x) : |v x - φ x| ≤ sSup S :=
    le_csSup bd ⟨x,hx,rfl⟩
  have h : sSup S ≤ (b + 4*ε + sSup S)/2 := by
    apply csSup_le ne
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,y,hp',hy,eq⟩ := digits x hx
    have heq := congrArg φ eq
    rw [map_smul,smul_eq_mul,map_add] at heq
    have m := midpoint a hd hx (inc p hp') hy eq
    have d := hp p hp'
    have r := ub y hy
    rw [abs_le] at m d r ⊢
    constructor <;> linarith
  intro x hx
  linarith [ub x hx]


def IsState (E : X → Prop) (u : X) (ρ : X →ₗ[ℝ] ℝ) : Prop :=
  ρ u = 1 ∧ ∀ x, E x → 0 ≤ ρ x

theorem positive_upper (a : IntervalData E u) {p : X →ₗ[ℝ] ℝ}
    (hp : ∀ x, E x → 0 ≤ p x) (x : X) (hx : E x) : p x ≤ p u := by
  have d := hp _ (a.compl x hx)
  rwa [map_sub,sub_nonneg] at d

theorem IsState.upper (a : IntervalData E u) {ρ : X →ₗ[ℝ] ℝ}
    (h : IsState E u ρ) (x : X) (hx : E x) : ρ x ≤ 1 :=
  (positive_upper a h.2 x hx).trans_eq h.1

/-- Jordan decomposition with the dual norm computed on centered tests. -/
structure Jordan (E D : X → Prop) (u : X) (φ : X →ₗ[ℝ] ℝ) where
  pos : X →ₗ[ℝ] ℝ
  neg : X →ₗ[ℝ] ℝ
  pos_nonneg : ∀ x, E x → 0 ≤ pos x
  neg_nonneg : ∀ x, E x → 0 ≤ neg x
  split : ∀ x, φ x = pos x - neg x
  norming : ∀ r : ℝ, (∀ x, D x → |2*φ x - φ u| ≤ r) → pos u + neg u ≤ r

variable {φ : X →ₗ[ℝ] ℝ} {D : X → Prop}

theorem jordan_masses (j : Jordan E D u φ)
    (comp : ∀ x, D x → D (u-x)) {L H : ℝ}
    (h : ∀ x, D x → -L ≤ φ x ∧ φ x ≤ H) :
    j.neg u ≤ L ∧ j.pos u ≤ H := by
  have k (x : X) (hx : D x) := h (u-x) (comp x hx)
  have n := j.norming (φ u + 2*L) (by
    intro x hx
    have t := (k x hx).1
    rw [map_sub] at t
    exact abs_le.mpr (by constructor <;> linarith [(h x hx).1]))
  have p := j.norming (2*H - φ u) (by
    intro x hx
    have t := (k x hx).2
    rw [map_sub] at t
    exact abs_le.mpr (by constructor <;> linarith [(h x hx).2]))
  constructor <;> linarith [j.split u]

theorem normalize_positive (a : IntervalData E u)
    (inh : ∃ ρ, IsState E u ρ) (p : X →ₗ[ℝ] ℝ)
    (hp : ∀ x, E x → 0 ≤ p x) :
    ∃ ρ, IsState E u ρ ∧ ∀ x, E x → p x = p u * ρ x := by
  rcases (hp u a.unit).eq_or_lt with e|e
  · obtain ⟨ρ,hρ⟩ := inh
    refine ⟨ρ,hρ,fun x hx => ?_⟩
    rw [← e,zero_mul]
    exact le_antisymm ((positive_upper a hp x hx).trans_eq e.symm) (hp x hx)
  refine ⟨(p u)⁻¹ • p, ⟨?_,?_⟩,?_⟩
  · simp [e.ne']
  · intro x hx
    exact mul_nonneg (inv_nonneg.mpr e.le) (hp x hx)
  intro x _
  change p x = p u * ((p u)⁻¹ * p x)
  rw [mul_inv_cancel_left₀ e.ne']

theorem jordan_correct (a : IntervalData E u) (inh : ∃ ρ, IsState E u ρ)
    (j : Jordan E D u φ) (comp : ∀ x, D x → D (u-x))
    {b : ℝ} (h : ∀ x, D x → -b ≤ φ x ∧ φ x ≤ 1+b) (hu : 1-b ≤ φ u) :
    ∃ ρ, IsState E u ρ ∧ ∀ x, E x → |φ x - ρ x| ≤ b := by
  obtain ⟨hn,hp⟩ := jordan_masses (L := b) (H := 1+b) j comp h
  obtain ⟨ρ,hρ,he⟩ := normalize_positive a inh j.pos j.pos_nonneg
  refine ⟨ρ,hρ,fun x hx => ?_⟩
  have lo := hρ.2 x hx
  have hi := hρ.upper a x hx
  have l := j.neg_nonneg x hx
  have r := positive_upper a j.neg_nonneg x hx
  rw [j.split x,he x hx,abs_le]
  rcases le_total (j.pos u) 1 with t|t
  · constructor <;> nlinarith [j.split u]
  constructor <;> nlinarith

theorem jordan_from_approx (a : IntervalData E u) (inh : ∃ ρ, IsState E u ρ)
    (h : Input E u v ε) (j : Jordan E D u φ)
    (inc : ∀ x, D x → E x) (unit : D u) (comp : ∀ x, D x → D (u-x))
    {b q : ℝ} (hq : ε ≤ q) (upper : ∀ x, D x → v x ≤ 1+q)
    (approx : ∀ x, D x → |v x - φ x| ≤ b) :
    ∃ ρ, IsState E u ρ ∧ ∀ x, E x → |φ x - ρ x| ≤ b+q := by
  apply jordan_correct a inh j comp
  · intro x hx
    have hk := abs_le.mp (approx x hx)
    constructor <;> linarith [h.nonneg x (inc x hx), upper x hx, (abs_nonneg _).trans h.near]
  linarith [(abs_le.mp h.near).1,(abs_le.mp (approx u unit)).2]

theorem state_of_linear (a : IntervalData E u) (inh : ∃ ρ, IsState E u ρ)
    (h : Input E u v ε) (j : Jordan E E u φ)
    {b q : ℝ} (hq : ε ≤ q) (upper : ∀ x, E x → v x ≤ 1+q)
    (approx : ∀ x, E x → |v x - φ x| ≤ b) :
    ∃ ρ, IsState E u ρ ∧ ∀ x, E x → |v x - ρ x| ≤ 2*b+q := by
  obtain ⟨ρ,hρ,hr⟩ := jordan_from_approx a inh h j (fun _ hx => hx) a.unit a.compl
    hq upper approx
  refine ⟨ρ,hρ,fun x hx => ?_⟩
  linarith [abs_sub_le (v x) (φ x) (ρ x),approx x hx,hr x hx]

structure ProjectionData (E P : X → Prop) (u : X) : Prop where
  inc : ∀ x, P x → E x
  unit : P u
  comp : ∀ x, P x → P (u-x)
  digits : DigitStep E P

def ProjectionBound (P : X → Prop) (c : ℝ) : Prop :=
  ∀ (w : X → ℝ) (δ : ℝ), 0 ≤ δ → w 0 = 0 →
    (∃ M, ∀ x, P x → |w x| ≤ M) → Defect P w δ →
    ∃ φ : X →ₗ[ℝ] ℝ, ∀ x, P x → |w x - φ x| ≤ c*δ

def StateBound (E : X → Prop) (u : X) (c : ℝ) : Prop :=
  ∀ (w : X → ℝ) (δ : ℝ), Input E u w δ →
    ∃ ρ, IsState E u ρ ∧ ∀ x, E x → |w x - ρ x| ≤ c*δ

theorem restore (a : IntervalData E u) (h : Input E u v ε) {ρ : X →ₗ[ℝ] ℝ}
    {b : ℝ} (hb : ε ≤ b) (k : ∀ x, E x → |reset v x - ρ x| ≤ b) :
    ∀ x, E x → |v x - ρ x| ≤ b := by
  intro x hx
  by_cases e : x = 0
  · subst x
    have d := h.defect 0 0 a.zero a.zero (by simpa using a.zero)
    simpa using d.trans hb
  simpa [reset_of_ne e] using k x hx

theorem projection_bridge (a : IntervalData E u) (d : ProjectionData E P u)
    (inh : ∃ ρ, IsState E u ρ)
    (jordan : ∀ ψ : X →ₗ[ℝ] ℝ, Nonempty (Jordan E P u ψ))
    (hc : 0 ≤ c) (pc : ProjectionBound P c) :
    StateBound E u (2*c+6) := by
  intro w δ h
  have he := (abs_nonneg _).trans h.near
  have k := reset_input a h
  have bd (x : X) (hx : E x) : |reset w x| ≤ 1+2*δ := by
    rw [abs_of_nonneg (k.nonneg x hx)]
    exact k.upper a x hx
  obtain ⟨ψ,hψ⟩ := pc (reset w) δ he reset_zero
    ⟨_,fun x hx => bd x (d.inc x hx)⟩
    (fun x y hx hy hxy => k.defect x y (d.inc _ hx) (d.inc _ hy) (d.inc _ hxy))
  obtain ⟨j⟩ := jordan ψ
  obtain ⟨ρ,hρ,hr⟩ := jordan_from_approx a inh k j d.inc d.unit d.comp
    (show δ ≤ 2*δ by linarith) (fun x hx => k.upper a x (d.inc _ hx)) hψ
  have bound (x : X) (hx : E x) : |reset w x - ψ x| ≤ 2+4*δ+c*δ := by
    have z := abs_le.mp (hr x hx)
    rw [abs_le]
    constructor <;> linarith [hρ.upper a x hx,hρ.2 x hx,k.nonneg x hx,k.upper a x hx]
  have all := projection_lift a k.defect d.inc d.digits ψ hψ bound
  refine ⟨ρ,hρ,restore a h (by nlinarith) (fun x hx => ?_)⟩
  linarith [abs_sub_le (reset w x) (ψ x) (ρ x),all x hx,hr x hx]

theorem projection_state_bridge (a : IntervalData E u) (d : ProjectionData E P u)
    (hc : 0 ≤ c)
    (pc : ∀ (w : X → ℝ) (δ : ℝ), Input P u w δ → w 0 = 0 →
      ∃ ρ, IsState E u ρ ∧ ∀ x, P x → |w x - ρ x| ≤ c*δ) :
    StateBound E u (c+4) := by
  intro w δ h
  have he := (abs_nonneg _).trans h.near
  have k := reset_input a h
  obtain ⟨ρ,hρ,hr⟩ := pc (reset w) δ
    ⟨fun x hx => k.nonneg x (d.inc x hx), k.near,
    fun x y hx hy hxy => k.defect x y (d.inc _ hx) (d.inc _ hy) (d.inc _ hxy)⟩ reset_zero
  have bound (x : X) (hx : E x) : |reset w x - ρ x| ≤ 1+2*δ := by
    rw [abs_le]
    constructor <;> linarith [hρ.upper a x hx,hρ.2 x hx,k.nonneg x hx,k.upper a x hx]
  refine ⟨ρ,hρ,restore a h (by nlinarith) ?_⟩
  rw [add_mul]
  exact projection_lift a k.defect d.inc d.digits ρ hr bound


variable {C : X → Prop} {B K : ℝ}

structure ConeData (C E : X → Prop) : Prop where
  zero : C 0
  add : ∀ x y, C x → C y → C (x+y)
  scale : ∀ (t : ℝ) x, 0 ≤ t → C x → C (t • x)
  mono : ∀ x y, C x → C y → ‖x‖ ≤ ‖x+y‖
  effects : ∀ x, E x ↔ C x ∧ ‖x‖ ≤ 1

theorem scale_effect (a : ConeData C E) {x : X} (hx : E x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : E (t • x) := by
  obtain ⟨p,q⟩ := (a.effects x).mp hx
  apply (a.effects _).mpr
  refine ⟨a.scale _ _ ht.1 p, ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  nlinarith [ht.1,ht.2]

theorem effect_ray (a : ConeData C E) (hd : Defect E v ε) (he : 0 ≤ ε)
    (hb : ∀ x, E x → |v x| ≤ B) {x : X} (hx : E x) :
    ∃ z : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |v (t • x) - t*z| ≤ ε := by
  apply ray_slope (f := fun t => v (t • x)) (B := B) _ he
    (fun t ht => hb _ (scale_effect a hx ⟨ht.1.le,ht.2⟩))
  intro s t hs ht hst
  dsimp only
  rw [add_smul]
  apply hd _ _ (scale_effect a hx ⟨hs,by linarith⟩) (scale_effect a hx ⟨ht,by linarith⟩)
  rw [← add_smul]
  exact scale_effect a hx ⟨add_nonneg hs ht,hst⟩

theorem scaled_member (a : ConeData C E) {x : X} (hx : C x)
    {r : ℝ} (hr : 0 < r) (le : ‖x‖ ≤ r) : E (r⁻¹ • x) := by
  refine (a.effects _).mpr ⟨a.scale _ _ (inv_nonneg.mpr hr.le) hx,?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact (mul_le_mul_of_nonneg_left le (inv_pos.mpr hr).le).trans_eq (inv_mul_cancel₀ hr.ne')

def Homogeneous (C : X → Prop) (F : X → ℝ) : Prop :=
  ∀ (t : ℝ) (x : X), 0 ≤ t → C x → F (t • x) = t * F x

theorem homogeneous_approx (a : ConeData C E) (hd : Defect E v ε) (he : 0 ≤ ε)
    (hb : ∀ x, E x → |v x| ≤ B) :
    ∃ F, Homogeneous C F ∧ ∀ x, E x → |v x - F x| ≤ ε := by
  have sel (x : X) : ∃ z : ℝ, E x →
      ∀ t ∈ Icc (0 : ℝ) 1, |v (t • x) - t*z| ≤ ε := by
    by_cases hx : E x
    · obtain ⟨z,hz⟩ := effect_ray a hd he hb hx
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hx h).elim⟩
  let z := fun x => Classical.choose (sel x)
  let F := fun x : X => ‖x‖ * z (‖x‖⁻¹ • x)
  refine ⟨F,?_,?_⟩
  · intro t x ht _
    rcases ht.eq_or_lt with e|e
    · simp [← e,F]
    have eq : ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos e, smul_smul, mul_inv_rev,
        mul_assoc,inv_mul_cancel₀ e.ne',mul_one]
    unfold F
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos e,mul_assoc]
  intro x hx
  by_cases e : x = 0
  · subst x
    have h := hd 0 0 hx hx (by simpa using hx)
    simpa [F] using h
  have p := norm_pos_iff.mpr e
  obtain ⟨hc,hn⟩ := (a.effects x).mp hx
  have k := Classical.choose_spec (sel _) (scaled_member a hc p le_rfl) ‖x‖ ⟨p.le,hn⟩
  rw [smul_inv_smul₀ p.ne'] at k
  exact k

theorem homogeneous_defect (a : ConeData C E) (hd : Defect E v ε)
    {F : X → ℝ} (hf : Homogeneous C F) (ha : ∀ x, E x → |v x - F x| ≤ ε)
    (x y : X) (hx : C x) (hy : C y) :
    |F (x+y) - F x - F y| ≤ 4*ε * ‖x+y‖ := by
  have h₁ := a.mono x y hx hy
  have h₂ := a.mono y x hy hx
  rw [add_comm y x] at h₂
  rcases (norm_nonneg (x+y)).eq_or_lt with h|h
  · have ex : x = 0 := norm_le_zero_iff.mp (h₁.trans_eq h.symm)
    have ey : y = 0 := norm_le_zero_iff.mp (h₂.trans_eq h.symm)
    have fz := hf 0 0 le_rfl a.zero
    simp only [zero_smul,zero_mul] at fz
    simp [ex,ey,fz]
  let r := ‖x+y‖
  have ex := scaled_member a hx h h₁
  have ey := scaled_member a hy h h₂
  have ez := scaled_member a (a.add _ _ hx hy) h le_rfl
  have d := hd _ _ ex ey (by rw [← smul_add]; exact ez)
  rw [← smul_add] at d
  have k : |F (r⁻¹ • (x+y)) - F (r⁻¹ • x) - F (r⁻¹ • y)| ≤ 4*ε := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp d, abs_le.mp (ha _ ex),
      abs_le.mp (ha _ ey),abs_le.mp (ha _ ez)]
  have hi : 0 < r⁻¹ := inv_pos.mpr h
  rw [hf _ _ hi.le (a.add _ _ hx hy),hf _ _ hi.le hx,hf _ _ hi.le hy,
    ← mul_sub,← mul_sub,abs_mul,abs_of_pos hi] at k
  exact (inv_mul_le_iff₀ h).mp k |>.trans_eq (mul_comm _ _)

def Generating (C : X → Prop) : Prop :=
  ∀ x, ∃ y z, C y ∧ C z ∧ ‖y‖ ≤ ‖x‖ ∧ ‖z‖ ≤ ‖x‖ ∧ x = y-z

theorem continuous_on_span (a : ConeData C E) (g : Generating C)
    (bound : ∀ x, E x → |φ x| ≤ B) : Continuous φ := by
  have hb : 0 ≤ B := (abs_nonneg _).trans
    (bound 0 ((a.effects 0).mpr ⟨a.zero,by simp⟩))
  have aux (x : X) (hx : C x) : |φ x| ≤ B * ‖x‖ := by
    by_cases e : x = 0
    · simp [e]
    have h := norm_pos_iff.mpr e
    have k := bound _ (scaled_member a hx h le_rfl)
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr h)] at k
    exact ((inv_mul_le_iff₀ h).mp k).trans_eq (mul_comm _ _)
  have all (x : X) : ‖φ x‖ ≤ 2*B * ‖x‖ := by
    obtain ⟨y,z,hy,hz,h₁,h₂,eq⟩ := g x
    rw [Real.norm_eq_abs,eq,map_sub]
    rw [eq] at h₁ h₂
    nlinarith [abs_sub (φ y) (φ z),aux y hy,aux z hz]
  exact (φ.mkContinuous _ all).continuous

theorem cone_to_linear (a : ConeData C E) (g : Generating C) (hK : 0 ≤ K)
    (k : ConeBound C K) (hd : Defect E v ε) (he : 0 ≤ ε)
    (hb : ∀ x, E x → |v x| ≤ B) :
    ∃ φ : X →ₗ[ℝ] ℝ, Continuous φ ∧ ∀ x, E x → |v x - φ x| ≤ (1+4*K)*ε := by
  obtain ⟨F,hf,ha⟩ := homogeneous_approx a hd he hb
  obtain ⟨l,hl⟩ := k F (4*ε) (by linarith) hf (homogeneous_defect a hd hf ha)
  have approx (x : X) (hx : E x) : |v x - l x| ≤ (1+4*K)*ε := by
    obtain ⟨p,q⟩ := (a.effects x).mp hx
    have d := mul_le_mul_of_nonneg_left q (show 0 ≤ K*(4*ε) from
      mul_nonneg hK (by linarith))
    linarith [abs_sub_le (v x) (F x) (l x),ha x hx,hl x p]
  refine ⟨l,continuous_on_span (B := B+(1+4*K)*ε) a g ?_,approx⟩
  intro x hx
  have h := abs_le.mp (approx x hx)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hb x hx)]

theorem cone_to_state (a : ConeData C E) (g : Generating C) (i : IntervalData E u)
    (inh : ∃ ρ, IsState E u ρ)
    (jordan : ∀ ψ : X →ₗ[ℝ] ℝ, Continuous ψ → Nonempty (Jordan E E u ψ))
    (hK : 0 ≤ K) (k : ConeBound C K) :
    StateBound E u (4+8*K) := by
  intro w δ h
  have he := (abs_nonneg _).trans h.near
  have bd (x : X) (hx : E x) : |w x| ≤ 1+2*δ := by
    rw [abs_of_nonneg (h.nonneg x hx)]
    exact h.upper i x hx
  obtain ⟨l,hl,approx⟩ := cone_to_linear a g hK k h.defect he bd
  obtain ⟨j⟩ := jordan l hl
  obtain ⟨ρ,hρ,hr⟩ := state_of_linear i inh h j (show δ ≤ 2*δ by linarith)
    (h.upper i) approx
  refine ⟨ρ,hρ,fun x hx => ?_⟩
  linarith [hr x hx]

structure OrderUnit (C : X → Prop) (u : X) : Prop where
  norm : ‖u‖ = 1
  ball : ∀ (x : X) (t : ℝ), ‖x‖ ≤ t ↔ C (t • u + x) ∧ C (t • u - x)

/-- Positive extension on two copies of the space gives a norm minimizing split. -/
theorem riesz_split (a : ConeData C E) (o : OrderUnit C u) {m : ℝ} (hm : 0 ≤ m)
    (bound : ∀ x, |φ x| ≤ m * ‖x‖) :
    ∃ p n : X →ₗ[ℝ] ℝ, (∀ x, E x → 0 ≤ p x) ∧ (∀ x, E x → 0 ≤ n x) ∧
      (∀ x, φ x = p x - n x) ∧ p u + n u ≤ m := by
  let s : ConvexCone ℝ (X × X × ℝ) :=
    { carrier := {z | C (z.2.2 • u + z.1) ∧ C (z.2.2 • u + z.2.1)}
      smul_mem' := by
        rintro t ht ⟨x,y,r⟩ ⟨hx,hy⟩
        change C ((t*r) • u + t • x) ∧ C ((t*r) • u + t • y)
        rw [mul_smul, ← smul_add, ← smul_add]
        exact ⟨a.scale t _ ht.le hx,a.scale t _ ht.le hy⟩
      add_mem' := by
        rintro ⟨x,y,r⟩ ⟨hx,hy⟩ ⟨z,w,t⟩ ⟨hz,hw⟩
        change C ((r+t) • u + (x+z)) ∧ C ((r+t) • u + (y+w))
        rw [add_smul, add_add_add_comm _ _ x z,add_add_add_comm _ _ y w]
        exact ⟨a.add _ _ hx hz,a.add _ _ hy hw⟩ }
  let D : Submodule ℝ (X × X × ℝ) :=
    { carrier := {z | z.2.1 = -z.1}
      zero_mem' := by simp
      add_mem' := by
        rintro ⟨x,y,r⟩ ⟨z,w,t⟩ (h : y = -x) (k : w = -z)
        change y+w = -(x+z)
        rw [h,k,neg_add]
      smul_mem' := by
        rintro t ⟨x,y,r⟩ (h : y = -x)
        change t • y = -(t • x)
        rw [h,smul_neg] }
  let f : (X × X × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => φ z.1 + m*z.2.2
      map_add' := by intros; simp [mul_add,add_add_add_comm]
      map_smul' := by intros; simp; ring }
  have nonneg : ∀ z : D, (z : X × X × ℝ) ∈ s → 0 ≤ f z := by
    rintro ⟨⟨x,y,r⟩,(h : y = -x)⟩ ⟨hx,hy⟩
    change 0 ≤ φ x + m*r
    change C (r • u + y) at hy
    rw [h,← sub_eq_add_neg] at hy
    have hle := (o.ball x r).mpr ⟨hx,hy⟩
    linarith [(abs_le.mp (bound x)).1,mul_le_mul_of_nonneg_left hle hm]
  have dense : ∀ z : X × X × ℝ, ∃ w : D, (w : X × X × ℝ) + z ∈ s := by
    rintro ⟨x,y,r⟩
    refine ⟨⟨(0,0,max ‖x‖ ‖y‖ - r), show (0:X) = -0 by simp⟩,?_⟩
    change C ((max ‖x‖ ‖y‖ - r + r) • u + (0+x)) ∧
      C ((max ‖x‖ ‖y‖ - r + r) • u + (0+y))
    rw [sub_add_cancel,zero_add,zero_add]
    exact ⟨((o.ball x _).mp (le_max_left _ _)).1,((o.ball y _).mp (le_max_right _ _)).1⟩
  obtain ⟨g,ext,pos⟩ := riesz_extension s (f.toPMap D) nonneg dense
  let p := g.comp (LinearMap.inl ℝ X (X × ℝ))
  let n := g.comp ((LinearMap.inr ℝ X (X × ℝ)).comp (LinearMap.inl ℝ X ℝ))
  have key (x : X) (r : ℝ) : g (x,-x,r) = φ x + m*r :=
    ext ⟨(x,-x,r),rfl⟩
  refine ⟨p,n,?_,?_,?_,?_⟩
  · intro x hx
    apply pos (x,0,0)
    change C ((0:ℝ) • u + x) ∧ C ((0:ℝ) • u + 0)
    simp [a.zero,((a.effects _).mp hx).1]
  · intro x hx
    apply pos (0,x,0)
    change C ((0:ℝ) • u + 0) ∧ C ((0:ℝ) • u + x)
    simp [a.zero,((a.effects _).mp hx).1]
  · intro x
    change φ x = g (x,0,0) - g (0,x,0)
    rw [← map_sub, show ((x,0,0) : X × X × ℝ) - (0,x,0) = (x,-x,0) by
      ext <;> simp, key]
    simp
  have t := pos (-u,-u,1) (by
    change C ((1:ℝ) • u + -u) ∧ C ((1:ℝ) • u + -u)
    simp [a.zero])
  have k := key 0 1
  simp at k
  change g (u,0,0) + g (0,u,0) ≤ m
  rw [← map_add,← k,← sub_nonneg,← map_sub]
  convert t using 2
  ext <;> simp

theorem jordan_exists (a : ConeData C E) (o : OrderUnit C u)
    (hc : Continuous φ) : Nonempty (Jordan E E u φ) := by
  let l : X →L[ℝ] ℝ := ⟨φ,hc⟩
  have bound (x : X) : |φ x| ≤ ‖l‖ * ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact l.le_opNorm x
  obtain ⟨p,n,hp,hn,hs,hm⟩ := riesz_split a o (norm_nonneg l) bound
  refine ⟨⟨p,n,hp,hn,hs,fun r hr => hm.trans ?_⟩⟩
  have hb (x : X) (hx : ‖x‖ ≤ 1) : |φ x| ≤ r := by
    have h := ((o.ball x 1).mp hx).1
    rw [one_smul] at h
    have he : E ((2:ℝ)⁻¹ • (u+x)) := by
      refine (a.effects _).mpr ⟨a.scale _ _ (by norm_num) h,?_⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
      linarith [norm_add_le u x,o.norm]
    have d := hr _ he
    rw [map_smul,smul_eq_mul,map_add,show 2*((2:ℝ)⁻¹*(φ u + φ x))-φ u = φ x by ring] at d
    exact d
  apply l.opNorm_le_bound ((abs_nonneg _).trans (hb 0 (by simp)))
  intro x
  by_cases e : x = 0
  · simp [e]
  have h := norm_pos_iff.mpr e
  have k := hb (‖x‖⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne'])
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr h)] at k
  change ‖φ x‖ ≤ _
  rw [Real.norm_eq_abs,mul_comm]
  exact (inv_mul_le_iff₀ h).mp k

theorem interval_of_unit (a : ConeData C E) (o : OrderUnit C u) : IntervalData E u := by
  have z := (a.effects 0).mpr ⟨a.zero,by simp⟩
  have cu := ((o.ball 0 1).mp (by simp)).1
  rw [one_smul,add_zero] at cu
  refine ⟨z,(a.effects u).mpr ⟨cu,o.norm.le⟩,norm_pos_iff.mp (by rw [o.norm]; norm_num),
    ?_,fun x hx => scale_effect a hx (by constructor <;> norm_num),?_⟩
  · intro x hx
    obtain ⟨p,q⟩ := (a.effects x).mp hx
    have h := ((o.ball x 1).mp q).2
    rw [one_smul] at h
    have le := a.mono _ _ h p
    rw [sub_add_cancel,o.norm] at le
    exact (a.effects _).mpr ⟨h,le⟩
  intro x y hx hy eq
  have le := a.mono x y ((a.effects x).mp hx).1 ((a.effects y).mp hy).1
  rwa [eq,norm_zero,norm_le_zero_iff] at le

theorem generating_of_unit {u : X} (a : ConeData C E) (o : OrderUnit C u) :
    Generating C := by
  intro x
  obtain ⟨p,q⟩ := (o.ball x ‖x‖).mp le_rfl
  have h : (0:ℝ) ≤ 2⁻¹ := by norm_num
  have r : ‖‖x‖ • u‖ = ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),o.norm,mul_one]
  refine ⟨_,_,a.scale _ _ h p,a.scale _ _ h q,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
    linarith [norm_add_le (‖x‖ • u) x]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
    linarith [norm_sub_le (‖x‖ • u) x]
  rw [← smul_sub,show ‖x‖ • u + x - (‖x‖ • u - x) = x+x by abel,
    ← two_smul ℝ x,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem state_exists (a : ConeData C E) (o : OrderUnit C u) : ∃ ρ, IsState E u ρ := by
  have i := interval_of_unit a o
  obtain ⟨l,hl,hu⟩ := exists_dual_vector ℝ u i.ne
  rw [o.norm] at hu
  change l u = (1 : ℝ) at hu
  refine ⟨l.toLinearMap,hu,fun x hx => ?_⟩
  have k := l.le_opNorm (u-x)
  rw [map_sub,Real.norm_eq_abs,hu,hl,one_mul] at k
  change 0 ≤ l x
  linarith [(abs_le.mp k).2,((a.effects _).mp (i.compl x hx)).2]

theorem state_continuous (a : ConeData C E) (o : OrderUnit C u)
    {ρ : X →ₗ[ℝ] ℝ} (h : IsState E u ρ) : Continuous ρ := by
  apply continuous_on_span (B := 1) a (generating_of_unit a o)
  intro x hx
  rw [abs_of_nonneg (h.2 x hx)]
  exact h.upper (interval_of_unit a o) x hx

theorem state_positive (a : ConeData C E) {ρ : X →ₗ[ℝ] ℝ} (h : IsState E u ρ)
    (x : X) (hx : C x) : 0 ≤ ρ x := by
  by_cases e : x = 0
  · simp [e]
  have p := norm_pos_iff.mpr e
  have d := h.2 _ (scaled_member a hx p le_rfl)
  rw [map_smul,smul_eq_mul] at d
  exact nonneg_of_mul_nonneg_right d (inv_pos.mpr p)

/-- The same spectral digits yield norming on projections without support projections. -/
theorem projection_jordan (a : IntervalData E u) (d : ProjectionData E P u)
    (j : Jordan E E u φ) : Nonempty (Jordan E P u φ) := by
  refine ⟨⟨j.pos,j.neg,j.pos_nonneg,j.neg_nonneg,j.split,?_⟩⟩
  intro r hr
  let S := (fun x => |2*φ x - φ u|) '' {x | E x}
  have ne : S.Nonempty := ⟨_,u,a.unit,rfl⟩
  have bd : BddAbove S := by
    refine ⟨j.pos u + j.neg u,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change E x at hx
    rw [abs_le,j.split x,j.split u]
    constructor <;> linarith [j.pos_nonneg x hx,j.neg_nonneg x hx,
      positive_upper a j.pos_nonneg x hx,positive_upper a j.neg_nonneg x hx]
  have ub (x : X) (hx : E x) : |2*φ x - φ u| ≤ sSup S := le_csSup bd ⟨x,hx,rfl⟩
  have h : sSup S ≤ (r+sSup S)/2 := by
    apply csSup_le ne
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,y,hp,hy,eq⟩ := d.digits x hx
    have e := congrArg φ eq
    rw [map_smul,smul_eq_mul,map_add] at e
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hr p hp),abs_le.mp (ub y hy)]
  exact (j.norming _ ub).trans (by linarith)

theorem order_unit_state_bound (a : ConeData C E) (o : OrderUnit C u)
    (hK : 0 ≤ K) (k : ConeBound C K) : StateBound E u (4+8*K) :=
  cone_to_state a (generating_of_unit a o) (interval_of_unit a o) (state_exists a o)
    (fun _ => jordan_exists a o) hK k

theorem order_unit_projection_bound [FiniteDimensional ℝ X] (a : ConeData C E) (o : OrderUnit C u)
    (d : ProjectionData E P u)
    (hc : 0 ≤ c) (pc : ProjectionBound P c) : StateBound E u (2*c+6) := by
  have i := interval_of_unit a o
  apply projection_bridge i d (state_exists a o) _ hc pc
  intro ψ
  obtain ⟨j⟩ := jordan_exists a o ψ.continuous_of_finiteDimensional
  exact projection_jordan i d j

end ConeStability.Effects
