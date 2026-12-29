import NoncommutativeConeStability.WedgeExterior

noncomputable section
namespace ConeStability.Flag

variable {X Ω : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Unit probes, their intersection tests, and the two variational rules for
the maximum over tests of the minimum of the quadratic form. -/
structure Tests (X Ω : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (r : ℕ) where
  pos : X → Prop
  zero : pos 0
  add : ∀ {x y}, pos x → pos y → pos (x+y)
  scale : ∀ {t : ℝ} {x}, 0 ≤ t → pos x → pos (t • x)
  ev : Ω → X →ₗ[ℝ] ℝ
  nn : ∀ {x}, pos x → ∀ w, 0 ≤ ev w x
  bound : ∀ {x}, pos x → ∀ w, ev w x ≤ ‖x‖
  norm : ∀ {x t}, pos x → (∀ w, ev w x ≤ t) → ‖x‖ ≤ t
  family : ℕ → Set (Set Ω)
  stat : X → ℕ → ℝ
  lower : ∀ {x j t S}, pos x → 1 ≤ j → j ≤ r → S ∈ family j →
    (∀ w ∈ S, t ≤ ev w x) → t ≤ stat x j
  upper : ∀ {x j t}, pos x → 1 ≤ j → j ≤ r →
    (∀ S ∈ family j, ∃ w ∈ S, ev w x ≤ t) → stat x j ≤ t
  range : ∀ {x}, pos x → ∀ j, 1 ≤ j → j ≤ r → 0 ≤ stat x j ∧ stat x j ≤ ‖x‖
  mono : ∀ {x i j}, pos x → 1 ≤ i → i ≤ j → j ≤ r → stat x i ≤ stat x j

variable {s r : ℕ} {D : Tests X Ω r} {F : X → ℝ}

structure Certificate (D : Tests X Ω r) (F : X → ℝ) : Prop where
  hom : ∀ {t : ℝ} {x}, 0 ≤ t → D.pos x → F (t • x) = t * F x
  defect : ∀ {x y}, D.pos x → D.pos y → |F (x+y)-F x-F y| ≤ ‖x+y‖
  same : ∀ {x y}, D.pos x → D.pos y → ‖x‖ = ‖y‖ →
    (∀ j, 1 ≤ j → j ≤ r → D.stat x j = D.stat y j) → F x = F y

structure Middle (D : Tests X Ω r) (s : ℕ) (x : X) : Prop where
  pos : D.pos x
  norm : ‖x‖ = 1
  low : D.stat x s = 0
  high : D.stat x r = 1

/-- Each level is indexed by its offset above the middle dimension. -/
structure Chain (D : Tests X Ω (s+s)) (q : ℕ → X) : Prop where
  pos : ∀ i, 1 ≤ i → i ≤ s → D.pos (q i)
  cap : ∀ i, 1 ≤ i → i ≤ s → ∀ w, D.ev w (q i) ≤ 1
  inside : ∀ j, 1 ≤ j → j ≤ s → ∃ S ∈ D.family (s+j),
    ∀ w ∈ S, ∀ i, 1 ≤ i → i ≤ j → D.ev w (q i) = 1
  outside : ∀ j, j < s → ∀ S ∈ D.family (s+j),
    ∃ w ∈ S, ∀ i, j < i → i ≤ s → D.ev w (q i) = 0

structure Pair (D : Tests X Ω (s+s)) (q p : ℕ → X) : Prop where
  left : Chain D q
  right : Chain D p
  orth : ∀ w, ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
    ∀ i, 1 ≤ i → i ≤ s → D.ev w (q i) ≤ b ∧ D.ev w (p i) ≤ 1-b
  escape : ∀ S ∈ D.family s, ∃ w ∈ S, ∀ i, 1 ≤ i → i ≤ s →
    D.ev w (q i) = 0 ∧ D.ev w (p i) = 0

def pack (a : ℕ → ℝ) (q : ℕ → X) : ℕ → X
  | 0 => 0
  | k+1 => pack a q k + (a (k+1)-a k) • q (k+1)

def cost (F : X → ℝ) (q : ℕ → X) : ℕ → ℝ
  | 0 => 0
  | k+1 => cost F q k + |F (q (k+1))| + 1

structure Levels (s : ℕ) (a : ℕ → ℝ) : Prop where
  start : a 0 = 0
  finish : a s = 1
  mono : ∀ i j, i ≤ j → j ≤ s → a i ≤ a j

variable {d : Tests X Ω (s+s)} {a : ℕ → ℝ} {q p : ℕ → X}

theorem Levels.step (l : Levels s a) {k : ℕ} (hk : k+1 ≤ s) :
    0 ≤ a (k+1)-a k ∧ a (k+1)-a k ≤ 1 := by
  have h := l.mono 0 k (by omega) (by omega)
  have g := l.mono (k+1) s hk le_rfl
  rw [l.start] at h
  rw [l.finish] at g
  exact ⟨sub_nonneg.mpr (l.mono k _ (by omega) hk),by linarith⟩

theorem packed (c : Chain d q) (l : Levels s a) {k : ℕ} (hk : k ≤ s) :
    d.pos (pack a q k) := by
  induction k with
  | zero => exact d.zero
  | succ k ih => exact d.add (ih (by omega)) (d.scale (l.step hk).1 (c.pos _ (by omega) hk))

theorem evaluate (_c : Chain d q) (l : Levels s a) {k : ℕ} (hk : k ≤ s)
    (w : Ω) (b : ℝ) (h : ∀ i, 1 ≤ i → i ≤ k → d.ev w (q i) ≤ b) :
    d.ev w (pack a q k) ≤ a k * b := by
  induction k with
  | zero => simp [pack,l.start]
  | succ k ih =>
    rw [pack,map_add,map_smul,smul_eq_mul]
    have t := ih (by omega) (fun i hi hj => h i hi (by omega))
    linarith only [t,mul_le_mul_of_nonneg_left (h _ (by omega) le_rfl) (l.step hk).1]

theorem size (c : Chain d q) (l : Levels s a) {k : ℕ} (hk : k ≤ s) :
    ‖pack a q k‖ ≤ a k := by
  apply d.norm (packed c l hk)
  intro w
  simpa using evaluate c l hk w 1 (fun i hi hj => c.cap i hi (hj.trans hk) w)

theorem initial (_c : Chain d q) (l : Levels s a) {j : ℕ} (hj : j ≤ s)
    (w : Ω) (h : ∀ i, 1 ≤ i → i ≤ j → d.ev w (q i) = 1) :
    d.ev w (pack a q j) = a j := by
  induction j with
  | zero => simp [pack,l.start]
  | succ j ih =>
    rw [pack,map_add,map_smul,smul_eq_mul,h _ (by omega) le_rfl,
      ih (by omega) (fun i hi hj => h i hi (by omega))]
    ring

theorem tail (d : Tests X Ω (s+s)) (a : ℕ → ℝ) (q : ℕ → X) (w : Ω)
    {j k : ℕ} (hj : j ≤ k) (h : ∀ i, j < i → i ≤ k → d.ev w (q i) = 0) :
    d.ev w (pack a q k) = d.ev w (pack a q j) := by
  induction k with
  | zero => rw [show j = 0 by omega]
  | succ k ih =>
    by_cases e : j = k+1
    · rw [e]
    rw [pack,map_add,map_smul,h _ (by omega) le_rfl,smul_zero,add_zero]
    exact ih (by omega) (fun i hi hj => h i hi (by omega))

theorem extend (c : Chain d q) (l : Levels s a) (w : Ω) {j k : ℕ}
    (hj : j ≤ k) (hk : k ≤ s) : d.ev w (pack a q j) ≤ d.ev w (pack a q k) := by
  induction k with
  | zero => rw [show j = 0 by omega]
  | succ k ih =>
    by_cases e : j = k+1
    · rw [e]
    rw [pack,map_add]
    exact (ih (by omega) (by omega)).trans (le_add_of_nonneg_right
      (d.nn (d.scale (l.step hk).1 (c.pos _ (by omega) hk)) w))

theorem bounded (f : Certificate d F) (c : Chain d q) (l : Levels s a)
    {k : ℕ} (hk : k ≤ s) : |F (pack a q k)| ≤ cost F q k := by
  induction k with
  | zero =>
    have e := f.hom (le_refl (0:ℝ)) d.zero
    simp at e
    simp [pack,cost,e]
  | succ k ih =>
    have h := f.defect (packed c l (show k ≤ s by omega))
      (d.scale (l.step hk).1 (c.pos _ (by omega) hk))
    have z := (size c l hk).trans ((l.mono _ s hk le_rfl).trans_eq l.finish)
    rw [pack] at z
    have g := h.trans z
    rw [f.hom (l.step hk).1 (c.pos _ (by omega) hk)] at g
    have u := mul_le_mul_of_nonneg_left (le_abs_self (F (q (k+1)))) (l.step hk).1
    have v := mul_le_mul_of_nonneg_left (neg_le_abs (F (q (k+1)))) (l.step hk).1
    have t := mul_le_mul_of_nonneg_right (l.step hk).2 (abs_nonneg (F (q (k+1))))
    rw [pack,cost]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp g,abs_le.mp (ih (by omega)),u,v,t]

end ConeStability.Flag
