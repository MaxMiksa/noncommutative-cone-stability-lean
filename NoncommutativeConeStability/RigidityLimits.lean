import NoncommutativeConeStability.RigidityWeights

noncomputable section
open Filter Topology
namespace ConeStability.FiveRays.Bloch.Rigidity

/-- Two positive weights need only converge in sum. -/
theorem splitLimit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    (h : Converges (fun n => p n + q n) (1/2 : ℝ)) {Y Z : ℕ → E} {y : E}
    (hy : Converges Y y) (hz : Converges Z y) :
    Converges (fun n => p n • Y n + q n • Z n) ((1/2:ℝ) • y) := by
  have hg : Converges (fun n => p n • (Y n-y) + q n • (Z n-y)) 0 := by
    unfold Converges
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hu := h.mul (((hy.sub (tendsto_const_nhds (x := y))).norm).add
      (hz.sub (tendsto_const_nhds (x := y))).norm)
    simp only [sub_self,norm_zero,add_zero,mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => norm_nonneg _) ?_
    intro n
    simp only [sub_zero]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (hp n),Real.norm_of_nonneg (hq n)]
    nlinarith only [mul_nonneg (hp n) (norm_nonneg (Z n-y)),
      mul_nonneg (hq n) (norm_nonneg (Y n-y))]
  have hg' := hg.add (h.smul (tendsto_const_nhds (x := y)))
  rw [zero_add] at hg'
  refine hg'.congr' (Eventually.of_forall fun n => ?_)
  simp only [smul_sub,add_smul]
  abel

structure Sample where
  X : ℕ → Hermitian
  W : ℕ → Hermitian
  Y : ℕ → Hermitian
  Z : ℕ → Hermitian
  D : ℕ → Hermitian
  x : Hermitian
  w : Hermitian
  y : Hermitian
  d : Hermitian
  hx : Leaf X x
  hw : Leaf W w
  hy : Leaf Y y
  hz : Leaf Z y
  hd : Leaf D d
  a : ℕ → ℝ
  b : ℕ → ℝ
  p : ℕ → ℝ
  q : ℕ → ℝ
  e : ℕ → ℝ
  ha : ∀ n, 0 ≤ a n
  hb : ∀ n, 0 ≤ b n
  hp : ∀ n, 0 ≤ p n
  hq : ∀ n, 0 ≤ q n
  he : ∀ n, 0 ≤ e n
  la : Converges a (1/2 : ℝ)
  lb : Converges b (1/2 : ℝ)
  lp : Converges (fun n => p n + q n) (1/2 : ℝ)
  le : Converges e (1/2 : ℝ)
  balance : ∀ n, Balanced (a n • X n) (b n • W n) (p n • Y n) (q n • Z n) (e n • D n)

namespace Sample
variable (s : Sample)

def total (n : ℕ) := mass (s.a n • s.X n) (s.b n • s.W n) (s.p n • s.Y n)
  (s.q n • s.Z n) (s.e n • s.D n)

def score (F : ℕ → Hermitian → ℝ) (n : ℕ) :=
  |cost (F n) (s.a n • s.X n) (s.b n • s.W n) (s.p n • s.Y n)
    (s.q n • s.Z n) (s.e n • s.D n)| / s.total n

theorem chord : s.x+s.w = s.y+s.d := by
  have h := (s.la.smul s.hx.lim).add (s.lb.smul s.hw.lim)
  have g := (splitLimit s.hp s.hq s.lp s.hy.lim s.hz.lim).add (s.le.smul s.hd.lim)
  have he := tendsto_nhds_unique (h.congr' (Eventually.of_forall s.balance)) g
  rw [← smul_add,← smul_add] at he
  exact smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0) he

theorem cluster :
    Converges (fun n => ‖s.p n • s.Y n‖+‖s.q n • s.Z n‖) (1/2 : ℝ) := by
  have h := splitLimit s.hp s.hq s.lp s.hy.lim.norm s.hz.lim.norm
  rw [s.hy.pure.size,smul_eq_mul,mul_one] at h
  exact h.congr' (Eventually.of_forall fun n => by
    simp only [scaled (s.hp n),scaled (s.hq n),smul_eq_mul])

theorem denominator : Converges s.total 2 := by
  have h := ((((s.la.smul s.hx.lim).norm.add
    (s.lb.smul s.hw.lim).norm).add s.cluster).add (s.le.smul s.hd.lim).norm)
  rw [scaled (by norm_num : (0:ℝ) ≤ 1/2),scaled (by norm_num : (0:ℝ) ≤ 1/2),
    scaled (by norm_num : (0:ℝ) ≤ 1/2),s.hx.pure.size,s.hw.pure.size,s.hd.pure.size,
    show (1/2:ℝ)*1+1/2*1+1/2+1/2*1 = 2 by norm_num] at h
  exact h.congr' (Eventually.of_forall fun n => by simp only [total,mass,add_assoc])

def roots (n : ℕ) := 2*‖s.a n • s.X n + s.b n • s.W n‖ +
  ‖s.p n • s.Y n‖ + ‖s.q n • s.Z n‖

theorem rootsLimit : Converges s.roots (2*(3/4+‖(s.x+s.w).snd‖/2)) := by
  have h := (tendsto_const_nhds (x := (2:ℝ)) |>.mul
    ((s.la.smul s.hx.lim).add (s.lb.smul s.hw.lim)).norm).add s.cluster
  rw [← smul_add,scaled (by norm_num : (0:ℝ) ≤ 1/2),norm_eq,map_add,
    s.hx.pure.ht,s.hw.pure.ht,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2+1/2)] at h
  rw [show (2:ℝ)*(1/2*(1/2+1/2+‖(s.x+s.w).snd‖))+1/2 =
    2*(3/4+‖(s.x+s.w).snd‖/2) by ring] at h
  exact h.congr' (Eventually.of_forall fun n => by simp only [roots,add_assoc])

def adjusted (k : ℝ) (n : ℕ) :=
  budget k (s.a n) (s.b n) (s.p n+s.q n) (s.e n) (s.X n) (s.W n) (s.D n)

theorem adjustedLimit (k : ℝ) : Converges (s.adjusted k) (2*k) := by
  have h := (((s.lp.mul (tendsto_const_nhds (x := 4*k))).add
    ((s.la.sub s.lp).abs.mul ((tendsto_const_nhds (x := (4/3:ℝ))).mul s.hx.lim.norm))).add
    ((s.lb.sub s.lp).abs.mul ((tendsto_const_nhds (x := (4/3:ℝ))).mul s.hw.lim.norm))).add
    ((s.lp.sub s.le).abs.mul ((tendsto_const_nhds (x := (4/3:ℝ))).mul s.hd.lim.norm))
  simp only [sub_self,abs_zero,zero_mul,add_zero] at h
  rw [show (1/2:ℝ)*(4*k) = 2*k by ring] at h
  exact h

end Sample

end ConeStability.FiveRays.Bloch.Rigidity
