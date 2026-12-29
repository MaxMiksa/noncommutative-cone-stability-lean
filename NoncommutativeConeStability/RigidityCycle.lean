import NoncommutativeConeStability.RigidityGeometry

noncomputable section
open Filter Topology
namespace ConeStability.FiveRays.Bloch.Rigidity

def UnitError (F : Hermitian → ℝ) :=
  ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ ‖x+y‖

theorem step {F} (h : UnitError F) {r x y : Hermitian}
    (hr : cone r) (hx : cone x) (hy : cone y) (ht : cone (r+x-y)) :
    |F r + (F x-F y) - F (r+x-y)| ≤ 2*‖r+x‖ := by
  have e := h _ _ ht hy
  rw [sub_add_cancel] at e
  have p := abs_le.mp e
  have q := abs_le.mp (h _ _ hr hx)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

abbrev Converges {E : Type*} [TopologicalSpace E] (X : ℕ → E) (x : E) :=
  Tendsto X atTop (𝓝 x)

theorem interior {R : ℕ → Hermitian} {r} (h : Converges R r) (hr : inside r) :
    ∀ᶠ n in atTop, cone (R n) := by
  unfold inside at hr
  filter_upwards [h.eventually (Metric.ball_mem_nhds r (sub_pos.mpr hr))] with n hn
  rw [dist_eq_norm,norm_eq,map_sub,WithLp.sub_snd] at hn
  have hb := norm_add_le ((R n).snd-r.snd) r.snd
  rw [sub_add_cancel] at hb
  change ‖(R n).snd‖ ≤ time (R n)
  linarith [neg_le_abs (time (R n)-time r)]

def gap (F : Hermitian → ℝ) (x w y d : Hermitian) :=
  F x + F w - F y - F d

structure Controlled (F : Hermitian → ℝ) : Prop where
  err : UnitError F
  size : ∀ x, cone x → |F x| ≤ 4/3*‖x‖

structure Leaf (X : ℕ → Hermitian) (x : Hermitian) : Prop where
  pos : ∀ n, cone (X n)
  lim : Converges X x
  pure : Pure x

variable {X W Y D : ℕ → Hermitian} {x w y d : Hermitian}
  {F : ℕ → Hermitian → ℝ}

theorem iterate (hf : ∀ n, Controlled (F n)) (a : Leaf X x) (b : Leaf W w)
    (c : Leaf Y y) (e : Leaf D d) (hs : x+w = y+d)
    {r : Hermitian} (hr : inside r) (ht : inside (r+x-y))
    {k : ℝ} (hk : ‖r+x‖ < k) (hl : ‖r+x-y+w‖ < k) (j : ℕ)
    {R : ℕ → Hermitian} (hR : Converges R r) :
    ∀ᶠ n in atTop,
      |F n (R n) + j * gap (F n) (X n) (W n) (Y n) (D n)| ≤
        j * (4*k) + 4/3*(‖r‖+1) := by
  induction j generalizing R with
  | zero =>
    filter_upwards [interior hR hr,hR.norm.eventually (gt_mem_nhds
      (show ‖r‖ < ‖r‖+1 by linarith))] with n hn h
    simp only [Nat.cast_zero,zero_mul,add_zero,zero_add]
    exact ((hf n).size _ hn).trans (mul_le_mul_of_nonneg_left (le_of_lt h) (by norm_num))
  | succ j ih =>
    have hm := (hR.add a.lim).sub c.lim
    have hp := (hm.add b.lim).sub e.lim
    rw [show r+x-y+w-d = r by
      rw [← sub_eq_zero] at hs
      calc
        _ = r + (x+w-(y+d)) := by abel
        _ = r := by rw [hs,add_zero]] at hp
    filter_upwards [interior hR hr,interior hm ht,interior hp hr,ih hp,
      (hR.add a.lim).norm.eventually (gt_mem_nhds hk),
      (hm.add b.lim).norm.eventually (gt_mem_nhds hl)] with n h1 h2 h3 h4 h5 h6
    have h7 := abs_le.mp (step (hf n).err h1 (a.pos n) (c.pos n) h2)
    have h8 := abs_le.mp (step (hf n).err h2 (b.pos n) (e.pos n) h3)
    change ‖R n+X n‖ < k at h5
    change ‖R n+X n-Y n+W n‖ < k at h6
    rw [Nat.cast_succ]
    have h9 := abs_le.mp h4
    unfold gap at h9 ⊢
    exact abs_le.mpr ⟨by linarith only [h5,h6,h7,h8,h9],by linarith only [h5,h6,h7,h8,h9]⟩

theorem representative (hf : ∀ n, Controlled (F n)) (a : Leaf X x) (b : Leaf W w)
    (c : Leaf Y y) (e : Leaf D d) (hs : x+w = y+d)
    {K : ℝ} (hK : curve ‖(x+w).snd‖ < K) :
    ∀ᶠ n in atTop, |gap (F n) (X n) (W n) (Y n) (D n)| ≤ 4*K := by
  obtain ⟨k,hk,hk'⟩ := exists_between hK
  obtain ⟨r,hr,ht,hl,hm⟩ := cycle a.pure b.pure c.pure e.pure hs hk
  obtain ⟨j,hj⟩ := exists_nat_gt ((4/3*(2*‖r‖+1))/(4*(K-k)))
  have hj' := (div_lt_iff₀ (by linarith : 0 < 4*(K-k))).mp hj
  filter_upwards [iterate hf a b c e hs hr ht hl hm j
    (R := fun _ => r) tendsto_const_nhds] with n hn
  have h := abs_le.mp hn
  have h' := abs_le.mp ((hf n).size r (show cone r from hr.le))
  have hj0 : 0 ≤ (j:ℝ) := by positivity
  apply abs_le.mpr
  constructor
  · by_contra! hneg
    linarith only [h,h',hj',mul_le_mul_of_nonneg_left hneg.le hj0]
  · by_contra! hpos
    linarith only [h,h',hj',mul_le_mul_of_nonneg_left hpos.le hj0]

end ConeStability.FiveRays.Bloch.Rigidity
