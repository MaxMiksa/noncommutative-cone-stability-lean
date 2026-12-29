import NoncommutativeConeStability.Rigidity

noncomputable section
open Filter Topology
namespace ConeStability.FiveRays.Bloch.Rigidity

def sharp : ℝ := (5+Real.sqrt 15)/8

structure Pure (x : Hermitian) : Prop where
  ht : time x = 1/2
  hs : ‖x.snd‖ = 1/2

theorem Pure.size {x} (h : Pure x) : ‖x‖ = 1 := by
  rw [norm_eq,h.ht,h.hs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  norm_num

def pivot (s x y : Hermitian) (t : ℝ) :=
  let f := fun (l : Hermitian →ₗ[ℝ] ℝ) => (-l s-2*l x+2*l y)/4
  coord t (f z) (f u) (f v)

theorem coordinates (s x y : Hermitian) (t : ℝ) :
    z (pivot s x y t) = (-z s-2*z x+2*z y)/4 ∧
    u (pivot s x y t) = (-u s-2*u x+2*u y)/4 ∧
    v (pivot s x y t) = (-v s-2*v x+2*v y)/4 := ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 800000 in
theorem squares {s x y : Hermitian} (a : Pure x) (b : Pure (s-x))
    (c : Pure y) (d : Pure (s-y)) (t : ℝ) :
    let r := pivot s x y t
    ‖(r+x-y).snd‖ = ‖r.snd‖ ∧
    ‖(r+x-y+(s-x)).snd‖ = ‖(r+x).snd‖ ∧
    8*(‖r.snd‖^2+‖(r+x).snd‖^2) = 2-‖s.snd‖^2 := by
  let r := pivot s x y t
  obtain ⟨hz,hu,hv⟩ := coordinates s x y t
  have eq {w} (h : Pure w) : (z w)^2+((u w)^2+(v w)^2) = (1/2:ℝ)^2 := by
    rw [← space_sq,h.hs]
  have ha := eq a
  have hb := eq b
  have hc := eq c
  have hd := eq d
  simp only [map_sub] at hb hd
  have inj (i j : Hermitian) (e : ‖i.snd‖^2 = ‖j.snd‖^2) :
      ‖i.snd‖ = ‖j.snd‖ := by nlinarith [norm_nonneg i.snd,norm_nonneg j.snd]
  refine ⟨inj _ _ ?_,inj _ _ ?_,?_⟩ <;>
    simp only [space_sq,map_add,map_sub,hz,hu,hv] <;>
    linarith only [ha,hb,hc,hd]

theorem sharp_pos : 1 < sharp := by
  unfold sharp
  nlinarith [Real.sqrt_nonneg 15, Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)]

def curve (q : ℝ) := (1+Real.sqrt (2-q^2))/2

theorem rms {a b q : ℝ} (h : 8*(a^2+b^2) = 2-q^2) :
    a+b+1/2 ≤ curve q := by
  have hn : 0 ≤ 2-q^2 := by nlinarith [sq_nonneg a,sq_nonneg b]
  unfold curve
  nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (2-q^2),sq_nonneg (a-b)]

theorem envelope (q : ℝ) : min (3/4+q/2) (curve q) ≤ sharp := by
  rcases le_total (3/4+q/2) sharp with hq | hq
  · exact (min_le_left _ _).trans hq
  refine (min_le_right _ _).trans ?_
  unfold curve
  by_cases hn : 0 ≤ 2-q^2
  · have hs := Real.sq_sqrt hn
    have hr := Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)
    have ht := sharp_pos
    unfold sharp at *
    have hq' : ((Real.sqrt 15-1)/4)^2 ≤ q^2 := by
      apply pow_le_pow_left₀ <;> linarith
    nlinarith
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hn)]
    linarith [sharp_pos]

def inside (x : Hermitian) := ‖x.snd‖ < time x

theorem cycle {x w y d : Hermitian} (a : Pure x) (b : Pure w) (c : Pure y)
    (e : Pure d) (hs : x+w = y+d)
    {k : ℝ} (hk : curve ‖(x+w).snd‖ < k) :
    ∃ r : Hermitian, inside r ∧ inside (r+x-y) ∧ ‖r+x‖ < k ∧ ‖r+x-y+w‖ < k := by
  let s := x+w
  have hw : s-x = w := add_sub_cancel_left _ _
  have hd : s-y = d := by rw [show s = y+d from hs,add_sub_cancel_left]
  have g (t) := squares a (s := s) (hw.symm ▸ b : Pure (s-x)) c
    (hd.symm ▸ e : Pure (s-y)) t
  let p := pivot s x y 0
  let t := ‖p.snd‖+(k-curve ‖(x+w).snd‖)/2
  let r := pivot s x y t
  have htime : time r = t := rfl
  have h0 : ‖r.snd‖ = ‖p.snd‖ := rfl
  obtain ⟨h1,h2,h3⟩ := g t
  rw [hw] at h2
  have hR : ‖r.snd‖ < time r := by rw [htime,h0]; unfold t; linarith
  have hD : ‖(r+x-y).snd‖ < time (r+x-y) := by
    rw [h1,map_sub,map_add,a.ht,c.ht]
    linarith
  have h4 : ‖r.snd‖+‖(r+x).snd‖+1/2 ≤ curve ‖(x+w).snd‖ := rms h3
  have h5 : time r + 1/2 + ‖(r+x).snd‖ < k := by
    rw [htime]
    unfold t
    linarith
  have hn := time_nonneg (show cone r from hR.le)
  refine ⟨r,hR,hD,?_,?_⟩
  · rw [norm_eq,map_add,a.ht,abs_of_nonneg (by linarith : 0 ≤ time r + 1/2)]
    exact h5
  · rw [norm_eq,map_add,map_sub,map_add,a.ht,b.ht,c.ht,h2,
      abs_of_nonneg (by linarith : 0 ≤ time r + 1/2 - 1/2 + 1/2)]
    linarith

end ConeStability.FiveRays.Bloch.Rigidity
