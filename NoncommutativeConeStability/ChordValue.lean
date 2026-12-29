import NoncommutativeConeStability.Chords
import NoncommutativeConeStability.RigidityChord

noncomputable section
open Filter Topology
namespace ConeStability.FiveRays.Bloch.Chords
open Rigidity

theorem markPure {h i x} (m : Mark h i x) : Pure x := by
  have t := m.tr
  change 2 * time x = 1 at t
  have eq : time x = 1/2 := by linarith
  refine ⟨eq,?_⟩
  have g := m.size
  rw [norm_eq,eq,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at g
  linarith

theorem centerPure : Pure (V 0) := by
  have e := space_sq (V 0)
  refine ⟨rfl,?_⟩
  simp only [V,point_u,point_v,point_z,add_zero,width_zero] at e ⊢
  nlinarith only [circle,e,norm_nonneg (point 0 s q).snd]

variable {h : ℕ → ℝ} (good : ∀ n, Small (h n)) (lim : Tendsto h atTop (𝓝 0))

def model : Sample where
  X _ := U s
  W _ := U (-s)
  Y n := V (h n/2)
  Z n := V (-(h n/2))
  D _ := W
  x := U s
  w := U (-s)
  y := V 0
  d := W
  hx := ⟨fun n => (rays (good n)).1.mem,tendsto_const_nhds,markPure (rays (good 0)).1⟩
  hw := ⟨fun n => (rays (good n)).2.1.mem,tendsto_const_nhds,markPure (rays (good 0)).2.1⟩
  hy := ⟨fun n => (rays (good n)).2.2.1.mem,by
    rw [Converges,tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      approach (good n) (by linarith [(good n).pos]) le_rfl) lim,centerPure⟩
  hz := ⟨fun n => (rays (good n)).2.2.2.1.mem,by
    rw [Converges,tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      approach (good n) (by linarith) (by linarith [(good n).pos])) lim,centerPure⟩
  hd := ⟨fun n => (rays (good n)).2.2.2.2.1.mem,tendsto_const_nhds,
    markPure (rays (good 0)).2.2.2.2.1⟩
  a _ := 1/2
  b _ := 1/2
  p n := cluster (h n)
  q n := cluster (h n)
  e n := single (h n)
  ha _ := by norm_num
  hb _ := by norm_num
  hp n := (normalized (good n)).1.le
  hq n := (normalized (good n)).1.le
  he n := (normalized (good n)).2.1.le
  la := tendsto_const_nhds
  lb := tendsto_const_nhds
  lp := by
    have a := cluster_limits.1.comp lim
    simpa only [Function.comp_apply,show (1:ℝ)/4+1/4=1/2 by norm_num] using a.add a
  le := cluster_limits.2.comp lim
  balance n := (normalized (good n)).2.2.2

include good lim in
theorem scoreEq (n : ℕ) :
    (model good lim).score (fun j => scaled (h j)) n = level (h n) := by
  obtain ⟨a,b',p,t,e,_⟩ := rays (good n)
  obtain ⟨pc,ps,pw,_⟩ := normalized (good n)
  have hom := (scaled_witness (good n)).1
  have hf : 0 < (1:ℝ)/2 := by norm_num
  simp only [Sample.score,Sample.total,Rigidity.cost,Rigidity.mass,model,
    norm_smul,Real.norm_of_nonneg hf.le,Real.norm_of_nonneg pc.le,Real.norm_of_nonneg ps.le,
    a.size,b'.size,p.size,t.size,e.size,mul_one,hom _ _ hf.le a.mem,hom _ _ hf.le b'.mem,
    hom _ _ pc.le p.mem,hom _ _ pc.le t.mem,hom _ _ ps.le e.mem]
  simp only [scaled,onPositive a,onPositive b',onNegative p,onNegative t,onNegative e,neg_div]
  change |(1/2)*level (h n)+(1/2)*level (h n)-cluster (h n)*(-level (h n))-
    cluster (h n)*(-level (h n))-single (h n)*(-level (h n))| /
    (1/2+1/2+cluster (h n)+cluster (h n)+single (h n)) = _
  have pos : 0 < level (h n) := div_pos (by linarith [cb.1]) (by linarith [(good n).pos])
  rw [show single (h n) = 1-2*cluster (h n) by linarith only [pw]]
  ring_nf
  simp [abs_of_pos pos,abs_mul]

theorem optimal : IsGreatest
    {r : ℝ | ∃ (s : Sample) (F : ℕ → H → ℝ), (∀ n, Hom (F n)) ∧
      (∀ n, UnitError (F n)) ∧ limsup (s.score F) atTop = r} ((5+Real.sqrt 15)/8) := by
  constructor
  · let h := fun n : ℕ => (0.001:ℝ) / ((n:ℝ)+1)
    have g (n) : Small (h n) := ⟨by unfold h; positivity,
      div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩
    have l : Tendsto h atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine ⟨model g l,fun n => scaled (h n),fun n => (scaled_witness (g n)).1,
      fun n => (scaled_witness (g n)).2.1,?_⟩
    exact ((level_limit.comp l).congr' (Eventually.of_forall fun n => (scoreEq g l n).symm)).limsup_eq
  · rintro r ⟨s,F,a,b,rfl⟩
    exact s.pureChord F a b

end ConeStability.FiveRays.Bloch.Chords
