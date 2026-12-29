import NoncommutativeConeStability.ChordsRays

noncomputable section
namespace ConeStability.FiveRays.Bloch.Chords
open Filter Topology
set_option maxHeartbeats 1000000

theorem distinct {h} (d : Small h) :
    [U s,U (-s),V (h/2),V (-(h/2)),W].Nodup := by
  obtain ⟨p,n,u',v',w,sp,_,_⟩ := rays d
  have diff {x y} (a : Mark h true x) (b' : Mark h false y) : x ≠ y := by
    rintro rfl
    exact a.tip.toFace.disjoint b'.tip.toFace
  have k : U s ≠ U (-s) := by
    intro e
    have a := congrArg (X true) e
    rw [U,U,point_X,point_X] at a
    linarith
  have j : V (h/2) ≠ V (-(h/2)) := by
    intro e
    have a := congrArg Z e
    rw [V,V,point_Z,point_Z] at a
    linarith [d.pos]
  have l {e} (ne : e ≠ 0) : V e ≠ W := by
    intro eq
    have a := congrArg Z eq
    rw [V,W,point_Z,point_Z] at a
    exact ne (by linarith)
  simp [k,j,diff p u',diff p v',diff p w,diff n u',diff n v',diff n w,
    l (by linarith [d.pos] : h/2 ≠ 0),l (by linarith [d.pos] : -(h/2) ≠ 0)]

def cluster (h : ℝ) := s / (2*half h)
def single (h : ℝ) := mass h / (2*half h)

theorem normalized {h} (d : Small h) :
    0 < cluster h ∧ 0 < single h ∧ 2*cluster h+single h = 1 ∧
    (1/2:ℝ) • U s + (1/2:ℝ) • U (-s) =
    cluster h • V (h/2)+cluster h • V (-(h/2))+single h • W := by
  obtain ⟨_,_,_,_,_,sp,mp,hp⟩ := rays d
  have p : 0 < 2*half h := by linarith
  refine ⟨div_pos sp p,div_pos mp p,?_,?_⟩
  · unfold cluster single
    rw [← mul_div_assoc,← add_div,div_eq_iff p.ne']
    unfold half
    ring
  have k := congrArg (fun x : H => (2*half h)⁻¹ • x) (balance h)
  simp only [smul_add,smul_smul] at k
  have j : (2*half h)⁻¹ * half h = 1/2 := by
    rw [inv_mul_eq_div,div_eq_iff p.ne']; ring
  rw [j,inv_mul_eq_div,inv_mul_eq_div] at k
  exact k

theorem width_zero : width q = s := rfl

theorem cluster_limits :
    Tendsto cluster (𝓝 0) (𝓝 (1/4)) ∧ Tendsto single (𝓝 0) (𝓝 (1/2)) := by
  have sp : 0 < s := by linarith [sb.1]
  have w : Continuous width := by
    unfold width
    exact (continuous_const.sub (continuous_id.pow 2)).sqrt
  have m : Continuous mass := by
    unfold mass
    exact (w.comp (continuous_const.add (continuous_id.div_const 2))).add
      (w.comp (continuous_const.add (continuous_id.div_const 2).neg))
  have p : Continuous half := continuous_const.add (m.div_const 2)
  have ma : mass 0 = 2*s := by simp [mass,width_zero,two_mul]
  have ha : half 0 = 2*s := by rw [half,ma]; ring
  have ne : 2*half 0 ≠ 0 := by rw [ha]; linarith
  have k : ContinuousAt cluster 0 :=
    continuousAt_const.div (continuousAt_const.mul p.continuousAt) ne
  have l : ContinuousAt single 0 := m.continuousAt.div (continuousAt_const.mul p.continuousAt) ne
  have a : cluster 0 = 1/4 := by
    rw [cluster,div_eq_iff ne,ha]; ring
  have b' : single 0 = 1/2 := by
    rw [single,div_eq_iff ne,ma,ha]; ring
  exact ⟨a ▸ k.tendsto,b' ▸ l.tendsto⟩

theorem approach {h e : ℝ} (d : Small h) (lo : -h/2 ≤ e) (hi : e ≤ h/2) :
    ‖V e - V 0‖ ≤ h := by
  have k := space_sq (V e - V 0)
  rw [norm_eq]
  simp only [V,map_sub,point_time,point_z,point_u,point_v,add_zero,width_zero,
    sub_self,abs_zero,zero_add] at k ⊢
  obtain ⟨_,_,l,u'⟩ := width_band d lo hi
  have a := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u')
  have b' := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  nlinarith only [k,a,b',d.pos,sq_nonneg h]

theorem midpoint_norm {h} (d : Small h) : ‖U s+U (-s)‖ = 1+q := by
  obtain ⟨p,n,_⟩ := rays d
  have k := space_sq (U s+U (-s))
  simp only [U,map_add,point_z,point_u,point_v] at k
  have e : ‖(U s+U (-s)).snd‖ = q := by
    unfold U
    nlinarith only [k,qb.1,norm_nonneg (point s 0 q + point (-s) 0 q).snd]
  rw [positive_norm (cone_add p.mem n.mem),e,map_add,U,U,point_time,point_time]
  ring

theorem zero_extension_fails {h} (d : Small h) (G : H → ℝ)
    (special : ∀ x, Tip h true x → G x = c*T x)
    (ordinary : ∀ x, (∀ i, ¬Tip h i x) → G x = 0) :
    ∃ x y, cone x ∧ cone y ∧ ‖x+y‖ < |G (x+y)-G x-G y| := by
  obtain ⟨p,n,_⟩ := rays d
  have k : ∀ i, ¬Tip h i (U s+U (-s)) := by
    intro i f
    have a := f.pure
    rw [R,midpoint_norm d,map_add,p.tr,n.tr] at a
    linarith [qb.2]
  refine ⟨_,_,p.mem,n.mem,?_⟩
  rw [ordinary _ k,special _ p.tip,special _ n.tip,p.tr,n.tr,midpoint_norm d]
  exact lt_of_lt_of_le (by linarith [ce]) (neg_le_abs _)

theorem clash : ∃ x, cone x ∧ M true x < L true x := by
  obtain ⟨p,n,_⟩ := sphere (a := 1) (d := 0) (w := 0) (by norm_num)
  refine ⟨_,p,?_⟩
  rw [M,L,R,n,point_X,abs_one,point_T]
  linarith [ab.1]

end ConeStability.FiveRays.Bloch.Chords
