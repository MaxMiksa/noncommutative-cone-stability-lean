import NoncommutativeConeStability.TracialSpace
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open Filter Topology
namespace ConeStability.Center.Tracial
open Spectral
variable {n : ℕ}

def cube (a : M n) := tr (a*a*a)

theorem cubeNonneg {a : M n} (ha : a.PosSemidef) : 0 ≤ cube a :=
  product (show (a*a).PosSemidef by simpa only [self ha] using gram a) ha

/-- A hs plane for the trace power, without commutativity. -/
theorem young {a b : M n} (ha : a.PosSemidef) (hb : b.PosSemidef) :
    3 * tr (a*a*b) ≤ 2*cube a + cube b := by
  have p := gram (a-b)
  rw [star_sub,self ha,self hb] at p
  have h := product p ha
  have k := product p hb
  have rot (x y : M n) : tr (x*y*x)=tr (x*x*y) := by
    rw [cycle (x*y),← mul_assoc]
  have rot' (x y : M n) : tr (y*x*x)=tr (x*x*y) := by
    rw [mul_assoc,cycle]
  simp only [sub_mul,mul_sub,map_sub] at h k
  rw [rot a b,rot' a b] at h
  rw [rot' b a,rot b a] at k
  unfold cube
  linarith

def power (x : Space n) := ⟪root x,incl x⟫

theorem power_eq (x : Space n) : power x = cube (split x).u + cube (split x).v := by
  rw [power,root,inner_eq,← splitValue x]
  let a := split x
  change tr (a.root*a.value) = cube a.u + cube a.v
  simp only [Parts.root,Parts.value,sub_mul,mul_sub,← mul_assoc,a.disjoint,Discrete.orth a,
    zero_mul,neg_mul,sub_zero,zero_sub,sub_neg_eq_add,map_add,cube]

theorem powerNonneg (x : Space n) : 0 ≤ power x := by
  rw [power_eq]
  exact add_nonneg (cubeNonneg (split x).pos) (cubeNonneg (split x).neg)

theorem support (x y : Space n) :
    3 * ⟪root x,incl y⟫ ≤ 2 * power y + power x := by
  rw [root,inner_eq,← splitValue y,power_eq,power_eq]
  let a := split x
  let b := split y
  have h := young (n := n) (a := b.u) (b := a.u) b.pos a.pos
  have k := young (n := n) (a := b.v) (b := a.v) b.neg a.neg
  have s : 0 ≤ tr (b.u*b.u*a.v) := (laws n).product ((laws n).squareOf b.pos) a.neg
  have t : 0 ≤ tr (b.v*b.v*a.u) := (laws n).product ((laws n).squareOf b.neg) a.pos
  change 3 * tr (a.root*b.value) ≤ 2*(cube b.u+cube b.v)+(cube a.u+cube a.v)
  rw [cycle]
  simp only [Parts.root,Parts.value,sub_mul,mul_sub,map_sub]
  linarith

section Variation
variable {D Y : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (i : D →ₗ[ℝ] Y) (g : D → Y) (P : D → ℝ)

theorem scalarSupport (x y : D)
    (h : 3 * ⟪g x,i y⟫ ≤ 2 * P y + P x) (e : P x = ⟪g x,i x⟫) :
    (3/2:ℝ) * ⟪g x,i (y-x)⟫ ≤ P y - P x := by
  rw [map_sub,inner_sub_right]
  linarith

theorem slope_bound {a b d t : ℝ} (ht : t ≠ 0) (h : t*a ≤ d) (k : d ≤ t*b) :
    |t⁻¹*d-a| ≤ |b-a| := by
  rw [← div_eq_inv_mul]
  rcases lt_or_gt_of_ne ht with hn|hp
  · have u := (div_le_iff_of_neg hn).mpr (by linarith : a*t ≤ d)
    have v := (le_div_iff_of_neg hn).mpr (by linarith : d ≤ b*t)
    rw [abs_of_nonpos (sub_nonpos.mpr u),abs_of_nonpos (sub_nonpos.mpr (v.trans u))]
    linarith
  · have u := (le_div_iff₀ hp).mpr (by linarith : a*t ≤ d)
    have v := (div_le_iff₀ hp).mpr (by linarith : d ≤ b*t)
    rw [abs_of_nonneg (sub_nonneg.mpr u),abs_of_nonneg (sub_nonneg.mpr (u.trans v))]
    linarith

theorem directional (hc : Continuous g)
    (hs : ∀ x y, (3/2:ℝ) * ⟪g x,i (y-x)⟫ ≤ P y - P x) (x u : D) :
    HasDerivAt (fun t : ℝ => P (x+t • u)) ((3/2:ℝ)*⟪g x,i u⟫) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  let f := fun t : ℝ => (3/2:ℝ)*⟪g (x+t • u),i u⟫
  have c : Continuous f :=
    continuous_const.mul ((hc.comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const)
  have h : Tendsto (fun t => |f t-f 0|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have q := ((c.tendsto 0).sub (tendsto_const_nhds (x := f 0))).abs
    simpa using q.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => norm_nonneg _))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have a := hs x (x+t • u)
  have b := hs (x+t • u) x
  rw [add_sub_cancel_left,map_smul,real_inner_smul_right] at a
  rw [← neg_sub,add_sub_cancel_left,map_neg,map_smul,inner_neg_right,real_inner_smul_right] at b
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul,Real.norm_eq_abs,f]
  apply slope_bound (show t ≠ 0 from ht) <;> linarith

theorem continuousPair (hi : Continuous i) (hg : Continuous g) :
    Continuous (fun x => ⟪g x,i x⟫) := hg.inner hi

end Variation

theorem supporting (x y : Space n) :
    (3/2:ℝ) * ⟪root x,incl (y-x)⟫ ≤ power y - power x :=
  scalarSupport incl root power x y (support x y) rfl

theorem powerContinuous : Continuous (power (n := n)) :=
  continuousPair incl root incl.continuous_of_finiteDimensional rootContinuous

theorem derivative (x u : Space n) :
    HasDerivAt (fun t : ℝ => power (x+t • u)) ((3/2:ℝ)*⟪root x,incl u⟫) 0 :=
  directional incl root power rootContinuous supporting x u

theorem coercive (x : Space n) : 3*‖x‖ ≤ 2*power x + 2*tr (1 : M n) := by
  rw [← rootNorm,← real_inner_self_eq_norm_sq,root,inner_eq,power_eq]
  let a := split x
  change 3*tr (a.root*a.root) ≤ 2*(cube a.u+cube a.v) + _
  have h := young (a := a.u) (b := (1 : M n)) a.pos Matrix.PosSemidef.one
  have k := young (a := a.v) (b := (1 : M n)) a.neg Matrix.PosSemidef.one
  simp only [cube,mul_one] at h k
  simp only [Parts.root,sub_mul,mul_sub,a.disjoint,Discrete.orth a,sub_zero,zero_sub,
    sub_neg_eq_add,map_add,cube]
  linarith

variable {V : Type*} [Fintype V]

theorem minimum (x : V → Space n) :
    ∃ c : Space n, ∀ d : Space n, ∑ v, power (x v-c) ≤ ∑ v, power (x v-d) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨0,fun _ => by simp⟩
  | inr h =>
    letI := FiniteDimensional.proper_real (Space n)
    let i := Classical.choice h
    let F := fun d : Space n => ∑ v, power (x v-d)
    let R := ‖x i‖ + (2*F 0+2*tr (1 : M n))/3
    have bound (d : Space n) (hd : F d ≤ F 0) : d ∈ Metric.closedBall (0 : Space n) R := by
      have s : power (x i-d) ≤ F d :=
        Finset.single_le_sum (f := fun v => power (x v-d))
          (fun _ _ => powerNonneg _) (Finset.mem_univ i)
      rw [Metric.mem_closedBall,dist_zero_right]
      unfold R
      linarith [coercive (x i-d),norm_sub_norm_le (x i) d,norm_sub_norm_le d (x i),
        norm_sub_rev d (x i)]
    have hc : Continuous F := continuous_finset_sum _ fun v _ =>
      powerContinuous.comp (continuous_const.sub continuous_id)
    obtain ⟨c,_,hc'⟩ := (isCompact_closedBall (0 : Space n) R).exists_isMinOn
      ⟨0,bound 0 le_rfl⟩ hc.continuousOn
    refine ⟨c,fun d => ?_⟩
    rcases le_total (F d) (F 0) with hd|hd
    · exact hc' (bound d hd)
    · exact (hc' (bound 0 le_rfl)).trans hd

end ConeStability.Center.Tracial
