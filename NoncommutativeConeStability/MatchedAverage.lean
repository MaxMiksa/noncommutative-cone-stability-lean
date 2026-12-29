import NoncommutativeConeStability.MatchedPair
import NoncommutativeConeStability.Averages

noncomputable section
namespace ConeStability.Two.Matched
open FiveRays.Bloch AxisModel Finset
open scoped RealInnerProductSpace

variable {ι : Type} {s t : Finset ι} {a b m n δ : ℝ}
variable {S T : Hermitian} {F : Hermitian → ℝ}

/-- Keep the sampling weights but normalize each leaf to norm one. -/
theorem rescale (D : Distribution cone S F s a m) (ha : 1 ≤ a)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → cone x → F (t • x) = t * F x) :
    Nonempty (Distribution cone (a⁻¹ • S) F s 1 (a⁻¹*m)) := by
  have hp : 0 < a := by linarith
  have hi := (inv_pos.mpr hp).le
  refine ⟨⟨D.w, fun i => a⁻¹ • D.x i, D.nonneg, D.total,
    fun i => cone_smul hi (D.positive i), ?_, ?_, ?_⟩⟩
  · intro i
    rw [norm_smul,Real.norm_of_nonneg hi,D.size,inv_mul_cancel₀ hp.ne']
  · conv_rhs => rw [← D.mean,smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _
  · conv_rhs => rw [← D.eval,mul_sum]
    exact sum_congr rfl fun i _ => by dsimp only; rw [hom _ _ hi (D.positive i),mul_left_comm]

private def avg (D : Distribution cone T F s a m) (f : ι → ℝ) :=
  ∑ i ∈ s, D.w i * f i

private theorem avgConst (D : Distribution cone T F s a m) (c : ℝ) :
    avg D (fun _ => c) = c := by rw [avg,← sum_mul,D.total,one_mul]

private theorem avgSub (D : Distribution cone T F s a m) (f g : ι → ℝ) :
    avg D (fun i => f i-g i) = avg D f - avg D g := by
  simp only [avg,mul_sub,sum_sub_distrib]

private theorem avgAdd (D : Distribution cone T F s a m) (f g : ι → ℝ) :
    avg D (fun i => f i+g i) = avg D f + avg D g := by
  simp only [avg,mul_add,sum_add_distrib]

private theorem avgLeft (D : Distribution cone T F s a m) (c : ℝ) (f : ι → ℝ) :
    avg D (fun i => c*f i) = c*avg D f := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem avgRight (D : Distribution cone T F s a m) (f : ι → ℝ) (c : ℝ) :
    avg D (fun i => f i*c) = avg D f*c := by
  simp only [avg,sum_mul,mul_assoc]

private theorem avgLinear (D : Distribution cone T F s a m) (L : Hermitian →ₗ[ℝ] ℝ) :
    avg D (fun i => L (D.x i)) = L T := D.linear L

private theorem avgValue (D : Distribution cone T F s a m) :
    avg D (fun i => F (D.x i)) = m := D.eval

private theorem avgBound (D : Distribution cone T F s a m) {f g : ι → ℝ}
    (h : ∀ i, |f i| ≤ g i) : |avg D f| ≤ avg D g :=
  averageAbs D.w D.nonneg s f g h

/-- Average first over the second leaf and then over the first. The transverse
term vanishes and the product of diagonal entries factors. -/
theorem paired (A : Axis cone S) (E : Exact A)
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → cone x → F (t • x) = t * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, cone x → |F x| ≤ 4/3*δ*‖x‖)
    (D : Distribution cone (a⁻¹ • S) F s 1 m)
    (G : Distribution cone (b⁻¹ • S) F t 1 n) :
    |m-n-(a⁻¹*A.q S-b⁻¹*A.q S)*F A.Q| ≤
      2*δ*(1.1482 + 17.06*((1-a⁻¹)+(1-b⁻¹)) +
        0.005*(a⁻¹*A.q S + b⁻¹*A.q S - 2*(a⁻¹*A.q S)*(b⁻¹*A.q S))) := by
  have first (i) :
      |F (D.x i)-n-(A.q (D.x i)-b⁻¹*A.q S)*F A.Q| ≤
        2*δ*(1.1482 + 17.06*((1-A.p (D.x i))+(1-b⁻¹)) +
          0.005*(A.q (D.x i) + b⁻¹*A.q S - 2*A.q (D.x i)*(b⁻¹*A.q S))) := by
    have cross : avg G (fun j => ⟪A.u (D.x i),A.u (G.x j)⟫) = 0 := by
      have h := congrArg (fun y => ⟪A.u (D.x i),A.u y⟫) G.mean
      simp only [map_sum,map_smul,inner_sum,real_inner_smul_right,A.diag,inner_zero_right,
        mul_zero] at h
      exact h
    have h := avgBound G (fun j => sample E hd hom defect size
      (D.positive i) (G.positive j) (D.size i) (G.size j))
    simpa only [avgConst,avgSub,avgAdd,avgLeft,avgRight,avgLinear,avgValue,cross,
      map_smul,smul_eq_mul,A.top,mul_one,mul_zero,sub_zero] using h
  have h := avgBound D first
  simpa only [avgConst,avgSub,avgAdd,avgLeft,avgRight,avgLinear,avgValue,
    map_smul,smul_eq_mul,A.top,mul_one] using h

theorem evalBound (D : Distribution cone S F s 1 m)
    (size : ∀ x, cone x → |F x| ≤ 4/3*δ*‖x‖) :
    |m| ≤ 4/3*δ := by
  have h := avgBound D (fun i => size _ (D.positive i))
  simpa only [D.size,mul_one,avgConst,avgValue] using h

end ConeStability.Two.Matched
