import NoncommutativeConeStability.EnvelopePure

noncomputable section
namespace ConeStability.Two.Envelope
open FiveRays.Bloch AxisModel Finset
open scoped RealInnerProductSpace

private theorem radiusCost (T r a b : ℝ)
    (ht : 0 < T) (hm : 1.99*T ≤ a+b)
    (hn : 37/75*(a+b) ≤ T/2+r) :
    2*1.16*T*T+4.9*(a*T+T*b-T*T-4*r^2) ≤ T*(1.32*(a+b)) := by
  linarith only [mul_le_mul_of_nonneg_right hm ht.le,
    mul_le_mul_of_nonneg_right hn ht.le,sq_nonneg (r-0.4817*T),sq_nonneg T]

variable {F : Hermitian → ℝ} {δ : ℝ} {ι : Type} {v : ι → Hermitian}

private theorem centered
    (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, Ray x → |F x| ≤ 1.3132*δ*‖x‖)
    (s t : Finset ι) (hv : ∀ i, cone (v i))
    (hs : s.card = 2) (ht : t.card = 3)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i)
    (mass : 1.99*trace (∑ i ∈ s, v i) ≤ (∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      1.32*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) := by
  let S := ∑ i ∈ s, v i
  let a := ∑ i ∈ s, ‖v i‖
  let b := ∑ i ∈ t, ‖v i‖
  have hp : cone S := sumCone s hv
  have ns : ‖S‖ = trace S/2+‖vec S‖ := by
    rw [positive_norm hp,tr_eq,vec_norm]; ring
  have ha : ‖S‖ ≤ a := norm_sum_le s v
  have hb : ‖S‖ ≤ b := by unfold S b; rw [eq]; exact norm_sum_le t v
  rcases le_or_gt ‖S‖ (37/75*(a+b)) with far|near
  · apply (outer hd defect s t hv hs ht eq).trans
    have cost : (7*‖S‖+b)/3 ≤ 1.32*(a+b) := by linarith only [far,ha]
    change δ*((7*‖S‖+b)/3) ≤ 1.32*δ*(a+b)
    linarith only [mul_le_mul_of_nonneg_left cost hd]
  have tp : 0 < trace S := by linarith only [near,ha,hb,(range hp).1,norm_nonneg S]
  have cost := radiusCost (trace S) ‖vec S‖ a b tp mass (near.le.trans ns.le)
  have pair (x y) (hx : cone x) (hy : cone y) :=
    mixedPair hd defect size hx hy
  have m := momentBound (fun _ h => h) (fun _ _ h p => cone_smul h p) hom pair s t hv eq
  have n := momentBound (fun _ h => h) (fun _ _ h p => cone_smul h p) hom pair t s hv eq.symm
  dsimp only at m n
  rw [← eq] at n
  unfold S a b at cost
  unfold S at tp
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ tp <;>
    linarith only [m,n,mul_le_mul_of_nonneg_left cost hd]

/-- For a two-against-three relation the mass condition is equivalent, at
positive common trace, to mean trace-weighted Bloch radius at least 0.99.
The statement also includes the zero relation. -/
theorem nearPure
    (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (s t : Finset ι) (hv : ∀ i, cone (v i))
    (hs : s.card = 2) (ht : t.card = 3)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i)
    (mass : 1.99*trace (∑ i ∈ s, v i) ≤ (∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      1.32*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) := by
  obtain ⟨l,hl⟩ := pureUpper hd hom defect
  obtain ⟨hg,dg⟩ := subtractLinear hom defect l
  have h := centered hd hg dg hl s t hv hs ht eq mass
  simp only [sum_sub_distrib,← map_sum,eq,sub_sub_sub_cancel_right] at h
  exact h

/-- Radius of the trace-normalized Bloch vector. The zero leaf has zero
weight in the average, independently of the convention for its radius. -/
def leafRadius (x : Hermitian) : ℝ := 2*‖vec x‖/trace x

def meanRadius (s : Finset ι) (w : ι → Hermitian) : ℝ :=
  (∑ i ∈ s, trace (w i)*leafRadius (w i))/trace (∑ i ∈ s, w i)

theorem radiusWeight (x : Hermitian) (h : cone x) :
    trace x * leafRadius x = 2*‖x‖ - trace x := by
  by_cases z : trace x = 0
  · have e := norm_le_zero_iff.mp ((range h).1.trans z.le)
    simp [e]
  rw [leafRadius,mul_div_cancel₀ _ z,vec_norm,positive_norm h,tr_eq]
  ring

theorem meanRadiusIdentity (s : Finset ι) (hv : ∀ i, cone (v i)) :
    meanRadius s v =
      (2*(∑ i ∈ s, ‖v i‖)-trace (∑ i ∈ s, v i))/trace (∑ i ∈ s, v i) := by
  unfold meanRadius
  have h (i) := radiusWeight _ (hv i)
  simp only [h,sum_sub_distrib,← mul_sum,← map_sum]

theorem radiusCondition (s t : Finset ι) (hv : ∀ i, cone (v i))
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i) (ht : 0 < trace (∑ i ∈ s, v i)) :
    0.99 ≤ (meanRadius s v + meanRadius t v)/2 ↔
      1.99*trace (∑ i ∈ s, v i) ≤ (∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖) := by
  rw [meanRadiusIdentity s hv,meanRadiusIdentity t hv,← eq,← add_div,
    le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ ht]
  constructor <;> intro h <;> linarith only [h]

theorem nearPureByRadius
    (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (s t : Finset ι) (hv : ∀ i, cone (v i))
    (hs : s.card = 2) (ht : t.card = 3)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i)
    (radius : 0.99 ≤ (meanRadius s v + meanRadius t v)/2) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      1.32*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) := by
  apply nearPure hd hom defect s t hv hs ht eq
  rcases lt_or_ge 0 (trace (∑ i ∈ s, v i)) with hp|hz
  · exact (radiusCondition s t hv eq hp).mp radius
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hz)
    (add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _))

end ConeStability.Two.Envelope
