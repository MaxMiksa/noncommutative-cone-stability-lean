import NoncommutativeConeStability.SimplexCone

noncomputable section
namespace ConeStability.SimplexFamily

def level (q B : ℝ) := (1+Real.sqrt (2*(1-B^2))*Real.sqrt (1-q^2)+B*q)/2

/-- A concrete choice of the two parameters, with the level certified from below.
The order is two raised to h + 1, and each side has h + 2 vertices. -/
def Certified (h : ℕ) (q B low : ℝ) :=
  ∃ D : Scheme, D.h = h ∧ D.q = q ∧ D.B = B ∧ low < c D ∧ c D = level q B

/-- Enclose the product of radicals by u and v and the edge size from below by w.
Only rational comparisons remain in each application. -/
theorem realize (h : ℕ) (t q B low u v w : ℝ)
    (ht : ((h+1 : ℕ) : ℝ)*t = 1)
    (tr : 0 < t ∧ t ≤ 1/2) (qr : 0 ≤ q ∧ q ≤ 0.49) (br : 0 ≤ B ∧ B ≤ 0.451)
    (bounds : 0 < u ∧ 0 < v ∧ 0.82 < w ∧
      u^2 < 2*(1-B^2)*(1-q^2) ∧ 2*(1-B^2)*(1-q^2) < v^2 ∧
      (2*w-1)^2 < q^2+(1-q^2)*((1-t)/2))
    (check : ∀ P n : ℝ, u < P → P < v → w < n →
      low < (1+P+B*q)/2 ∧ 1 < (1+P+B*q)/2 ∧
      (-0.332 ≤ B*q-P*t ∧ B*q-P*t ≤ -0.2) ∧
      (1+P+B*q)/2 < (2+0.66+(B*q-P*t))/2 ∧
      (1+(1+t)/4)*((1+P+B*q)/2) < 2*n ∧
      (1+P+B*q)/2-n < (1+(B*q-P*t))/2) :
    Certified h q B low := by
  let s := Real.sqrt (1-q^2)
  let A := Real.sqrt (2*(1-B^2))
  let n := (1+Real.sqrt (q^2+s^2*((1-t)/2)))/2
  have sq : 0 < 1-q^2 := by nlinarith [qr.1,qr.2]
  have ss : s^2 = 1-q^2 := Real.sq_sqrt sq.le
  have aa : A^2 = 2*(1-B^2) := Real.sq_sqrt (by nlinarith [br.1,br.2])
  have sp : 0 < s := Real.sqrt_pos.mpr sq
  have pp : 0 ≤ A*s := mul_nonneg (Real.sqrt_nonneg _) sp.le
  have ps : (A*s)^2 = 2*(1-B^2)*(1-q^2) := by rw [mul_pow,aa,ss]
  have ns : (2*n-1)^2 = q^2+s^2*((1-t)/2) := by
    have e : 2*n-1 = Real.sqrt (q^2+s^2*((1-t)/2)) := by unfold n; ring
    rw [e,Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (by linarith [tr.2])))]
  obtain ⟨hu,hv,hw,hp,hq,hn⟩ := bounds
  have up : u < A*s := by nlinarith only [pp,ps,hu,hp]
  have vp : A*s < v := by nlinarith only [pp,ps,hv,hq]
  have wn : w < n := by
    have e := ns
    rw [ss] at e
    have np : 0 ≤ 2*n-1 := by unfold n; linarith [Real.sqrt_nonneg (q^2+s^2*((1-t)/2))]
    nlinarith only [e,np,hn,hw]
  obtain ⟨lo,cr,mr,cm,em,ec⟩ := check (A*s) n up vp wn
  exact ⟨⟨⟨h,t,q,B,ht,tr,qr,br⟩,s,A,n,ss,aa,sp,ns,hw.trans wn,cr,mr,cm,em,ec⟩,rfl,rfl,rfl,lo,rfl⟩

end ConeStability.SimplexFamily
