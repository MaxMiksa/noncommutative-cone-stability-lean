import NoncommutativeConeStability.PairingCost
import NoncommutativeConeStability.EnvelopeCommon

noncomputable section
namespace ConeStability.Two.Envelope
open Pairing Matched FiveRays.Bloch AxisModel
open scoped RealInnerProductSpace

variable {S x y : Hermitian} {A : Axis cone S} {F : Hermitian → ℝ} {δ : ℝ}

/-- Only steps up to one half require a merge. For larger steps the original
uniform bound suffices, with zero excess. -/
theorem liftedCost (E : Exact A)
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → cone x → F (t • x) = t * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, cone x → |F x| ≤ 4/3*δ*‖x‖)
    (hx : cone x) (hy : cone y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
    {a b g f t : ℝ}
    (pa : A.p x = 1-a) (pb : A.p y = 1-b)
    (qg : A.q x = 1-g) (qf : A.q y = 1-f)
    (hg : g ≤ f) (ht : 0 ≤ t) (hz : t = 0 → ‖A.u x-A.u y‖^2 = 0 ∧
      25*b/24 + 3*⟪A.u x,A.u y⟫/2 ≤ 0 ∨ ‖A.u x-A.u y‖^2 = 0 ∧ b ≤ 0)
    (eq : t^2 = ‖A.u x-A.u y‖^2 + t * min (25*b/24 + 3*⟪A.u x,A.u y⟫/2) (3*b/2)) :
    ∃ H : ℝ, 0 ≤ H ∧ H*(H+g/2) ≤ b*(f-g/2-H) ∧
      |F x-F y-(f-g)*F A.Q| ≤ 2*δ*(1+H+2/3*((3+g)*t+a-b)) := by
  have lx := leaf E hx nx
  have ly := leaf E hy ny
  simp only [pa,pb,qg,qf,sub_sub_cancel] at lx ly
  obtain ⟨ha,hg₀,hag,_,vx⟩ := lx
  obtain ⟨hb,hf₀,hbf,ey,vy⟩ := ly
  by_cases small : t ≤ 1/2
  · let k := f-(1-t)*g
    let W := y + k • A.Q
    let D := W - (1-t) • x
    have hu : 0 ≤ 1-t := by linarith
    have hk : 0 ≤ k := by unfold k; linarith [mul_nonneg ht hg₀]
    have wp : A.p W = 1-b := by simp [W,A.pQ,pb]
    have wq : A.q W = 1-(1-t)*g := by
      simp only [W,map_add,map_smul,smul_eq_mul,A.qQ,qf,k]
      ring
    have wu : A.u W = A.u y := by simp [W,A.uQ]
    have dp : A.p D = t-b+(1-t)*a := by
      simp only [D,map_sub,map_smul,smul_eq_mul,wp,pa]
      ring
    have dq : A.q D = t := by
      simp only [D,map_sub,map_smul,smul_eq_mul,wq,qg]
      ring
    have det := determinant (A.u x) (A.u y) a b t
      (by linarith [sq_nonneg a]) (by linarith [sq_nonneg b]) ht small eq
    have pos : cone D := by
      apply E.positive
      · rw [dp]
        rcases ht.eq_or_lt with e|e
        · have hbt : b ≤ t := by
            rcases hz e.symm with ⟨he,h⟩|⟨_,h⟩
            · rw [norm_sub_sq_real] at he
              linarith only [h,he,ht,sq_nonneg ‖A.u x‖,sq_nonneg ‖A.u y‖]
            · exact h.trans ht
          exact add_nonneg (sub_nonneg.mpr hbt) (mul_nonneg hu ha)
        · exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans det) e
      · rwa [dq]
      · rw [dp,dq,show A.u D = A.u y - (1-t) • A.u x by rw [← wu]; simp only [D,map_sub,map_smul]]
        exact det
    have bound : ‖D‖ ≤ a-b+2*t := by
      apply (E.trace_le _ pos).trans
      rw [dp,dq]
      linarith [mul_nonneg ht ha]
    have hw : W = (1-t) • x + D := by unfold D; abel
    have hw' : W = y + k • A.Q := rfl
    have hQ := cone_smul hk A.proj
    have wh : 0 ≤ ‖W‖-1 := sub_nonneg.mpr (ny.ge.trans (monotone hy hQ))
    have we := E.boundary W (cone_add hy hQ)
    rw [wp,wq,wu,ey] at we
    refine ⟨‖W‖-1,wh,?_,?_⟩
    · have aux := mul_le_mul_of_nonneg_right small (mul_nonneg hg₀ (add_nonneg wh hb))
      linarith only [we,aux]
    · have h := merge hd hom defect size hx hy nx ht hu hk hg₀ pos hw' hw bound
      rw [show k-t*g = f-g by unfold k; ring] at h
      rw [show 1+(‖W‖-1) = ‖W‖ by ring]
      exact h
  · refine ⟨0,le_rfl,?_,?_⟩
    · rw [zero_mul]
      exact mul_nonneg hb (by linarith)
    · have d : 1/2+(f-g) ≤ (3+g)*t+a-b := by
        linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge small) (show 0 ≤ 3+g by linarith),
          ha,hbf,hg₀]
      have h₁ := size x hx
      have h₂ := size y hy
      rw [nx,abs_le] at h₁
      rw [ny,abs_le] at h₂
      have h₃ := mul_le_mul_of_nonneg_left ((size _ A.proj).trans
        (mul_le_mul_of_nonneg_left A.size (show (0 : ℝ) ≤ 4/3*δ by positivity))) (sub_nonneg.mpr hg)
      rw [← abs_of_nonneg (sub_nonneg.mpr hg),← abs_mul,abs_le,abs_of_nonneg (sub_nonneg.mpr hg)] at h₃
      rw [abs_le]
      constructor <;> linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left d hd]

/-- Return to the original order before taking either expectation. -/
theorem pairEnvelope (E : Exact A)
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → cone x → F (t • x) = t * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, cone x → |F x| ≤ 4/3*δ*‖x‖)
    (hx : cone x) (hy : cone y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) :
    |F x-F y-(A.q x-A.q y)*F A.Q| ≤
      2*δ*(1.146 + (13+61/72)*((1-A.p x)+(1-A.p y)) - 22.25*⟪A.u x,A.u y⟫ +
        0.022*|A.q x-A.q y|) := by
  wlog order : 1-A.q x ≤ 1-A.q y generalizing x y
  · have h := this hy hx ny nx (le_of_not_ge order)
    rw [← abs_neg,show -(F x-F y-(A.q x-A.q y)*F A.Q) =
      F y-F x-(A.q y-A.q x)*F A.Q by ring, real_inner_comm (A.u y) (A.u x),abs_sub_comm (A.q x) (A.q y)]
    linarith only [h]
  let a := 1-A.p x
  let b := 1-A.p y
  let g := 1-A.q x
  let f := 1-A.q y
  let c := ⟪A.u x,A.u y⟫
  let d := 25*b/24 + 3*c/2
  let r := ‖A.u x-A.u y‖^2
  let R := Real.sqrt (r + (d/2)^2)
  obtain ⟨ha,hg,_,ex,vx⟩ := leaf E hx nx
  obtain ⟨hb,_,hbf,_,vy⟩ := leaf E hy ny
  have hn : 0 ≤ r := sq_nonneg _
  have hR : R^2 = r + (d/2)^2 := Real.sq_sqrt (by positivity)
  have hf : f ≤ 1 := by unfold f; linarith only [hb,hbf]
  rw [show A.q x-A.q y = f-g by unfold f g; ring,
    abs_of_nonneg (show 0 ≤ f-g from sub_nonneg.mpr order)]
  change |F x-F y-(f-g)*F A.Q| ≤ 2*δ*(1.146+(13+61/72)*(a+b)-22.25*c+0.022*(f-g))
  rcases le_total 0.96 g with big|small
  · exact common E hd defect size hx hy nx ny
      (by unfold a; ring) (by unfold b; ring) (by unfold g; ring) (by unfold f; ring)
      order big
  obtain ⟨t,ht,hu,hz,he⟩ := step r d b hn
  obtain ⟨H,hH,hcost,h⟩ := liftedCost E hd hom defect size hx hy nx ny
    (a := a) (b := b) (g := g) (f := f)
    (by unfold a; ring) (by unfold b; ring) (by unfold g; ring) (by unfold f; ring)
    order ht he hz
  obtain ⟨hr,hc⟩ := drift _ _ _ _ vx vy
  have bw : (1-g)*b ≤ a+b-2*c := by
    have aux := sq_nonneg ‖A.u x - g • A.u y‖
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_right,ex] at aux
    change 0 ≤ a*g - 2*(g*c) + g^2*‖A.u y‖^2 at aux
    rcases (show 0 ≤ g from hg).eq_or_lt with h₀|hp
    · change ‖A.u x‖^2 = a*g at ex
      rw [← h₀,mul_zero] at ex
      have zero : A.u x = 0 := norm_eq_zero.mp (by nlinarith only [ex])
      unfold c
      rw [zero,inner_zero_left,← h₀]
      unfold a
      linarith only [ha]
    apply le_of_mul_le_mul_left _ hp
    linarith only [aux,mul_le_mul_of_nonneg_left
      (show ‖A.u y‖^2 ≤ b by unfold b; linarith only [vy,sq_nonneg (1-A.p y)]) (sq_nonneg g)]
  have cost := spectral g f R H b (a+b-2*c) hg order hf hb (Real.sqrt_nonneg _)
    (hR.le.trans hr) bw hH hcost small
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have k : (3+g)*t ≤ (3+g)*(R+d/2) :=
    mul_le_mul_of_nonneg_left hu (by unfold g; linarith only [hg])
  have hg' : g ≤ 1 := order.trans hf
  have h₃ : (g-1/2)*c ≤ (a+b)/4 := by
    have p : |g-1/2| ≤ 1/2 := abs_le.mpr
      ⟨by unfold g; linarith only [hg],by unfold g at hg' ⊢; linarith only [hg']⟩
    apply (le_abs_self _).trans
    rw [abs_mul]
    have q : |c| ≤ (a+b)/2 := hc
    linarith only [mul_le_mul p q (abs_nonneg c) (by norm_num)]
  unfold d at k
  have pa : 0 ≤ a := ha
  have pb : 0 ≤ b := hb
  have aux := mul_nonneg pb (sub_nonneg.mpr hg')
  simp only [R,d,r,a,b,c,g,f] at cost k h₃ pa pb aux ⊢
  linarith only [cost,k,h₃,pa,pb,aux]

/-- Replace the absolute diagonal difference by a separately affine majorant
only after the sharper unsigned cost and signed correction have been separated. -/
theorem sample (E : Exact A)
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → cone x → F (t • x) = t * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, cone x → |F x| ≤ 4/3*δ*‖x‖)
    (hx : cone x) (hy : cone y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) :
    |F x-F y-(A.q x-A.q y)*F A.Q| ≤
      2*δ*(1.146 + (13+61/72)*((1-A.p x)+(1-A.p y)) - 22.25*⟪A.u x,A.u y⟫ +
        0.022*(A.q x + A.q y - 2*A.q x*A.q y)) := by
  apply (pairEnvelope E hd hom defect size hx hy nx ny).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  obtain ⟨px,bx⟩ := (A.bounds x hx).2.2
  obtain ⟨py,by'⟩ := (A.bounds y hy).2.2
  rw [nx] at bx
  rw [ny] at by'
  rw [abs_le]
  constructor <;> linarith only [mul_nonneg px (sub_nonneg.mpr by'),
    mul_nonneg py (sub_nonneg.mpr bx)]

end ConeStability.Two.Envelope
