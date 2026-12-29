import NoncommutativeConeStability.MatchedCost

noncomputable section
namespace ConeStability.Two.Matched
open FiveRays.Bloch AxisModel
open scoped RealInnerProductSpace

variable {S x y : Hermitian} {A : Axis cone S} {F : Hermitian → ℝ} {δ : ℝ}

theorem leaf (E : Exact A) (hx : cone x) (nx : ‖x‖ = 1) :
    0 ≤ 1-A.p x ∧ 0 ≤ 1-A.q x ∧ (1-A.p x)+(1-A.q x) ≤ 1 ∧
    ‖A.u x‖^2 = (1-A.p x)*(1-A.q x) ∧
    (1-A.p x)^2 + ‖A.u x‖^2 ≤ 1-A.p x := by
  have h := A.bounds x hx
  have k := E.boundary x hx
  have v := A.variance x hx
  rw [nx] at k v
  exact ⟨by linarith, by linarith, by linarith [E.trace_le x hx], k, by linarith⟩

/-- The two decompositions of W give opposite errors. The diagonal correction
uses the signed difference k - t*g, not the full coefficient k. -/
theorem merge
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → cone x → F (t • x) = t * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, cone x → |F x| ≤ 4/3*δ*‖x‖)
    (hx : cone x) (hy : cone y) (nx : ‖x‖ = 1)
    {D W : Hermitian} {t k g a b : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ 1-t) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hD : cone D) (hW : W = y + k • A.Q) (hw : W = (1-t) • x + D)
    (hsize : ‖D‖ ≤ a-b+2*t) :
    |F x-F y-(k-t*g)*F A.Q| ≤
      2*δ*(‖W‖ + 2/3*((3+g)*t+a-b)) := by
  have h₁ := defect _ _ (cone_smul hu hx) hD
  have h₂ := defect _ _ hy (cone_smul hk A.proj)
  rw [← hw, hom _ _ hu hx, abs_le] at h₁
  rw [← hW, hom _ _ hk A.proj, abs_le] at h₂
  have hx' := size x hx
  rw [nx,mul_one] at hx'
  have hq := (size _ A.proj).trans (mul_le_mul_of_nonneg_left A.size
    (show (0 : ℝ) ≤ 4/3*δ by positivity))
  have h₃ := abs_le.mp ((size D hD).trans (mul_le_mul_of_nonneg_left hsize
    (show (0 : ℝ) ≤ 4/3*δ by positivity)))
  have h₄ := mul_le_mul_of_nonneg_left hx' ht
  have h₅ := mul_le_mul_of_nonneg_left hq (mul_nonneg ht hg)
  rw [← abs_of_nonneg ht, ← abs_mul, abs_le, abs_of_nonneg ht] at h₄
  rw [← abs_of_nonneg (mul_nonneg ht hg), ← abs_mul, abs_le,
    abs_of_nonneg (mul_nonneg ht hg)] at h₅
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅]

/-- Only steps up to one half require a merge. For larger steps the original
uniform bound suffices, with zero excess. -/
theorem localCost (E : Exact A)
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → cone x → F (t • x) = t * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, cone x → |F x| ≤ 4/3*δ*‖x‖)
    (hx : cone x) (hy : cone y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
    {a b g f t : ℝ}
    (pa : A.p x = 1-a) (pb : A.p y = 1-b)
    (qg : A.q x = 1-g) (qf : A.q y = 1-f)
    (hg : g ≤ f) (ht : 0 ≤ t) (htb : b ≤ t)
    (eq : t^2 = ‖A.u x-A.u y‖^2 + 3*t*b/2) :
    ∃ H : ℝ, H^2 ≤ b*(f-g+‖A.u x-A.u y‖^2+3*b/4) ∧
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
    have pos : cone D := by
      apply E.positive
      · rw [dp]; exact add_nonneg (sub_nonneg.mpr htb) (mul_nonneg hu ha)
      · rwa [dq]
      · rw [dp,dq,show A.u D = A.u y - (1-t) • A.u x by rw [← wu]; simp only [D,map_sub,map_smul]]
        exact transverseCost _ _ _ _ _ (by linarith [sq_nonneg a]) (by linarith [sq_nonneg b])
          ht small eq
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
    refine ⟨‖W‖-1,?_,?_⟩
    · apply (excessCost _ b g f t hb (by linarith) hg₀ hg small wh (by linarith)
        (by linarith only [we])).trans
      apply mul_le_mul_of_nonneg_left _ hb
      linarith only [eq,mul_le_mul_of_nonneg_right small hb]
    · have h := merge hd hom defect size hx hy nx ht hu hk hg₀ pos hw' hw bound
      rw [show k-t*g = f-g by unfold k; ring] at h
      rw [show 1+(‖W‖-1) = ‖W‖ by ring]
      exact h
  · refine ⟨0,?_,?_⟩
    · rw [zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hb (add_nonneg (add_nonneg (sub_nonneg.mpr hg) (sq_nonneg _))
        (by positivity))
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

private theorem threeQuarters (b : ℝ) (hb : 0 ≤ b) : b ≤ 3*b/4+3*b/4 := by
  linarith

/-- Return to the original order before taking either expectation. -/
theorem sample (E : Exact A)
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → cone x → F (t • x) = t * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, cone x → |F x| ≤ 4/3*δ*‖x‖)
    (hx : cone x) (hy : cone y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) :
    |F x-F y-(A.q x-A.q y)*F A.Q| ≤
      2*δ*(1.1482 + 17.06*((1-A.p x)+(1-A.p y)) - (869/36)*⟪A.u x,A.u y⟫ +
        0.005*(A.q x + A.q y - 2*A.q x*A.q y)) := by
  wlog order : 1-A.q x ≤ 1-A.q y generalizing x y
  · have h := this hy hx ny nx (le_of_not_ge order)
    rw [← abs_neg,show -(F x-F y-(A.q x-A.q y)*F A.Q) =
      F y-F x-(A.q y-A.q x)*F A.Q by ring, real_inner_comm (A.u y) (A.u x)]
    linarith only [h]
  let a := 1-A.p x
  let b := 1-A.p y
  let g := 1-A.q x
  let f := 1-A.q y
  let R := Real.sqrt (‖A.u x-A.u y‖^2 + 9*b^2/16)
  obtain ⟨ha,hg,_,_,vx⟩ := leaf E hx nx
  obtain ⟨hb,hf,hbf,_,vy⟩ := leaf E hy ny
  have hR : R^2 = ‖A.u x-A.u y‖^2 + 9*b^2/16 := Real.sq_sqrt (by positivity)
  have hr : 3*b/4 ≤ R := by
    nlinarith only [hR,sq_nonneg ‖A.u x-A.u y‖,show 0 ≤ R from Real.sqrt_nonneg _]
  have hb' : 0 ≤ b := hb
  have ht : 0 ≤ R+3*b/4 := add_nonneg (Real.sqrt_nonneg _) (by positivity)
  obtain ⟨H,hH,h⟩ := localCost E hd hom defect size hx hy nx ny
    (a := a) (b := b) (g := g) (f := f)
    (by unfold a; ring) (by unfold b; ring) (by unfold g; ring) (by unfold f; ring)
    order ht ((threeQuarters b hb').trans (add_le_add hr le_rfl)) (by linarith only [hR])
  have hc := affineCost a b g f R H _ ⟪A.u x,A.u y⟫ ha hb hg order
    (by unfold f; linarith only [hb,hbf]) hR hH (by
      rw [norm_sub_sq_real]
      unfold a b
      linarith only [vx,vy,sq_nonneg (1-A.p x)])
  rw [show f-g = A.q x-A.q y by unfold f g; ring] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [a,b,g,f,sub_sub_cancel] using hc

end ConeStability.Two.Matched
