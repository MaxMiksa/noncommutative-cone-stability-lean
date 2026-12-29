import NoncommutativeConeStability.PairingCost

noncomputable section
namespace ConeStability.Two.Pairing
open Matched FiveRays.Bloch AxisModel
open scoped RealInnerProductSpace

variable {S x y : Hermitian} {A : Axis cone S} {F : Hermitian → ℝ} {δ : ℝ}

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
    (hg : g ≤ f) (ht : 0 ≤ t) (hz : t = 0 → ‖A.u x-A.u y‖^2 = 0 ∧
      25*b/24 + 3*⟪A.u x,A.u y⟫/2 ≤ 0 ∨ ‖A.u x-A.u y‖^2 = 0 ∧ b ≤ 0)
    (eq : t^2 = ‖A.u x-A.u y‖^2 + t * min (25*b/24 + 3*⟪A.u x,A.u y⟫/2) (3*b/2)) :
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
    refine ⟨‖W‖-1,?_,?_⟩
    · apply (Matched.excessCost _ b g f t hb (by linarith) hg₀ hg small wh (by linarith)
        (by linarith only [we])).trans
      apply mul_le_mul_of_nonneg_left _ hb
      have hc := mul_le_mul_of_nonneg_left
        (min_le_right (25*b/24 + 3*⟪A.u x,A.u y⟫/2) (3*b/2)) ht
      linarith only [eq,hc,mul_le_mul_of_nonneg_right small hb]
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

/-- Return to the original order before taking either expectation. -/
theorem sample (E : Exact A)
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → cone x → F (t • x) = t * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, cone x → |F x| ≤ 4/3*δ*‖x‖)
    (hx : cone x) (hy : cone y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) :
    |F x-F y-(A.q x-A.q y)*F A.Q| ≤
      2*δ*(1.1512 + 15.65*((1-A.p x)+(1-A.p y)) - 21.943*⟪A.u x,A.u y⟫ -
        0.033075*(A.q x + A.q y) +
        0.053425*(A.q x + A.q y - 2*A.q x*A.q y)) := by
  wlog order : 1-A.q x ≤ 1-A.q y generalizing x y
  · have h := this hy hx ny nx (le_of_not_ge order)
    rw [← abs_neg,show -(F x-F y-(A.q x-A.q y)*F A.Q) =
      F y-F x-(A.q y-A.q x)*F A.Q by ring, real_inner_comm (A.u y) (A.u x)]
    linarith only [h]
  let a := 1-A.p x
  let b := 1-A.p y
  let g := 1-A.q x
  let f := 1-A.q y
  let c := ⟪A.u x,A.u y⟫
  let d := 25*b/24 + 3*c/2
  let r := ‖A.u x-A.u y‖^2
  let R := Real.sqrt (r + (d/2)^2)
  obtain ⟨ha,hg,_,_,vx⟩ := leaf E hx nx
  obtain ⟨hb,_,hbf,_,vy⟩ := leaf E hy ny
  have hn : 0 ≤ r := sq_nonneg _
  have hR : R^2 = r + (d/2)^2 := Real.sq_sqrt (by positivity)
  obtain ⟨t,ht,hu,hz,he⟩ := step r d b hn
  obtain ⟨H,hH,h⟩ := localCost E hd hom defect size hx hy nx ny
    (a := a) (b := b) (g := g) (f := f)
    (by unfold a; ring) (by unfold b; ring) (by unfold g; ring) (by unfold f; ring)
    order ht he hz
  obtain ⟨hr,hc⟩ := drift _ _ _ _ vx vy
  have cost := affineCost a b g f R H r c ha hb hg order
    (by unfold f; linarith only [hb,hbf]) hR hH hr hc hn
  rw [show f-g = A.q x-A.q y by unfold f g; ring] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have k : (3+g)*t ≤ (3+g)*(R+d/2) :=
    mul_le_mul_of_nonneg_left hu (by unfold g; linarith only [hg])
  simp only [d,a,b,g,f,c,sub_sub_cancel] at cost k ⊢
  linarith only [cost,k]

end ConeStability.Two.Pairing
