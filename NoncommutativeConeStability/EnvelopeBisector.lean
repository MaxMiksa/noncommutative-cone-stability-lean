import NoncommutativeConeStability.MatchedPair

noncomputable section
namespace ConeStability.Two.Envelope
open FiveRays.Bloch AxisModel
open scoped RealInnerProductSpace

/-- All nonnegative multiples of pure projections, including zero. -/
def Ray (x : Hermitian) : Prop := ‖vec x‖ = time x

theorem Ray.pos {x} (hx : Ray x) : cone x := by
  unfold Ray at hx
  rw [vec_norm] at hx
  exact hx.le

theorem Ray.norm {x} (hx : Ray x) : ‖x‖ = trace x := by
  rw [positive_norm hx.pos,← vec_norm,show ‖vec x‖ = time x from hx,tr_eq]
  ring

theorem Ray.smul {x} (hx : Ray x) {t : ℝ} (ht : 0 ≤ t) : Ray (t • x) := by
  unfold Ray
  rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg ht,smul_eq_mul,
    show ‖vec x‖ = time x from hx]

variable {x y : Hermitian} {F : Hermitian → ℝ} {δ K : ℝ}

/-- A common merge with both corrections on the boundary. -/
private theorem joinCost
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, Ray x → |F x| ≤ K*δ*‖x‖)
    (hx : cone x) (hy : cone y) (tx : time x = 1/2) (ty : time y = 1/2)
    (N : V) (L : ℝ)
    (left : ‖vec y-vec x-N‖ = L) (right : ‖vec x-vec y-N‖ = L) :
    |F x-F y| ≤ 2*δ*((1+‖vec x+vec y-N‖)/2+(K+1/2)*L) := by
  let W := assemble ((1+L)/2) ((1/2:ℝ) • (vec x+vec y-N))
  have tw : time W = (1+L)/2 := time_assemble _ _
  have vw : vec W = (1/2:ℝ) • (vec x+vec y-N) := vec_assemble _ _
  have px : Ray (W-x) := by
    unfold Ray
    rw [map_sub,map_sub,tw,vw,tx,
      show (1/2:ℝ) • (vec x+vec y-N)-vec x = (1/2:ℝ) • (vec y-vec x-N) by module,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),left]
    ring
  have py : Ray (W-y) := by
    unfold Ray
    rw [map_sub,map_sub,tw,vw,ty,
      show (1/2:ℝ) • (vec x+vec y-N)-vec y = (1/2:ℝ) • (vec x-vec y-N) by module,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),right]
    ring
  have pw : cone W := by simpa using cone_add hx px.pos
  have nw : ‖W‖ = (1+L)/2 + ‖vec x+vec y-N‖/2 := by
    rw [positive_norm pw,tw,← vec_norm,vw,norm_smul,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  have dx := defect _ _ hx px.pos
  have dy := defect _ _ hy py.pos
  rw [add_sub_cancel,nw,abs_le] at dx dy
  have sx := size _ px
  have sy := size _ py
  rw [px.norm,tr_eq,map_sub,tw,tx,abs_le] at sx
  rw [py.norm,tr_eq,map_sub,tw,ty,abs_le] at sy
  rw [abs_le]
  constructor <;> linarith only [dx,dy,sx,sy]

private theorem tilted (X Y : V) (nx : ‖X‖ = 1/2) (ny : ‖Y‖ = 1/2)
    (short : ‖X-Y‖ ≤ 0.9) :
    ∃ N : V, ∃ L : ℝ, ‖Y-X-N‖ = L ∧ ‖X-Y-N‖ = L ∧
      ‖X+Y-N‖ ≤ 1-‖X-Y‖^2/2-0.287*‖X-Y‖ ∧ L ≤ 1.04038*‖X-Y‖ := by
  let d := ‖X-Y‖
  let b := ‖X+Y‖
  have hd : 0 ≤ d := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have eq : b^2+d^2 = 1 := by
    unfold b d
    rw [norm_add_sq_real,norm_sub_sq_real,nx,ny]
    ring
  have pos : 0.287*d < b := by
    change d ≤ 0.9 at short
    nlinarith only [eq,hd,hb,short,mul_self_le_mul_self hd short]
  have bp : 0 < b := lt_of_le_of_lt (by positivity) pos
  let k := 0.287*d/b
  let N := k • (X+Y)
  have kp : 0 ≤ k := by unfold k; positivity
  have ke : k*b = 0.287*d := div_mul_cancel₀ _ bp.ne'
  have kn : k ≤ 1 := (div_le_one bp).mpr pos.le
  have nn : ‖N‖ = 0.287*d := by
    unfold N
    rw [norm_smul,Real.norm_of_nonneg kp]
    exact ke
  have ortho : ⟪X-Y,N⟫ = 0 := by
    unfold N
    rw [real_inner_smul_right,inner_sub_left,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm Y X,nx,ny]
    ring
  have rev : ⟪Y-X,N⟫ = 0 := by rw [← neg_sub,inner_neg_left,ortho,neg_zero]
  have sn : ‖X-Y-N‖^2 = d^2+(0.287*d)^2 := by
    rw [norm_sub_sq_real,ortho,nn]
    unfold d
    ring
  refine ⟨N,‖X-Y-N‖,?_,rfl,?_,?_⟩
  · apply le_antisymm
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [sn,norm_sub_sq_real (Y-X) N,rev,nn,norm_sub_rev Y X]
      unfold d
      linarith
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [sn,norm_sub_sq_real (Y-X) N,rev,nn,norm_sub_rev Y X]
      unfold d
      linarith
  · rw [show X+Y-N = (1-k) • (X+Y) by unfold N; module,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr kn)]
    change (1-k)*b ≤ 1-d^2/2-0.287*d
    linarith only [eq,ke,sq_nonneg (b-1)]
  · change ‖X-Y-N‖ ≤ 1.04038*d
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sn,sq_nonneg d]

/-- The affine support is expressed in the squared chord, so averaging only
requires the first moment of each of the two independent samples. -/
theorem purePair (A : ℝ)
    (hd : 0 ≤ δ)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, Ray x → |F x| ≤ K*δ*‖x‖)
    (hk : 0 ≤ K) (far : K ≤ A+4.5*0.9^2)
    (cert : ((K+1/2)*1.04038-0.1435)^2 ≤ 19*(A-1))
    (hx : Ray x) (hy : Ray y) (xx : trace x = 1) (yy : trace y = 1) :
    |F x-F y| ≤ 2*δ*(A+4.5*((‖x‖+‖y‖-1)/2-2*⟪vec x,vec y⟫)) := by
  have tx : time x = 1/2 := by rw [tr_eq] at xx; linarith
  have ty : time y = 1/2 := by rw [tr_eq] at yy; linarith
  have nx : ‖vec x‖ = 1/2 := Eq.trans hx tx
  have ny : ‖vec y‖ = 1/2 := Eq.trans hy ty
  have chord : (‖x‖+‖y‖-1)/2-2*⟪vec x,vec y⟫ = ‖vec x-vec y‖^2 := by
    rw [hx.norm,hy.norm,xx,yy,norm_sub_sq_real,nx,ny]
    ring
  rw [chord]
  rcases le_total ‖vec x-vec y‖ 0.9 with short|long
  · obtain ⟨N,L,left,right,hN,hL⟩ := tilted _ _ nx ny short
    apply (joinCost defect size hx.pos hy.pos tx ty N L left right).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hN,mul_le_mul_of_nonneg_left hL (show 0 ≤ K+1/2 by linarith),cert,
      sq_nonneg (9.5*‖vec x-vec y‖-((K+1/2)*1.04038-0.1435))]
  · have h := size _ hx
    have k := size _ hy
    rw [hx.norm,xx] at h
    rw [hy.norm,yy] at k
    have v : K ≤ A+4.5*‖vec x-vec y‖^2 := by
      linarith only [far,mul_self_le_mul_self (by norm_num) long]
    linarith only [abs_sub (F x) (F y),h,k,mul_le_mul_of_nonneg_left v hd]

theorem mixedPair
    (hd : 0 ≤ δ)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, Ray x → |F x| ≤ 1.3132*δ*‖x‖)
    (hx : cone x) (hy : cone y) (xx : trace x = 1) (yy : trace y = 1) :
    |F x-F y| ≤ 2*δ*(1.16+4.9*((‖x‖+‖y‖-1)/2-2*⟪vec x,vec y⟫)) := by
  have tx : time x = 1/2 := by rw [tr_eq] at xx; linarith
  have ty : time y = 1/2 := by rw [tr_eq] at yy; linarith
  have nx : ‖vec x‖ ≤ 1/2 := by rw [vec_norm,← tx]; exact hx
  have ny : ‖vec y‖ ≤ 1/2 := by rw [vec_norm,← ty]; exact hy
  have h := joinCost defect size hx hy tx ty 0 ‖vec x-vec y‖
    (by rw [sub_zero,norm_sub_rev]) (by rw [sub_zero])
  rw [sub_zero] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sx := mul_le_mul_of_nonneg_left nx (norm_nonneg (vec x))
  have sy := mul_le_mul_of_nonneg_left ny (norm_nonneg (vec y))
  have bound : ‖vec x+vec y‖^2+‖vec x-vec y‖^2 ≤ 1 := by
    rw [norm_add_sq_real,norm_sub_sq_real]
    linarith only [mul_self_le_mul_self (norm_nonneg _) nx,mul_self_le_mul_self (norm_nonneg _) ny]
  have chord : ‖vec x-vec y‖^2 ≤ (‖x‖+‖y‖-1)/2-2*⟪vec x,vec y⟫ := by
    rw [positive_norm hx,positive_norm hy,← vec_norm,← vec_norm,tx,ty,norm_sub_sq_real]
    linarith only [sx,sy]
  linarith only [bound,chord,sq_nonneg (‖vec x+vec y‖-1),
    sq_nonneg (10.3*‖vec x-vec y‖-1.8132)]

end ConeStability.Two.Envelope
