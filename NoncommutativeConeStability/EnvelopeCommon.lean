import NoncommutativeConeStability.MatchedPair
import NoncommutativeConeStability.EnvelopeSpectral

noncomputable section
namespace ConeStability.Two.Envelope
open Matched FiveRays.Bloch AxisModel
open scoped RealInnerProductSpace

private theorem diagonalCost (x y : V) (a b : ℝ)
    (hx : ‖x‖^2 ≤ a) (hy : ‖y‖^2 ≤ b) :
    7/6*|a-b| ≤ (1+61/72)*(a+b)+7/4*⟪x,y⟫ := by
  have h := sq_nonneg ‖x + (2:ℝ) • y‖
  have k := sq_nonneg ‖(2:ℝ) • x + y‖
  rw [norm_add_sq_real,norm_smul,real_inner_smul_right,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [norm_add_sq_real,norm_smul,real_inner_smul_left,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at k
  rw [abs_eq_max_neg]
  cases max_choice (a-b) (-(a-b)) with
  | inl e => rw [e]; linarith only [h,hx,hy,sq_nonneg ‖x‖,sq_nonneg ‖y‖]
  | inr e => rw [e]; linarith only [k,hx,hy,sq_nonneg ‖x‖,sq_nonneg ‖y‖]

variable {S x y : Hermitian} {A : Axis cone S} {F : Hermitian → ℝ} {δ : ℝ}

set_option maxHeartbeats 600000 in
/-- A diagonal majorant of both signed differences supplies a common
upper bound directly, with no choice of spectral projections. -/
theorem common (E : Exact A)
    (hd : 0 ≤ δ)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, cone x → |F x| ≤ 4/3*δ*‖x‖)
    (hx : cone x) (hy : cone y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
    {a b g f : ℝ}
    (pa : A.p x = 1-a) (pb : A.p y = 1-b)
    (qg : A.q x = 1-g) (qf : A.q y = 1-f)
    (hg : g ≤ f) (large : 0.96 ≤ g) :
    |F x-F y-(f-g)*F A.Q| ≤
      2*δ*(1.146+(13+61/72)*(a+b)-22.25*⟪A.u x,A.u y⟫+0.022*(f-g)) := by
  have lx := leaf E hx nx
  have ly := leaf E hy ny
  simp only [pa,pb,qg,qf,sub_sub_cancel] at lx ly
  obtain ⟨_,_,_,_,vx⟩ := lx
  obtain ⟨hb,_,hbf,_,vy⟩ := ly
  let r := ‖A.u x-A.u y‖
  let d := |a-b|
  let Z := (r+d) • S + (r+(f-g)-(r+d)*A.q S) • A.Q
  have zp : A.p Z = r+d := by simp [Z,A.top,A.pQ]
  have zq : A.q Z = r+(f-g) := by
    simp only [Z,map_add,map_smul,smul_eq_mul,A.qQ]
    ring
  have zu : A.u Z = 0 := by simp [Z,A.diag,A.uQ]
  have hr : 0 ≤ r := norm_nonneg _
  have hp : 0 ≤ d := abs_nonneg _
  have zd : cone Z := A.inside Z (by rw [zu,norm_zero,zp]; positivity)
    (by rw [zu,norm_zero,zq]; linarith)
  have zn := A.norm Z zd
  rw [zp,zq,zu,norm_zero,add_zero] at zn
  have zn' : ‖Z‖ ≤ r+d+(f-g) := zn.trans (max_le (by linarith) (by linarith))
  let W := (1/2:ℝ) • (x+y+Z)
  have wn : ‖W‖ ≤ 1+(r+d+(f-g))/2 := by
    unfold W
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [zn',norm_add_le x y,norm_add_le (x+y) Z,nx,ny]
  have wp : A.p W = (1-a+(1-b)+(r+d))/2 := by
    simp only [W,map_smul,map_add,smul_eq_mul,pa,pb,zp]
    ring
  have wq : A.q W = (1-g+(1-f)+(r+(f-g)))/2 := by
    simp only [W,map_smul,map_add,smul_eq_mul,qg,qf,zq]
    ring
  have wu : A.u W = (1/2:ℝ) • (A.u x+A.u y) := by
    simp only [W,map_smul,map_add,zu,add_zero]
  have d₁ : a-b ≤ d := le_abs_self _
  have d₂ : -(a-b) ≤ d := neg_le_abs _
  have dx : cone (W-x) := by
    have h : ‖A.u (W-x)‖ = r/2 := by
      rw [map_sub,wu,show (1/2:ℝ) • (A.u x+A.u y)-A.u x =
        (1/2:ℝ) • (A.u y-A.u x) by module,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ)<1/2),norm_sub_rev]
      unfold r
      ring
    apply A.inside
    · rw [h,map_sub,wp,pa]; linarith
    · rw [h,map_sub,wq,qg]; linarith
  have dy : cone (W-y) := by
    have h : ‖A.u (W-y)‖ = r/2 := by
      rw [map_sub,wu,show (1/2:ℝ) • (A.u x+A.u y)-A.u y =
        (1/2:ℝ) • (A.u x-A.u y) by module,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      unfold r
      ring
    apply A.inside
    · rw [h,map_sub,wp,pb]; linarith
    · rw [h,map_sub,wq,qf]; linarith
  have trace : ‖W-x‖+‖W-y‖ ≤ 2*r+d+(f-g) := by
    have h := add_le_add (E.trace_le _ dx) (E.trace_le _ dy)
    simp only [map_sub,wp,wq,pa,pb,qg,qf] at h
    linarith only [h]
  have cost : ‖W‖+2/3*(‖W-x‖+‖W-y‖+(f-g)) ≤
      1.146+(13+61/72)*(a+b)-22.25*⟪A.u x,A.u y⟫+0.022*(f-g) := by
    have diag := diagonalCost (A.u x) (A.u y) a b (by linarith [sq_nonneg a])
      (by linarith [sq_nonneg b])
    have sq : r^2 ≤ a+b-2*⟪A.u x,A.u y⟫ := by
      unfold r
      rw [norm_sub_sq_real]
      linarith only [vx,vy,sq_nonneg a,sq_nonneg b]
    change 7/6*d ≤ _ at diag
    linarith only [diag,sq,wn,trace,hbf,hb,large,hg,sq_nonneg (r-11/144)]
  have h := defect _ _ hx dx
  have k := defect _ _ hy dy
  rw [add_sub_cancel,abs_le] at h k
  have q := mul_le_mul_of_nonneg_left ((size _ A.proj).trans
    (mul_le_mul_of_nonneg_left A.size (by positivity : 0 ≤ 4/3*δ))) (sub_nonneg.mpr hg)
  rw [← abs_of_nonneg (sub_nonneg.mpr hg),← abs_mul,abs_le,abs_of_nonneg (sub_nonneg.mpr hg)] at q
  rw [abs_le]
  constructor <;> linarith only [h,k,q,abs_le.mp (size _ dx),abs_le.mp (size _ dy),
    mul_le_mul_of_nonneg_left cost hd]

end ConeStability.Two.Envelope
