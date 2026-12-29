import NoncommutativeConeStability.Axis
import NoncommutativeConeStability.Constants
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

noncomputable section
open scoped RealInnerProductSpace
namespace ConeStability.Two
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C : X → Prop} {S : X}
local notation "M" => (1.0036:ℝ)

theorem errorBudget {α β d g w b c : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hd : 0 ≤ d) (hu : d ≤ M)
    (hm : d ≤ 0.0036+α+β) (_hw : 0 ≤ w) (ht : w^2 ≤ 3*(0.0036^2+M*α))
    (hv : b^2 ≤ M*β) (hg : g^2 ≤ M*(α+β)-2*c) :
    2*M+2*b+16/3*(d+g+w*((d+g)+w)/M) ≤ 2.266+102*(α+β)-100*c := by
  have l : d^2 ≤ M*d := by nlinarith
  have p : w*(d+g+w) ≤ d^2+g^2+1.5*w^2 := by
    nlinarith only [sq_nonneg (w-(d+g)),sq_nonneg (d-g)]
  have q : 2*b ≤ 0.06+17*b^2 := by nlinarith [sq_nonneg (b-0.06)]
  have r : g ≤ 0.03+8.375*g^2 := by nlinarith [sq_nonneg (g-0.06)]
  have s : g^2 ≤ M*g^2 := by nlinarith
  have v : w*(d+g+w)/M ≤ d+g^2+4.5*(0.0036^2+α) := by
    apply (div_le_iff₀ (by norm_num : 0 < M)).mpr
    linarith only [p,l,s,ht]
  linarith only [q,r,ha,hb,hm,hv,hg,v]

theorem Axis.budget (A : Axis C S) {x y : X} (hx : C x) (hy : C y)
    (a : 1 ≤ ‖x‖) (b : 1 ≤ ‖y‖) (a' : ‖x‖ ≤ M) (b' : ‖y‖ ≤ M) :
    let h := |A.p x-A.p y|+‖A.u x-A.u y‖
    let w := M-A.p x+‖A.u x‖
    2*M+2*‖A.u y‖+16/3*(h+w*(h+w)/M) ≤
      2.266+102*((‖x‖-A.p x)+(‖y‖-A.p y))-100*⟪A.u x,A.u y⟫ := by
  obtain ⟨px,px',_⟩ := A.bounds _ hx
  obtain ⟨py,py',_⟩ := A.bounds _ hy
  have vx : (‖x‖-A.p x)^2+‖A.u x‖^2 ≤ M*(‖x‖-A.p x) :=
    (A.variance x hx).trans (mul_le_mul_of_nonneg_right a' (sub_nonneg.mpr px'))
  have vy : ‖A.u y‖^2 ≤ M*(‖y‖-A.p y) := by
    have l := (A.variance y hy).trans (mul_le_mul_of_nonneg_right b' (sub_nonneg.mpr py'))
    linarith [sq_nonneg (‖y‖-A.p y)]
  apply errorBudget (sub_nonneg.mpr px') (sub_nonneg.mpr py') (abs_nonneg _)
  · apply abs_le.mpr; constructor <;> linarith
  · apply abs_le.mpr; constructor <;> linarith
  · linarith [norm_nonneg (A.u x)]
  · have e : (M-‖x‖)^2 ≤ 0.0036^2 := by nlinarith
    nlinarith only [vx,e,sq_nonneg ((M-‖x‖)-(‖x‖-A.p x)),
      sq_nonneg ((M-‖x‖)-‖A.u x‖),sq_nonneg ((‖x‖-A.p x)-‖A.u x‖)]
  · exact vy
  · rw [norm_sub_sq_real]
    linarith [sq_nonneg (‖x‖-A.p x)]

theorem Axis.repair (A : Axis C S)
    (sm : ∀ (t : ℝ) x, 0 ≤ t → C x → C (t • x))
    (add : ∀ x y, C x → C y → C (x+y))
    {x y : X} (hx : C x) (hy : C y) (a' : ‖x‖ ≤ M) (b' : ‖y‖ ≤ M)
    (ord : A.q y ≤ A.q x) {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1)
    (eq : l*(M-(M-A.p x+‖A.u x‖)) = |A.p x-A.p y|+‖A.u x-A.u y‖) :
    ∃ D : X, C D ∧ ‖D‖ ≤ 2*l*M ∧
    ∃ q : ℝ, 0 ≤ q ∧ 0 ≤ q-(A.q x-A.q y) ∧ q-(A.q x-A.q y) ≤ l*M ∧
      y + q • A.Q = (1-l) • x + D ∧ ‖y + q • A.Q‖ ≤ M+‖A.u y‖ := by
  obtain ⟨_,px,qx,qx'⟩ := A.bounds _ hx
  obtain ⟨_,py,_,_⟩ := A.bounds _ hy
  let q := A.q x-A.q y+l*(M-A.q x)
  have hq : 0 ≤ q := by unfold q; nlinarith
  let W := y + q • A.Q
  let D := W - (1-l) • x
  have hpw : A.p W = A.p y := by simp [W,A.pQ]
  have hqw : A.q W = A.q x+l*(M-A.q x) := by simp [W,A.qQ,q]; ring
  have huw : A.u W = A.u y := by simp [W,A.uQ]
  have hp : A.p D = l*A.p x - (A.p x-A.p y) := by
    rw [show D = W - (1-l) • x from rfl,map_sub,hpw,map_smul,smul_eq_mul]; ring
  have hq' : A.q D = l*M := by
    rw [show D = W - (1-l) • x from rfl,map_sub,hqw,map_smul,smul_eq_mul]; ring
  have hdu : ‖A.u D‖ ≤ l*‖A.u x‖+‖A.u x-A.u y‖ := by
    have eu : A.u D = l • A.u x - (A.u x - A.u y) := by
      unfold D
      rw [map_sub,huw,map_smul,sub_smul,one_smul]
      abel
    rw [eu]
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl] using
      norm_sub_le (l • A.u x) (A.u x-A.u y)
  have le := mul_le_mul_of_nonneg_left (px.trans a') hl
  have ne := abs_nonneg (A.p x-A.p y)
  have lo := le_abs_self (A.p x-A.p y)
  have hi := neg_le_abs (A.p x-A.p y)
  have hD := A.inside D (by linarith) (by linarith)
  refine ⟨D,hD,(A.norm _ hD).trans ?_,q,hq,?_,?_,by unfold D W; abel,?_⟩
  · rw [← le_sub_iff_add_le]
    apply max_le <;> linarith
  · unfold q; nlinarith
  · unfold q; nlinarith
  · apply (A.norm W (add _ _ hy (sm _ _ hq A.proj))).trans
    rw [huw]
    exact add_le_add (max_le (by linarith) (by nlinarith)) le_rfl

set_option maxHeartbeats 800000 in
theorem Axis.ordered (A : Axis C S)
    (sm : ∀ (t : ℝ) x, 0 ≤ t → C x → C (t • x))
    (add : ∀ x y, C x → C y → C (x+y))
    {F : X → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → C x → F (t • x) = t * F x)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, C x → |F x| ≤ 4/3*δ*‖x‖)
    {x y : X} (hx : C x) (hy : C y)
    (a : 1 ≤ ‖x‖) (b : 1 ≤ ‖y‖) (a' : ‖x‖ ≤ M) (b' : ‖y‖ ≤ M)
    (ord : A.q y ≤ A.q x) :
    |F x - F y - (A.q x - A.q y)*F A.Q| ≤
      δ*(2.266+102*((‖x‖-A.p x)+(‖y‖-A.p y))-100*⟪A.u x,A.u y⟫) := by
  let h := |A.p x-A.p y|+‖A.u x-A.u y‖
  let w := M-A.p x+‖A.u x‖
  have hh : 0 ≤ h := add_nonneg (abs_nonneg _) (norm_nonneg _)
  have hw : 0 ≤ w := add_nonneg (sub_nonneg.mpr ((A.bounds _ hx).2.1.trans a')) (norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (A.budget hx hy a b a' b') hd)
  change _ ≤ δ * (2*M+2*‖A.u y‖+16/3*(h+w*(h+w)/M))
  have qsize := (size _ A.proj).trans (mul_le_mul_of_nonneg_left A.size (by linarith))
  by_cases small : h+w < M
  · obtain ⟨l,hl,hu,eq,lb⟩ := scaling (by norm_num : 0 < M) hh hw small.le ((le_add_of_nonneg_left hh).trans_lt small)
    obtain ⟨D,hD,bD,q,hq,hlq,huq,ew,bw⟩ := A.repair sm add hx hy a' b' ord hl hu eq
    have m := defect y _ hy (sm _ _ hq A.proj)
    have n := defect _ _ (sm _ _ (sub_nonneg.mpr hu) hx) hD
    rw [hom _ _ hq A.proj] at m
    rw [← ew,hom _ _ (sub_nonneg.mpr hu) hx] at n
    have l1 := (size _ hx).trans (mul_le_mul_of_nonneg_left a' (by linarith))
    have l2 := (size _ hD).trans (mul_le_mul_of_nonneg_left bD (by linarith))
    have l3 := mul_le_mul_of_nonneg_left (abs_le.mp l1).1 hl
    have l4 := mul_le_mul_of_nonneg_left (abs_le.mp l1).2 hl
    have l5 := mul_le_mul_of_nonneg_left (abs_le.mp qsize).1 hlq
    have l6 := mul_le_mul_of_nonneg_left (abs_le.mp qsize).2 hlq
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp m,abs_le.mp n,abs_le.mp l2,l3,l4,l5,l6,
      mul_le_mul_of_nonneg_left huq hd,mul_le_mul_of_nonneg_left bw hd,
      mul_le_mul_of_nonneg_left lb hd]
  · have lower : M ≤ h + w*(h+w)/M := by
      have e : w ≤ w*(h+w)/M :=
        (le_div_iff₀ (by norm_num : 0 < M)).mpr (mul_le_mul_of_nonneg_left (le_of_not_gt small) hw)
      linarith
    have mx := (size _ hx).trans (mul_le_mul_of_nonneg_left a' (by linarith))
    have my := (size _ hy).trans (mul_le_mul_of_nonneg_left b' (by linarith))
    have tq : A.q x-A.q y ≤ M := by
      linarith [(A.bounds _ hx).2.2.2,(A.bounds _ hy).2.2.1]
    have mq := mul_le_mul_of_nonneg_left (abs_le.mp qsize).1 (sub_nonneg.mpr ord)
    have nq := mul_le_mul_of_nonneg_left (abs_le.mp qsize).2 (sub_nonneg.mpr ord)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp mx,abs_le.mp my,mq,nq,hd,
      mul_le_mul_of_nonneg_left lower hd,mul_le_mul_of_nonneg_left tq hd,
      mul_nonneg hd (norm_nonneg (A.u y))]

theorem Axis.sample (A : Axis C S)
    (sm : ∀ (t : ℝ) x, 0 ≤ t → C x → C (t • x))
    (add : ∀ x y, C x → C y → C (x+y))
    {F : X → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → C x → F (t • x) = t * F x)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (size : ∀ x, C x → |F x| ≤ 4/3*δ*‖x‖)
    {x y : X} (hx : C x) (hy : C y)
    (a : 1 ≤ ‖x‖) (b : 1 ≤ ‖y‖) (a' : ‖x‖ ≤ M) (b' : ‖y‖ ≤ M) :
    |F x - F y - (A.q x - A.q y)*F A.Q| ≤
      δ*(2.266+102*((‖x‖-A.p x)+(‖y‖-A.p y))-100*⟪A.u x,A.u y⟫) := by
  rcases le_total (A.q y) (A.q x) with o|o
  · exact A.ordered sm add hd hom defect size hx hy a b a' b' o
  have h := A.ordered sm add hd hom defect size hy hx b a b' a' o
  rw [real_inner_comm,add_comm (‖y‖-A.p y)] at h
  rw [show F x - F y - (A.q x - A.q y)*F A.Q =
    -(F y - F x - (A.q y - A.q x)*F A.Q) by ring,abs_neg]
  exact h

end ConeStability.Two
