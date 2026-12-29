import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ConeStability.Retract
open Finset ComplexStarModule

private def ramp (x : ℝ) : ℝ := min 1 (max 0 x)

private def window (i : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (ramp (x-i+1) - ramp (x-i))

private lemma ramp_mono : Monotone ramp := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl h)

private lemma window_sq (i : ℕ) (x : ℝ) :
    window i x * window i x = ramp (x-i+1) - ramp (x-i) :=
  Real.mul_self_sqrt (sub_nonneg.mpr (ramp_mono (by linarith)))

private lemma window_le (i : ℕ) (x : ℝ) : ‖window i x‖ ≤ 1 := by
  have h := window_sq i x
  have a : ramp (x-i+1) ≤ 1 := min_le_left _ _
  have b : 0 ≤ ramp (x-i) := le_min zero_le_one (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ window i x from Real.sqrt_nonneg _)]
  nlinarith

private lemma window_support (i : ℕ) (x : ℝ) (h : window i x ≠ 0) :
    -1 ≤ x-i ∧ x-i ≤ 1 := by
  have d : ramp (x-i+1) ≠ ramp (x-i) := by
    intro e
    exact h (by rw [window,e,sub_self,Real.sqrt_zero])
  constructor
  · by_contra! k
    exact d (by simp only [ramp, max_eq_left (show x-i+1 ≤ 0 by linarith),
      max_eq_left (show x-i ≤ 0 by linarith)])
  · by_contra! k
    exact d (by rw [ramp,ramp,min_eq_left (le_max_of_le_right (by linarith)),
      min_eq_left (le_max_of_le_right k.le)])

private lemma partition (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hn : x ≤ n) :
    ∑ i ∈ range (n+1), window i x * window i x = 1 := by
  let f : ℕ → ℝ := fun i => ramp (x-i+1)
  have e (i : ℕ) : window i x * window i x = f i - f (i+1) := by
    simp only [window_sq,f,Nat.cast_add,Nat.cast_one,show x-(i+1:ℝ)+1 = x-i by ring]
  simp only [e]
  rw [sum_range_sub' f]
  simp only [f, Nat.cast_zero,sub_zero,Nat.cast_add,Nat.cast_one,
    show x-(n+1:ℝ)+1 = x-n by ring]
  unfold ramp
  rw [min_eq_left (le_max_of_le_right (by linarith)),
    max_eq_left (sub_nonpos.mpr hn),min_eq_right zero_le_one,sub_zero]

section
variable {B : Type*} [CStarAlgebra B]

/-- Truncate the shifted coordinate to the support interval. The discarded part
annihilates the window on both sides, so its product through any middle factor
is square-zero. -/
private lemma local_bound (red : ∀ z : B, z*z = 0 → z = 0)
    (a b : B) (ha : IsSelfAdjoint a) (p : ℝ → ℝ) (hp : Continuous p)
    (hn : ∀ x, ‖p x‖ ≤ 1) (t d : ℝ) (hd : 0 ≤ d)
    (hs : ∀ x, p x ≠ 0 → -d ≤ x-t ∧ x-t ≤ d) :
    ‖(a*b-b*a)*cfc p a‖ ≤ 2*d*‖b‖ := by
  let g := fun x : ℝ => min d (max (-d) (x-t))
  have hg : Continuous g := by unfold g; fun_prop
  let P := cfc p a
  let G := cfc g a
  let D := a - algebraMap ℝ B t - G
  have np : ‖P‖ ≤ 1 := norm_cfc_le zero_le_one fun x _ => hn x
  have ng : ‖G‖ ≤ d := by
    apply norm_cfc_le hd
    intro x _
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  let f := fun x : ℝ => x-t-g x
  have hf : Continuous f := by unfold f; fun_prop
  have df : D = cfc f a := by
    unfold D f G
    rw [cfc_sub _ _ _ (by fun_prop) hg.continuousOn,cfc_sub (fun x : ℝ => x) (fun _ => t) a,
      cfc_id' ℝ a ha,cfc_const t a ha]
  have dp : D * P = 0 := by
    rw [df,show P = cfc p a from rfl,← cfc_mul _ _ _ hf.continuousOn hp.continuousOn,
      ← cfc_const_zero ℝ a]
    apply cfc_congr
    intro x _
    by_cases h : p x = 0
    · simp [h]
    obtain ⟨l,u⟩ := hs x h
    simp [f,g,max_eq_right l,min_eq_right u]
  have pd : P * D = 0 := by
    have s : IsSelfAdjoint P := cfc_predicate p a
    have r : IsSelfAdjoint D := df.symm ▸ (show IsSelfAdjoint (cfc f a) from cfc_predicate f a)
    simpa only [star_mul,s.star_eq,r.star_eq,star_zero] using congrArg star dp
  have e : D * b * P = 0 := by
    apply red
    rw [mul_assoc,← mul_assoc P,← mul_assoc P,pd,zero_mul,zero_mul,mul_zero]
  have eq : (a*b-b*a)*P = G*b*P - b*(G*P) := by
    unfold D at e dp
    rw [sub_mul,sub_mul,sub_mul,sub_mul] at e
    rw [sub_mul,sub_mul] at dp
    rw [sub_mul,mul_assoc b, sub_eq_zero.mp (show a*b*P - (algebraMap ℝ B t*b*P+G*b*P) = 0 by
      rw [← sub_sub]; exact e), sub_eq_zero.mp (show a*P - (algebraMap ℝ B t*P+G*P) = 0 by
      rw [← sub_sub]; exact dp),mul_add,← mul_assoc b (algebraMap ℝ B t),Algebra.commutes]
    abel
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  have k (u : B) : ‖u*P‖ ≤ ‖u‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) np)
  have l := (k (G*b)).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ng (norm_nonneg b)))
  have r := (norm_mul_le b (G*P)).trans (mul_le_mul_of_nonneg_left ((k G).trans ng) (norm_nonneg b))
  linarith

variable [Nontrivial B]

/-- Sum the squares of the localized commutators using the partition of unity. -/
private lemma global_bound (red : ∀ z : B, z*z = 0 → z = 0)
    (a b : B) (ha : IsSelfAdjoint a) (n : ℕ) (d : ℝ) (hd : 0 < d)
    (hn : 2*‖a‖ ≤ n*d) :
    ‖a*b-b*a‖^2 ≤ (n+1:ℝ)*(2*d*‖b‖)^2 := by
  let u := fun x : ℝ => (x+‖a‖)/d
  let p := fun i : ℕ => fun x : ℝ => window i (u x)
  have hp (i) : Continuous (p i) := by unfold p window ramp u; fun_prop
  let P := fun i => cfc (p i) a
  have sp (i) : IsSelfAdjoint (P i) := cfc_predicate (p i) a
  let c := a*b-b*a
  have k (i) : ‖c*P i‖ ≤ 2*d*‖b‖ := by
    refine local_bound red a b ha (p i) (hp i) (fun x => window_le i (u x))
      (i*d-‖a‖) d hd.le ?_
    intro x hx
    obtain ⟨l,r⟩ := window_support i (u x) hx
    unfold u at l r
    have hl := (le_div_iff₀ hd).mp (show -1+(i:ℝ) ≤ (x+‖a‖)/d by linarith)
    have hr := (div_le_iff₀ hd).mp (show (x+‖a‖)/d ≤ 1+(i:ℝ) by linarith)
    constructor <;> linarith
  let q := fun i => fun x => p i x * p i x
  have sqp : ∑ i ∈ range (n+1), P i * P i = 1 := by
    have e (i) : P i * P i = cfc (q i) a :=
      (cfc_mul _ _ _ (hp i).continuousOn (hp i).continuousOn).symm
    simp only [e]
    rw [← cfc_sum q a _ (fun i _ => ((hp i).mul (hp i)).continuousOn),
      ← cfc_const_one ℝ a ha]
    apply cfc_congr
    intro x hx
    rw [sum_apply]
    have xx := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs,abs_le] at xx
    exact partition n (u x) (div_nonneg (by linarith) hd.le)
      ((div_le_iff₀ hd).mpr (by linarith))
  have ec : c * star c = ∑ i ∈ range (n+1), (c*P i)*star (c*P i) := by
    calc
      _ = c * (∑ i ∈ range (n+1), P i * P i) * star c := by rw [sqp,mul_one]
      _ = _ := by
        rw [Finset.mul_sum,Finset.sum_mul]
        exact sum_congr rfl fun i _ => by rw [star_mul,(sp i).star_eq]; simp only [mul_assoc]
  change ‖c‖^2 ≤ _
  rw [sq,← CStarRing.norm_self_mul_star,ec]
  have h (i) : ‖c*P i * star (c*P i)‖ ≤ (2*d*‖b‖)^2 := by
    rw [CStarRing.norm_self_mul_star,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (k i) _
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq (by simp))

/-- Dilating the coordinate by n gives quadratic growth on the left and at most
linear growth in the number of windows on the right. -/
private lemma central (red : ∀ z : B, z*z = 0 → z = 0)
    (a b : B) (ha : IsSelfAdjoint a) : a*b = b*a := by
  by_contra h
  let d := 2*‖a‖+1
  let K := (2*d*‖b‖)^2
  let L := ‖a*b-b*a‖^2
  have hl : 0 < L := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
  have hk : 0 ≤ K := sq_nonneg _
  obtain ⟨n,hn⟩ := exists_nat_gt (2*K/L+1)
  have hn1 : 1 < (n:ℝ) := by linarith [div_nonneg (by positivity : 0 ≤ 2*K) hl.le]
  have h1 := (div_lt_iff₀ hl).mp (show 2*K/L < (n:ℝ) by linarith)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hs : IsSelfAdjoint ((n:ℝ) • a) := (IsSelfAdjoint.all _).smul ha
  have r := global_bound red _ b hs n d (by unfold d; positivity) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hn0]
    unfold d
    linarith)
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hn0,
    mul_pow] at r
  change (n:ℝ)^2*L ≤ (n+1:ℝ)*K at r
  nlinarith only [r,mul_lt_mul_of_pos_left h1 hn0,mul_le_mul_of_nonneg_right hn1.le hk]

private lemma commutative (red : ∀ z : B, z*z = 0 → z = 0) (a b : B) : a*b = b*a := by
  have h := central red _ b (ℜ a).property
  have k := central red _ b (ℑ a).property
  calc
    _ = ((ℜ a : B) + Complex.I • (ℑ a : B))*b := by rw [realPart_add_I_smul_imaginaryPart]
    _ = b*((ℜ a : B) + Complex.I • (ℑ a : B)) := by
      rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h,k]
    _ = _ := by rw [realPart_add_I_smul_imaginaryPart]
end

open Unitization

/-- A square-zero element in the unitization has zero scalar coordinate. -/
theorem squareZero {A : Type*} [NonUnitalCStarAlgebra A]
    (nc : ∃ x y : A, x*y ≠ y*x) : ∃ x : A, x*x = 0 ∧ ‖x‖ = 1 := by
  by_contra! none
  have red (x : A) (hx : x*x = 0) : x = 0 := by
    by_contra hn
    exact none (‖x‖⁻¹ • x) (by rw [smul_mul_assoc,mul_smul_comm,hx,smul_zero,smul_zero])
      (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
        (norm_ne_zero_iff.mpr hn)])
  have extred (x : Unitization ℂ A) (hx : x*x = 0) : x = 0 := by
    have h : x.fst = 0 := by
      have t := congrArg Unitization.fst hx
      rw [fst_mul,fst_zero] at t
      exact mul_self_eq_zero.mp t
    have e : (x.snd : Unitization ℂ A) = x := Unitization.ext (by rw [fst_inr,h]) rfl
    have k : x.snd * x.snd = 0 := by
      apply inr_injective (R := ℂ)
      rw [inr_mul,e,hx,inr_zero]
    exact Unitization.ext h (red _ k)
  obtain ⟨x,y,h⟩ := nc
  apply h
  apply inr_injective (R := ℂ)
  rw [inr_mul,inr_mul]
  exact commutative extred _ _

end ConeStability.Retract
