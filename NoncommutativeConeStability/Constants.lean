import NoncommutativeConeStability.Base
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace ConeStability
def gap (r : ℝ) := 1 - 2 * Real.sqrt (r-1) / r
def radius (r : ℝ) := 4 / gap r
def scale (r : ℝ) := 1 + radius r

theorem radiusSixteen : 0 < gap 16 ∧ radius 16 < 7.7537851 := by
  have hs : Real.sqrt 15 < 3.87298335 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)]
  have h : 0.515877081 < gap 16 := by
    unfold gap
    norm_num
    linarith
  have hp : 0 < gap 16 := by linarith
  exact ⟨hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

theorem radiusThirtyTwo : 0 < gap 32 ∧ radius 32 < 6.134831 := by
  have hs : Real.sqrt 31 < 5.56776437 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 31)]
  have h : 0.65201472 < gap 32 := by
    unfold gap
    norm_num
    linarith
  have hp : 0 < gap 32 := by linarith
  exact ⟨hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

theorem realConstant : 5 * radius 32 < 30.675 := by linarith [radiusThirtyTwo.2]
theorem coneConstant : 1 + 30 / gap 16 < 59.154 := by
  have h := radiusSixteen.2
  unfold radius at h
  rw [div_eq_mul_inv] at h ⊢
  linarith

theorem signedConstant : 15 * scale 16 + 1 < 132.307 := by
  unfold scale
  linarith [radiusSixteen.2]

theorem stateConstant : 17 * scale 16 + 5 < 153.815 := by
  unfold scale
  linarith [radiusSixteen.2]

theorem indirectConstant : 4 + 8 * (1 + 30 / gap 16) < 477.228 := by
  have h := radiusSixteen.2
  unfold radius at h
  rw [div_eq_mul_inv] at h ⊢
  linarith

theorem comparison :
    1451172 * (15 * scale 16 + 1) < 192000002 ∧
    2496516 * (17 * scale 16 + 5) < 384000006 := by
  unfold scale
  constructor <;> linarith [radiusSixteen.2]

theorem smallDimensions :
    (1:ℝ)/2 < 41/40 ∧ (1:ℝ) < 41/40 ∧ (20009:ℝ)/15027 < 80002/60003 ∧
    4 + 8 * ((12:ℝ)/5) = 116/5 ∧ 4 + 8 * ((219:ℝ)/70) = 1016/35 := by
  norm_num

theorem outerRegion {a b p q s : ℝ} (ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hz : 9/2500 ≤ a+b-2) (hp : p+q+s ≤ b+1) :
    (2 + min p (min q s)) / (a+b) ≤ 20009/15027 := by
  apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
  linarith [min_le_left p (min q s), min_le_right p (min q s),
    min_le_left q s, min_le_right q s]

theorem innerRegion {M z : ℝ} (hM : 1 ≤ M) (h : M ≤ 1+z)
    (hz : z ≤ 9/2500) :
    M + Real.sqrt (2*M*z) + 2*z + 8/3*(Real.sqrt (M*z)+7*z) ≤ 661647/500000 ∧
    (661647:ℝ)/500000 < 1.324 ∧ (1.324:ℝ) < 20009/15027 := by
  have hp : 0 ≤ M*z := mul_nonneg (by linarith) (by linarith)
  have hu : M*z ≤ 1.0036*0.0036 := by nlinarith
  have hs : Real.sqrt (M*z) ≤ 0.060108 := by nlinarith [Real.sq_sqrt hp]
  have ht : Real.sqrt (2*M*z) ≤ 0.085006 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*M*z by nlinarith)]
  exact ⟨by linarith, by norm_num, by norm_num⟩

theorem scaling {M h w : ℝ} (hm : 0 < M) (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hs : h+w ≤ M) (hlt : w < M) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ l*(M-w) = h ∧ l*M ≤ h+w*(h+w)/M := by
  have hd := sub_pos.mpr hlt
  let l := h / (M-w)
  have e : l * (M-w) = h := div_mul_cancel₀ h hd.ne'
  have hu : l ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  refine ⟨l, div_nonneg hh hd.le, hu, e, ?_⟩
  have hb : l * M ≤ h+w := by nlinarith
  rw [← sub_le_iff_le_add', le_div_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_left hb hw, congrArg (fun x => x*M) e]

theorem momentProduct {a b : ℝ} (ha : a ≤ 1.768) (hb : b ≤ 1.475) (h : 0 ≤ b) :
    b*(a+b) ≤ 5 := by nlinarith

theorem localization {a b : ℝ} (ha : 1 ≤ a) (_hb : 1 ≤ b) (hz : 1/20 ≤ a+b-2) :
    (2+7*a/5+7*b/5)/(a+b) ≤ 12/5-1/41 ∧
    (2+13*a/7+12*b/5)/(a+b) ≤ 219/70-51/(70*41) := by
  constructor <;> apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr <;> linarith

end ConeStability
