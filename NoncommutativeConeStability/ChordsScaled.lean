import NoncommutativeConeStability.ChordsDefect
import NoncommutativeConeStability.ChordsLimit

noncomputable section
namespace ConeStability.FiveRays.Bloch.Chords
open scoped Matrix.L2OpNorm ComplexOrder Matrix
set_option maxHeartbeats 1000000

/-- The internal values are doubled to keep the two clipping intervals free
of denominators. This map is in the original operator norm convention. -/
def extension (h : ℝ) (x : H) := F h true x / 2

variable {h : ℝ}

theorem onPositive {x} (m : Mark h true x) : extension h x = c := by
  rw [extension,tipValue m.tip,m.tr]; ring

theorem onNegative {x} (m : Mark h false x) : extension h x = -c := by
  have k : F h false x = -F h true x := swap h true m.mem
  rw [tipValue m.tip,m.tr] at k
  unfold extension
  linarith

/-- An error strictly below the contact value would force a linear form
to have opposite strict signs on the two equal positive combinations. -/
theorem distance (d : Small h) (l : H →ₗ[ℝ] ℝ) :
    ∃ x, cone x ∧ ‖x‖ = 1 ∧ c ≤ |extension h x-l x| := by
  by_contra! he
  have a {x} (m : Mark h true x) : 0 < l x := by
    have k := (abs_lt.mp (he x m.mem m.size)).2
    rw [onPositive m] at k
    linarith
  have b' {x} (m : Mark h false x) : l x < 0 := by
    have k := (abs_lt.mp (he x m.mem m.size)).1
    rw [onNegative m] at k
    linarith
  obtain ⟨p,n,u',v',w,sp,mp,hp⟩ := rays d
  have k := congrArg l (balance h)
  simp only [map_add,map_smul,smul_eq_mul] at k
  linarith only [k,mul_pos hp (a p),mul_pos hp (a n),
    mul_neg_of_pos_of_neg sp (b' u'),mul_neg_of_pos_of_neg sp (b' v'),mul_neg_of_pos_of_neg mp (b' w)]

theorem uniform (d : Small h) {x} (hx : cone x) : |extension h x| ≤ c*‖x‖ := by
  have k (i) : F h i x ≤ 2*c*‖x‖ := by
    by_cases n : Tip h i x
    · have eq := n.pure
      unfold R at eq
      rw [tipValue n,show T x = ‖x‖ by linarith]
    have r : T x ≤ 2*‖x‖ := (range hx).2
    linarith only [ordinary d hx n,r,norm_nonneg x,
      mul_le_mul_of_nonneg_right cb.1.le (norm_nonneg x)]
  unfold extension
  exact abs_le.mpr ⟨by linarith only [k (!true),swap h true hx],by linarith only [k true]⟩

theorem witness (d : Small h) :
    (∀ (a : ℝ) x, 0 ≤ a → cone x → extension h (a • x) = a*extension h x) ∧
    (∀ x y, cone x → cone y →
      |extension h (x+y)-extension h x-extension h y| ≤ (1+14*h)*‖x+y‖) ∧
    (∀ x, cone x → |extension h x| ≤ c*‖x‖) ∧
    (∀ l : H →ₗ[ℝ] ℝ, ∃ x, cone x ∧ ‖x‖ = 1 ∧ c ≤ |extension h x-l x|) := by
  refine ⟨?_,fun _ _ => defect d,fun _ => uniform d,distance d⟩
  intro a x ha _
  unfold extension
  rw [homogeneous h true ha]
  ring

open Filter Topology

def scaled (h : ℝ) (x : H) := extension h x / (1+14*h)
def level (h : ℝ) := c / (1+14*h)

theorem level_limit : Tendsto level (𝓝 0) (𝓝 ((5+Real.sqrt 15)/8)) := by
  have k : ContinuousAt level 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by norm_num : (1:ℝ)+14*0 ≠ 0)
  have e : level 0 = c := by simp [level]
  rw [← show c = (5+Real.sqrt 15)/8 from rfl,← e]
  exact k.tendsto

theorem scaled_witness {h : ℝ} (d : Small h) :
    (∀ (a : ℝ) x, 0 ≤ a → cone x → scaled h (a • x) = a*scaled h x) ∧
    (∀ x y, cone x → cone y →
      |scaled h (x+y)-scaled h x-scaled h y| ≤ ‖x+y‖) ∧
    (∀ x, cone x → |scaled h x| ≤ level h*‖x‖) ∧
    (∀ l : H →ₗ[ℝ] ℝ, ∃ x, cone x ∧ ‖x‖ = 1 ∧ level h ≤ |scaled h x-l x|) := by
  obtain ⟨hom,add,bnd,dist⟩ := witness d
  have k : 0 < 1+14*h := by linarith [d.pos]
  refine ⟨?_,?_,?_,?_⟩
  · intro a x ha hx
    rw [scaled,scaled,hom _ _ ha hx,mul_div_assoc]
  · intro x y hx hy
    unfold scaled
    rw [← sub_div,← sub_div,abs_div,abs_of_pos k,div_le_iff₀ k,mul_comm ‖x+y‖]
    exact add _ _ hx hy
  · intro x hx
    rw [scaled,level,abs_div,abs_of_pos k,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (bnd x hx) k.le
  · intro l
    obtain ⟨x,hx,hu,he⟩ := dist ((1+14*h) • l)
    refine ⟨x,hx,hu,?_⟩
    have eq : scaled h x-l x = (extension h x-((1+14*h) • l) x)/(1+14*h) := by
      rw [LinearMap.smul_apply,smul_eq_mul,sub_div,mul_div_cancel_left₀ _ k.ne']
      rfl
    rw [eq,level,abs_div,abs_of_pos k]
    exact div_le_div_of_nonneg_right he k.le

theorem matrix_witness {n : ℕ} (hn : 2 ≤ n) {h} (d : Small h) :
    ∃ G : Square n → ℝ,
    (∀ (a : ℝ) x, 0 ≤ a → psd x → G (a • x) = a*G x) ∧
    (∀ x y, psd x → psd y → |G (x+y)-G x-G y| ≤ ‖x+y‖) ∧
    (∀ x, psd x → |G x| ≤ level h*‖x‖) ∧
    (∀ l : Square n →ₗ[ℝ] ℝ, ∃ x, psd x ∧ ‖x‖ = 1 ∧ level h ≤ |G x-l x|) := by
  obtain ⟨hom,add,bnd,dist⟩ := scaled_witness d
  refine ⟨fun a => scaled h (decode (compress hn a)),?_,?_,?_,?_⟩
  · intro a x ha hx
    simp only [map_smul]
    exact hom _ _ ha (corner_pos hn hx)
  · intro x y hx hy
    have k := corner_bound hn (Matrix.PosSemidef.add hx hy)
    simp only [map_add] at k ⊢
    exact (add _ _ (corner_pos hn hx) (corner_pos hn hy)).trans k
  · intro x hx
    have k : 0 ≤ level h := div_nonneg (by linarith [cb.1]) (by linarith [d.pos])
    exact (bnd _ (corner_pos hn hx)).trans (mul_le_mul_of_nonneg_left (corner_bound hn hx) k)
  · intro l
    obtain ⟨x,hx,hu,he⟩ := dist (l.comp ((expand hn).comp encode))
    refine ⟨expand hn (encode x),expand_pos hn (encode_pos hx),?_,?_⟩
    · rw [expand_norm,encode_norm hx,hu]
    · simp only [retract,decode_encode]
      exact he

end ConeStability.FiveRays.Bloch.Chords
