import NoncommutativeConeStability.Base
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

noncomputable section
namespace ConeStability

def RealBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (K : ℝ) : Prop :=
  ∀ (G : X → ℝ) (δ : ℝ), 0 ≤ δ →
    (∀ (t : ℝ) (x : X), G (t • x) = t * G x) →
    (∀ x y, |G (x+y) - G x - G y| ≤ δ * (‖x‖ + ‖y‖)) →
    ∃ l : X →ₗ[ℝ] ℝ, ∀ x, |G x - l x| ≤ K * δ * ‖x‖

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

scoped instance saSpace : NormedSpace ℝ (selfAdjoint A) where
  norm_smul_le t x := norm_smul_le t x.val

def Positive (x : selfAdjoint A) : Prop := 0 ≤ x.val
def up (x : selfAdjoint A) : selfAdjoint A :=
  ⟨x.val⁺, (CFC.posPart_nonneg _).isSelfAdjoint⟩
def down (x : selfAdjoint A) : selfAdjoint A :=
  ⟨x.val⁻, (CFC.negPart_nonneg _).isSelfAdjoint⟩

theorem up_pos (x : selfAdjoint A) : Positive (up x) := CFC.posPart_nonneg _
theorem down_pos (x : selfAdjoint A) : Positive (down x) := CFC.negPart_nonneg _
theorem split (x : selfAdjoint A) : up x - down x = x :=
  Subtype.ext (CFC.posPart_sub_negPart _ x.property)

theorem pos_add {x y : selfAdjoint A} (hx : Positive x) (hy : Positive y) :
    Positive (x+y) := add_nonneg hx hy

theorem norm_left {x y : selfAdjoint A} (hx : Positive x) (hy : Positive y) :
    ‖x‖ ≤ ‖x+y‖ :=
  CStarAlgebra.norm_le_norm_of_nonneg_of_le (a := x.val) (b := x.val + y.val)
    hx (le_add_of_nonneg_right hy)

theorem variation (x : selfAdjoint A) : ‖up x + down x‖ = ‖x‖ := by
  change ‖x.val⁺ + x.val⁻‖ = ‖x.val‖
  have h : IsSelfAdjoint (x.val⁺ + x.val⁻) :=
    (CFC.posPart_nonneg _).isSelfAdjoint.add (CFC.negPart_nonneg _).isSelfAdjoint
  have hs : ‖x.val⁺ + x.val⁻‖ ^ 2 = ‖x.val‖ ^ 2 := by
    rw [sq, sq, ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self,
      h.star_eq, (show IsSelfAdjoint x.val from x.property).star_eq]
    congr 1
    conv_rhs => rw [← CFC.posPart_sub_negPart x.val x.property]
    simp [add_mul, mul_add, sub_mul, mul_sub]
  nlinarith [norm_nonneg x.val, norm_nonneg (x.val⁺ + x.val⁻)]

theorem coneToReal {K : ℝ} (hk : 0 ≤ K) (h : ConeBound (Positive (A := A)) K) :
    RealBound (selfAdjoint A) (4*K+2) := by
  intro G δ hd hom add
  have res : ∀ x y, Positive x → Positive y →
      |G (x+y) - G x - G y| ≤ 2*δ*‖x+y‖ := by
    intro x y hx hy
    have h' := norm_left hy hx
    rw [add_comm y] at h'
    exact (add x y).trans (by nlinarith [norm_left hx hy])
  obtain ⟨l, hl⟩ := h G (2*δ) (by linarith) (fun t x _ _ => hom t x) res
  refine ⟨l, fun x => ?_⟩
  have hn : G (-down x) = -G (down x) := by simpa using hom (-1) (down x)
  have he := add (up x) (-down x)
  rw [← sub_eq_add_neg, split, hn, norm_neg] at he
  have he' := congrArg l (split x)
  rw [map_sub] at he'
  have hp : ‖up x‖ ≤ ‖x‖ := CStarAlgebra.norm_posPart_le x.val
  have hm : ‖down x‖ ≤ ‖x‖ := CStarAlgebra.norm_negPart_le x.val
  have hw := mul_le_mul_of_nonneg_left (add_le_add hp hm)
    (show 0 ≤ δ + K * (2 * δ) by nlinarith)
  have ha := abs_le.mp (hl _ (up_pos x))
  have hb := abs_le.mp (hl _ (down_pos x))
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp he]

theorem commonNorm (x y : selfAdjoint A) :
    ‖up x + up y + down (x+y)‖ ≤ ‖x‖ + ‖y‖ := by
  have h : (2 : ℝ) • (up x + up y + down (x+y)) =
      (up x + down x) + (up y + down y) + (up (x+y) + down (x+y)) := by
    rw [two_smul]
    have e : up x + up y + down (x+y) = down x + down y + up (x+y) := by
      have : up x - down x + (up y - down y) = up (x+y) - down (x+y) := by
        rw [split, split, split]
      exact sub_eq_zero.mp (by
        convert sub_eq_zero.mpr this using 1
        abel)
    conv_lhs => rhs; rw [e]
    abel
  have b := norm_add_le (up x + down x + (up y + down y)) (up (x+y) + down (x+y))
  have a := norm_add_le (up x + down x) (up y + down y)
  rw [← h, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2), variation] at b
  rw [variation, variation] at a
  linarith [norm_add_le x y]

theorem realToCone {K : ℝ} (h : RealBound (selfAdjoint A) K) :
    ConeBound (Positive (A := A)) (4*K) := by
  intro F δ hd hom add
  let G := fun x => F (up x) - F (down x)
  have gh : ∀ (t : ℝ) x, G (t • x) = t * G x := by
    intro t x
    dsimp only [G]
    rcases le_total 0 t with ht|ht
    · rw [show up (t • x) = t • up x from Subtype.ext (CFC.posPart_smul_of_nonneg ht),
        show down (t • x) = t • down x from Subtype.ext (CFC.negPart_smul_of_nonneg ht),
        hom _ _ ht (up_pos x), hom _ _ ht (down_pos x), mul_sub]
    · rw [show up (t • x) = -t • down x from Subtype.ext (CFC.posPart_smul_of_nonpos ht),
        show down (t • x) = -t • up x from Subtype.ext (CFC.negPart_smul_of_nonpos ht),
        hom _ _ (neg_nonneg.mpr ht) (down_pos x), hom _ _ (neg_nonneg.mpr ht) (up_pos x)]
      ring
  have triple : ∀ a b c, Positive a → Positive b → Positive c →
      |F (a+b+c) - F a - F b - F c| ≤ 2*δ*‖a+b+c‖ := by
    intro a b c ha hb hc
    have h1 := abs_le.mp (add a b ha hb)
    have h2 := abs_le.mp (add _ c (pos_add ha hb) hc)
    have h3 := mul_le_mul_of_nonneg_left (norm_left (pos_add ha hb) hc) hd
    apply abs_le.mpr
    constructor <;> linarith
  have gd : ∀ x y, |G (x+y) - G x - G y| ≤ 4*δ*(‖x‖+‖y‖) := by
    intro x y
    have e : up x + up y + down (x+y) = down x + down y + up (x+y) := by
      have : up x - down x + (up y - down y) = up (x+y) - down (x+y) := by
        rw [split, split, split]
      exact sub_eq_zero.mp (by
        convert sub_eq_zero.mpr this using 1
        abel)
    have h1 := triple _ _ _ (up_pos x) (up_pos y) (down_pos (x+y))
    have h2 := triple _ _ _ (down_pos x) (down_pos y) (up_pos (x+y))
    rw [← e] at h2
    have hw := mul_le_mul_of_nonneg_left (commonNorm x y) hd
    dsimp only [G]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
  obtain ⟨l, hl⟩ := h G (4*δ) (by linarith) gh gd
  refine ⟨l, fun x hx => ?_⟩
  have hz : F 0 = 0 := by simpa using hom 0 x le_rfl hx
  have hp : up x = x := Subtype.ext ((CFC.posPart_eq_self _).mpr hx)
  have hm : down x = 0 := Subtype.ext ((CFC.negPart_eq_zero_iff _ x.property).mpr hx)
  simpa [G, hp, hm, hz, mul_assoc, mul_left_comm, mul_comm] using hl x
end ConeStability
