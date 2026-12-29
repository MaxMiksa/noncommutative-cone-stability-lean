import NoncommutativeConeStability.PortCone

noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports
open Center Expanders Effects Improved
variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {F : selfAdjoint A → ℝ} {δ c h R u : ℝ}

variable {U x : selfAdjoint A}

def Hom (F : selfAdjoint A → ℝ) := ∀ t x, 0 ≤ t → Positive x → F (t • x) = t * F x

theorem scalePos {a : ℝ} (ha : 0 ≤ a) (hx : Positive x) : Positive (a • x) :=
  positiveData.scale a _ ha hx

theorem place (p : Positive U) (dom : Positive (‖x‖ • U - x))
    {a d : ℝ} (ha : 0 ≤ a) (cap : a * ‖x‖ ≤ d) : Positive (d • U - a • x) := by
  have e : d • U - a • x = (d-a*‖x‖) • U + a • (‖x‖ • U - x) := by module
  rw [e]
  exact pos_add (scalePos (sub_nonneg.mpr cap) p) (scalePos ha dom)

theorem plain (add : Merge F δ) (hom : Hom F) (hd : 0 ≤ δ)
    (p : Positive U) (hx : Positive x) (dom : Positive (‖x‖ • U - x))
    (hh : 0 < h) {a : ℝ} (ha : 0 ≤ a) (cap : a * ‖x‖ ≤ c) :
    Sample F δ c h R U (a • x) (a*F x) (7*R*δ) := by
  have px := scalePos ha hx
  refine ⟨pos_add px (scalePos hh.le p),place p dom ha cap,?_⟩
  intro P N T le _ pn bp _ eq
  have z := add N _ pn px
  rw [← sub_eq_iff_eq_add'.mp eq,hom _ _ ha hx] at z
  have q := z.trans (mul_le_mul_of_nonneg_left bp hd)
  have y := mul_le_mul_of_nonneg_right le hd
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp q,y]

theorem shiftCost (add : Merge F δ) (hom : Hom F) (hd : 0 ≤ δ)
    (p : Positive U) (bu : ‖U‖ ≤ u) (hx : Positive x) (dom : Positive (‖x‖ • U - x))
    (hh : 0 < h) (hc : 0 < c) {a w : ℝ} (ha : 0 ≤ a)
    (e : a * ‖x‖ = (c+h) * w) (hw : w ≤ 1) :
    Positive ((a • x - (w*h) • U) + h • U) ∧ Positive (c • U - (a • x - (w*h) • U)) ∧
    ∀ (P N : selfAdjoint A) (T : ℝ), Positive P → Positive N → ‖P‖ ≤ T →
    P - N = a • x - (w*h) • U →
    |(a*F x - (w*h)*F U) - (F P-F N)| ≤ 2*(T+h*u)*δ := by
  have hw' : 0 ≤ w := nonneg_of_mul_nonneg_right (e ▸ mul_nonneg ha (norm_nonneg _)) (by linarith : 0 < c+h)
  have q := mul_le_mul_of_nonneg_right hw hh.le
  refine ⟨?_,?_,?_⟩
  · rw [show a • x - (w*h) • U + h • U = a • x + (h-w*h) • U by module]
    exact pos_add (scalePos ha hx) (scalePos (by linarith) p)
  · rw [show c • U - (a • x - (w*h) • U) = (c+w*h) • U - a • x by module]
    exact place p dom ha (by nlinarith only [e,mul_le_mul_of_nonneg_left hw hc.le])
  intro P N T pp pn bp eq
  have ht := mul_nonneg hw' hh.le
  have joint : N + a • x = P + (w*h) • U := by
    rw [← sub_eq_iff_eq_add'.mp (show P + (w*h) • U - N = a • x by
      rw [add_sub_right_comm,eq,sub_add_cancel])]
  have l := add _ _ pp (scalePos ht p)
  have r := add _ _ pn (scalePos ha hx)
  rw [hom _ _ ht p] at l
  rw [joint,hom _ _ ha hx] at r
  have bd : ‖P + (w*h) • U‖ ≤ T+h*u := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg ht]
    exact add_le_add bp (mul_le_mul (by linarith) bu (norm_nonneg _) hh.le)
  have cost := mul_le_mul_of_nonneg_left bd hd
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp l,abs_le.mp r,cost]

theorem forward (add : Merge F δ) (hom : Hom F) (hd : 0 ≤ δ)
    (p : Positive U) (bu : ‖U‖ ≤ u) (hx : Positive x) (dom : Positive (‖x‖ • U - x))
    (hh : 0 < h) (hc : 0 < c) {a w : ℝ} (ha : 0 ≤ a)
    (e : a * ‖x‖ = (c+h) * w) (hw : w ≤ 1) :
    Sample F δ c h R U (a • x - (w*h) • U) (a*F x - (w*h)*F U) ((8*R+2*h*u)*δ) := by
  obtain ⟨l,r,q⟩ := shiftCost add hom hd p bu hx dom hh hc ha e hw
  exact ⟨l,r,fun P N T _ pp pn bp _ eq => (q P N T pp pn bp eq).trans_eq (by ring)⟩

theorem backward (add : Merge F δ) (hom : Hom F) (hd : 0 ≤ δ)
    (p : Positive U) (bu : ‖U‖ ≤ u) (hx : Positive x) (dom : Positive (‖x‖ • U - x))
    (hh : 0 < h) (hc : 0 < c) {a w : ℝ} (ha : 0 ≤ a)
    (e : a * ‖x‖ = (c+h) * w) (hw : w ≤ 1) :
    Sample F δ c h R U ((w*c) • U - a • x) ((w*c)*F U - a*F x) ((8*R+2*c*u)*δ) := by
  obtain ⟨l,r,q⟩ := shiftCost add hom hd p bu hx dom hc hh ha (by rw [add_comm h];exact e) hw
  refine ⟨by rwa [← neg_sub,neg_add_eq_sub],by rwa [← neg_sub (a • x),sub_neg_eq_add,add_comm],?_⟩
  intro P N T _ pp pn _ bn eq
  have b := q N P T pn pp bn (by rw [← neg_sub,eq,neg_sub])
  rw [← abs_neg,show -((w*c*F U-a*F x)-(F P-F N)) = (a*F x-w*c*F U)-(F N-F P) by ring]
  exact b.trans_eq (by ring)

end ConeStability.Ports
