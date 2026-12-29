import NoncommutativeConeStability.Incidence
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

noncomputable section
namespace ConeStability.Spike
open Incidence

abbrev Space := Fin 5 → ℝ

def swapIndex : Fin 5 → Fin 5 := ![0,3,4,1,2]
def flipPoint (x : Space) : Space := fun j => x (swapIndex j)

@[simp] theorem twice (x : Space) : flipPoint (flipPoint x) = x := by
  funext j
  exact congrArg x (show swapIndex (swapIndex j) = j from
    (by decide : ∀ k, swapIndex (swapIndex k) = k) j)

theorem flipMono {x y : Space} (h : x ≤ y) : flipPoint x ≤ flipPoint y :=
  fun i => h (swapIndex i)

theorem flipPos {x : Space} (h : 0 ≤ x) : 0 ≤ flipPoint x := flipMono h

theorem flipNorm (x : Space) : ‖flipPoint x‖ = ‖x‖ := by
  have h (z : Space) : ‖flipPoint z‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm z (swapIndex i)
  exact le_antisymm (h x) (by simpa using h (flipPoint x))

def digits : Fin 3 → Fin 5 → ℕ :=
  ![![8,8,8,0,0],![0,0,8,8,7],![0,8,0,8,6]]

def leaf (i : Fin 3) : Space := fun j => (digits i j : ℝ) / 8

theorem leafPos (i : Fin 3) : 0 ≤ leaf i := by
  intro j
  change 0 ≤ (digits i j : ℝ) / 8
  positivity

theorem leafLe (i : Fin 3) (j : Fin 5) : leaf i j ≤ 1 := by
  have h : (digits i j : ℝ) ≤ 8 := by
    exact_mod_cast (by decide : ∀ a b, digits a b ≤ 8) i j
  unfold leaf
  linarith

theorem common (i k : Fin 3) : ∃ j, leaf i j = 1 ∧ leaf k j = 1 := by
  obtain ⟨j,h,g⟩ := (by decide : ∀ a b, ∃ c, digits a c = 8 ∧ digits b c = 8) i k
  exact ⟨j,by norm_num [leaf,h],by norm_num [leaf,g]⟩

theorem leafNorm (i : Fin 3) : ‖leaf i‖ = 1 := by
  obtain ⟨j,h,_⟩ := common i i
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_)
    (h ▸ coord (leaf i) j)
  rw [Real.norm_of_nonneg (leafPos i k)]
  exact leafLe i k

theorem scaledNorm {a : ℝ} (ha : 0 ≤ a) (i : Fin 3) : ‖a • leaf i‖ = a := by
  rw [norm_smul,leafNorm,Real.norm_of_nonneg ha,mul_one]

def Ray (x : Space) : Prop := ∃ i, x = ‖x‖ • leaf i

theorem onRay {a : ℝ} (ha : 0 ≤ a) (i : Fin 3) : Ray (a • leaf i) :=
  ⟨i,by rw [scaledNorm ha]⟩

theorem rayZero : Ray 0 := ⟨0,by simp⟩

theorem rayScale {a : ℝ} (ha : 0 < a) (x : Space) : Ray (a • x) ↔ Ray x := by
  unfold Ray
  rw [norm_smul,Real.norm_of_nonneg ha.le]
  simp only [mul_smul,smul_right_inj ha.ne']

theorem exclude {x w : Space} (hx : Ray (flipPoint x)) (hw : Ray w)
    (h : x ≤ w) : x = 0 := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨k,hk⟩ := hw
  obtain ⟨j,r,s⟩ := (by decide : ∀ a b, ∃ c, 0 < digits a (swapIndex c) ∧
    digits b c = 0) i k
  have a : 0 < leaf i (swapIndex j) := by unfold leaf; positivity
  have b : leaf k j = 0 := by simp [leaf,s]
  have e := congrArg flipPoint hi
  rw [twice,flipNorm] at e
  have t := h j
  conv_lhs at t => rw [e]
  conv_rhs at t => rw [hk]
  change ‖x‖ * leaf i (swapIndex j) ≤ ‖w‖ * leaf k j at t
  rw [b,mul_zero] at t
  by_contra hn
  exact not_le_of_gt (mul_pos (norm_pos_iff.mpr hn) a) t

theorem sameFace {x w : Space} (hx : Ray x) (hw : Ray w)
    (h : x ≤ w) : Ray (w-x) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨k,hk⟩ := hw
  by_cases hn : x = 0
  · rw [hn,sub_zero]
    exact ⟨k,hk⟩
  have eq : i = k := by
    by_contra ne
    obtain ⟨j,r,s⟩ := (by decide : ∀ a b : Fin 3, a ≠ b →
      ∃ c, 0 < digits a c ∧ digits b c = 0) i k ne
    have a : 0 < leaf i j := by unfold leaf; positivity
    have b : leaf k j = 0 := by simp [leaf,s]
    have t := h j
    conv_lhs at t => rw [hi]
    conv_rhs at t => rw [hk]
    change ‖x‖ * leaf i j ≤ ‖w‖ * leaf k j at t
    rw [b,mul_zero] at t
    exact not_le_of_gt (mul_pos (norm_pos_iff.mpr hn) a) t
  subst i
  have hp : 0 ≤ x := by
    rw [hi]
    exact fun j => mul_nonneg (norm_nonneg _) (leafPos k j)
  have le := normMono hp h
  rw [hk,hi,← sub_smul]
  exact onRay (sub_nonneg.mpr le) k

theorem jointNorm {x y : Space} (hx : Ray x) (hy : Ray y) :
    ‖x+y‖ = ‖x‖ + ‖y‖ := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨k,hk⟩ := hy
  obtain ⟨j,r,s⟩ := common i k
  have a := congrFun hi j
  have b := congrFun hk j
  simp only [Pi.smul_apply,smul_eq_mul,r,s,mul_one] at a b
  exact le_antisymm (norm_add_le ..) (by simpa only [Pi.add_apply,a,b] using coord (x+y) j)

end ConeStability.Spike
