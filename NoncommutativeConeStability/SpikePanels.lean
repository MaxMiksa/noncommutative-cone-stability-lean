import NoncommutativeConeStability.SpikeBackground

noncomputable section
namespace ConeStability.Spike

open Finset

def axis (j : Fin 5) : Space := fun k => if j = k then 1 else 0

def size (l : Space →ₗ[ℝ] ℝ) : ℝ := ∑ j, |l (axis j)|

theorem sizeBound (l : Space →ₗ[ℝ] ℝ) (x : Space) : |l x| ≤ size l * ‖x‖ := by
  have e : ∑ j, x j • axis j = x := by
    funext k
    simp [Finset.sum_apply,axis]
  calc
    _ = |∑ j, x j * l (axis j)| := by
      conv_lhs => rw [← e,map_sum]
      simp only [map_smul,smul_eq_mul]
    _ ≤ ∑ j, |x j * l (axis j)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [size,sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
        (abs_nonneg _)

structure Panels (I J : Type) where
  form : I → J → Space →ₗ[ℝ] ℝ
  slope : ∀ i j, size (form i j) ≤ 749910
  cap : ∀ i, ∃ j, size (form i j) ≤ 35710
  separate : ∀ i k, ∃ j l, ∀ m, form i j (axis m) + form k l (flipPoint (axis m)) = 0

namespace Panels
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable (P : Panels I J)

def envelope (x : Space) : ℝ :=
  univ.sup' univ_nonempty (fun i => univ.inf' univ_nonempty (fun j => P.form i j x))

theorem saddle (x : Space) :
    ∃ i, (∀ j, P.envelope x ≤ P.form i j x) ∧
      ∀ k, ∃ l, P.form k l x ≤ P.envelope x := by
  classical
  let f := fun i => univ.inf' univ_nonempty (fun j => P.form i j x)
  obtain ⟨i,_,e⟩ := exists_mem_eq_sup' univ_nonempty f
  change P.envelope x = f i at e
  refine ⟨i,fun j => e.le.trans (inf'_le _ (mem_univ j)),fun k => ?_⟩
  obtain ⟨l,_,h⟩ := exists_mem_eq_inf' univ_nonempty (fun j => P.form k j x)
  exact ⟨l,h.ge.trans (le_sup' f (mem_univ k))⟩

theorem scale (x : Space) (a : ℝ) (ha : 0 ≤ a) :
    P.envelope (a • x) = a * P.envelope x := by
  obtain ⟨i,r,s⟩ := P.saddle x
  obtain ⟨k,u,v⟩ := P.saddle (a • x)
  obtain ⟨j,h⟩ := s k
  obtain ⟨l,g⟩ := v i
  have m := u j
  simp only [map_smul,smul_eq_mul] at m g
  exact le_antisymm (m.trans (mul_le_mul_of_nonneg_left h ha))
    ((mul_le_mul_of_nonneg_left (r l) ha).trans g)

theorem upper (x : Space) : P.envelope x ≤ 35710 * ‖x‖ := by
  obtain ⟨i,r,_⟩ := P.saddle x
  obtain ⟨j,h⟩ := P.cap i
  exact (r j).trans ((le_abs_self _).trans ((sizeBound _ x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg x))))

theorem lip (x y : Space) : P.envelope x - P.envelope y ≤ 749910 * ‖x-y‖ := by
  obtain ⟨i,r,_⟩ := P.saddle x
  obtain ⟨_,_,s⟩ := P.saddle y
  obtain ⟨j,h⟩ := s i
  have e := (sizeBound (P.form i j) (x-y)).trans
    (mul_le_mul_of_nonneg_right (P.slope i j) (norm_nonneg _))
  rw [map_sub] at e
  exact (sub_le_sub (r j) h).trans (le_of_abs_le e)

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
theorem separator (i k : I) : ∃ j l, ∀ x, P.form i j x + P.form k l (flipPoint x) = 0 := by
  obtain ⟨j,l,h⟩ := P.separate i k
  refine ⟨j,l,fun x => ?_⟩
  have e : ∑ m, x m • axis m = x := by
    funext t
    simp [Finset.sum_apply,axis]
  have f : ∑ m, x m • flipPoint (axis m) = flipPoint x := by
    funext t
    simp [Finset.sum_apply,axis,flipPoint]
  calc
    _ = P.form i j (∑ m, x m • axis m) + P.form k l (∑ m, x m • flipPoint (axis m)) :=
      congrArg₂ (· + ·) (congrArg _ e.symm) (congrArg _ f.symm)
    _ = _ := by
      simp only [map_sum,map_smul,smul_eq_mul,← sum_add_distrib,← mul_add,h,mul_zero,sum_const_zero]

theorem compatible (x : Space) : P.envelope x + P.envelope (flipPoint x) ≤ 0 := by
  obtain ⟨i,r,_⟩ := P.saddle x
  obtain ⟨k,s,_⟩ := P.saddle (flipPoint x)
  obtain ⟨j,l,h⟩ := P.separator i k
  exact (add_le_add (r j) (s l)).trans (h x).le

def floorValue (x : Space) := max (P.envelope x) (-(35710 * ‖x‖))

def value (x : Space) := (P.floorValue x - P.floorValue (flipPoint x)) / 2

theorem floorScale (x : Space) (a : ℝ) (ha : 0 ≤ a) :
    P.floorValue (a • x) = a * P.floorValue x := by
  rw [floorValue,floorValue,P.scale x a ha,norm_smul,Real.norm_of_nonneg ha,
    mul_max_of_nonneg _ _ ha]
  congr 1
  ring

theorem floorLip (x y : Space) : P.floorValue x - P.floorValue y ≤ 749910 * ‖x-y‖ := by
  rw [sub_le_iff_le_add,floorValue,floorValue]
  apply max_le
  · linarith only [P.lip x y,le_max_left (P.envelope y) (-(35710 * ‖y‖))]
  · linarith only [le_max_right (P.envelope y) (-(35710 * ‖y‖)),
      norm_sub_norm_le y x,norm_sub_rev x y,norm_nonneg (x-y)]

theorem floorRange (x : Space) :
    -(35710 * ‖x‖) ≤ P.floorValue x ∧ P.floorValue x ≤ 35710 * ‖x‖ :=
  ⟨le_max_right ..,max_le (P.upper x) (by linarith [norm_nonneg x])⟩

theorem dominates (x : Space) : P.envelope x ≤ P.value x := by
  have a : P.floorValue (flipPoint x) ≤ -P.envelope x := by
    unfold floorValue
    rw [flipNorm]
    apply max_le <;> linarith [P.compatible x,P.upper x]
  have b : P.envelope x ≤ P.floorValue x := le_max_left ..
  unfold value
  linarith

theorem valueOdd (x : Space) : P.value (flipPoint x) = -P.value x := by
  unfold value
  rw [twice]
  ring

theorem valueLip (x y : Space) : |P.value x - P.value y| ≤ 749910 * ‖x-y‖ := by
  have h (u v : Space) : P.value u - P.value v ≤ 749910 * ‖u-v‖ := by
    have t := P.floorLip (flipPoint v) (flipPoint u)
    rw [show flipPoint v - flipPoint u = flipPoint (v-u) by rfl,flipNorm,norm_sub_rev] at t
    unfold value
    linarith only [t,P.floorLip u v]
  exact abs_le.mpr ⟨by linarith only [h y x,norm_sub_rev x y],h x y⟩

theorem valueScale (a : ℝ) (x : Space) (ha : 0 ≤ a) : P.value (a • x) = a * P.value x := by
  unfold value
  rw [show flipPoint (a • x) = a • flipPoint x by rfl,P.floorScale _ _ ha,P.floorScale _ _ ha]
  ring

theorem valueSmall (x : Space) : |P.value x| ≤ 35710 * ‖x‖ := by
  have a := P.floorRange x
  have b := P.floorRange (flipPoint x)
  rw [flipNorm] at b
  unfold value
  apply abs_le.mpr
  constructor <;> linarith

end Panels
end ConeStability.Spike
