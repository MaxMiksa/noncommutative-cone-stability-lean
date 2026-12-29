import NoncommutativeConeStability.Axis
import NoncommutativeConeStability.Diagonal
import NoncommutativeConeStability.Constants

namespace ConeStability.Two

open Finset
noncomputable section

variable {X ι : Type} [NormedAddCommGroup X] {C : X → Prop} {F : X → ℝ}
    {δ : ℝ} {v : ι → X}

private theorem mergeThree
    (add : ∀ x y, C x → C y → C (x+y))
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (x y z : X) (hx : C x) (hy : C y) (hz : C z) :
    |F (x+y+z) - (F x+F y+F z)| ≤ δ * (‖x+y+z‖ + ‖x+y‖) := by
  have a := abs_le.mp (defect _ _ hx hy)
  have b := abs_le.mp (defect _ _ (add _ _ hx hy) hz)
  rw [abs_le]
  constructor <;> linarith

private theorem cheapest
    (add : ∀ x y, C x → C y → C (x+y))
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (x y z : X) (hx : C x) (hy : C y) (hz : C z) :
    |F (x+y+z) - (F x+F y+F z)| ≤
      δ * (‖x+y+z‖ + min ‖x+y‖ (min ‖x+z‖ ‖y+z‖)) := by
  have a := mergeThree add defect x y z hx hy hz
  have b := mergeThree add defect x z y hx hz hy
  have c := mergeThree add defect y z x hy hz hx
  rw [add_right_comm x z y,add_right_comm (F x) (F z) (F y)] at b
  rw [add_comm (y+z) x,← add_assoc x y z,add_comm (F y+F z) (F x),
    ← add_assoc (F x) (F y) (F z)] at c
  rw [min_def]
  split
  · exact a
  · rw [min_def]; split
    · exact b
    · exact c

namespace Region

def NearAt [NormedSpace ℝ X] (cut K : ℝ) (C : X → Prop) : Prop :=
  ∀ (F : X → ℝ) (δ : ℝ), 0 ≤ δ →
  (∀ (t : ℝ) x, 0 ≤ t → C x → F (t • x) = t * F x) →
  (∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖) →
  (∀ x, C x → |F x| ≤ 4/3*δ*‖x‖) →
  ∀ (ι : Type) (s t : Finset ι) (v : ι → X), (∀ i, C (v i)) →
  (∑ i ∈ s, v i) = ∑ i ∈ t, v i → ‖∑ i ∈ s, v i‖ = 1 →
  (∑ i ∈ s, ‖v i‖) + (∑ i ∈ t, ‖v i‖) ≤ cut →
  |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤ K*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖))

structure Rate (cut K : ℝ) : Prop where
  one : 1 ≤ K
  outer : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → cut ≤ a+b → 2+(b+1)/3 ≤ K*(a+b)

variable {cut K : ℝ}

theorem twoAgainstThree (rate : Rate cut K)
    (add : ∀ x y, C x → C y → C (x+y))
    (hlawka : ∀ x y z, C x → C y → C z →
      ‖x+y‖ + ‖x+z‖ + ‖y+z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x+y+z‖)
    (hd : 0 ≤ δ)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (s t : Finset ι) (hv : ∀ i, C (v i))
    (hs : s.card = 2) (ht : t.card = 3)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i)
    (hn : ‖∑ i ∈ s, v i‖ = 1)
    (far : cut ≤ (∑ i ∈ s, ‖v i‖) + ∑ i ∈ t, ‖v i‖) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      K*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) := by
  classical
  have pair := Diagonal.pairCost defect hv s hs
  have ha := norm_sum_le s v
  have hb := norm_sum_le t v
  rw [hn] at ha
  rw [← eq,hn] at hb
  rw [hn,eq,mul_one] at pair
  rw [eq] at hn
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp ht
  simp only [sum_insert (show i ∉ ({j,k} : Finset ι) by simp [hij,hik]),
    sum_insert (show j ∉ ({k} : Finset ι) by simp [hjk]),sum_singleton,
    ← add_assoc] at hn hb pair far ⊢
  let a := ∑ i ∈ s, ‖v i‖
  let b := ‖v i‖ + ‖v j‖ + ‖v k‖
  have h := hlawka _ _ _ (hv i) (hv j) (hv k)
  rw [hn] at h
  have hm : 2 + min ‖v i+v j‖ (min ‖v i+v k‖ ‖v j+v k‖) ≤ K*(a+b) := by
    apply le_trans _ (rate.outer a b ha hb (by dsimp [a,b]; linarith only [far]))
    dsimp [b]
    linarith only [h, min_le_left ‖v i+v j‖ (min ‖v i+v k‖ ‖v j+v k‖),
      min_le_right ‖v i+v j‖ (min ‖v i+v k‖ ‖v j+v k‖),
      min_le_left ‖v i+v k‖ ‖v j+v k‖, min_le_right ‖v i+v k‖ ‖v j+v k‖]
  have p := cheapest add defect _ _ _ (hv i) (hv j) (hv k)
  rw [hn] at p
  have e := mul_le_mul_of_nonneg_left hm hd
  dsimp [a,b] at e
  rw [abs_le] at pair p ⊢
  constructor <;> linarith only [e,p,pair]


variable [NormedSpace ℝ X]

theorem unitRelation (rate : Rate cut K)
    (zero : C 0) (add : ∀ x y, C x → C y → C (x+y))
    (pointed : ∀ x y, C x → C y → x+y = 0 → x = 0)
    (near : NearAt cut K C)
    (hlawka : ∀ x y z, C x → C y → C z →
      ‖x+y‖ + ‖x+z‖ + ‖y+z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x+y+z‖)
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → C x → F (t • x) = t * F x)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (bounded : ∀ x, C x → |F x| ≤ 4/3*δ*‖x‖)
    (s t : Finset ι) (hv : ∀ i, C (v i))
    (card : s.card+t.card ≤ 5)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i)
    (hn : ‖∑ i ∈ s, v i‖ = 1) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      K*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) := by
  classical
  wlog order : s.card ≤ t.card generalizing s t
  · rw [abs_sub_comm,add_comm (∑ i ∈ s, ‖v i‖)]
    exact this t s (by omega) eq.symm (by rw [← eq]; exact hn) (by omega)
  have hzero : F 0 = 0 := by simpa using hom 0 0 le_rfl zero
  by_cases h4 : s.card + t.card ≤ 4
  · exact Diagonal.smallTreeBound zero add pointed hd hzero defect hv s t card
      K (by linarith [rate.one]) (by intro; linarith [rate.one]) (by intro; linarith [rate.one]) (by omega) eq
  have hs : 0 < s.card := by
    apply card_pos.mpr
    apply nonempty_of_ne_empty
    intro e
    simp [e] at hn
  by_cases h1 : s.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h1
    have hc (u : Finset ι) : C (∑ j ∈ u, v j) := by
      induction u using Finset.induction_on with
      | empty => simpa using zero
      | @insert j u hj ih => rw [sum_insert hj]; exact add _ _ (hv j) ih
    have hq := Diagonal.quadCost hd defect hv hc t (by omega)
    rw [sum_singleton] at eq
    rw [← eq,← mul_add] at hq
    rw [sum_singleton,sum_singleton]
    have nn : 0 ≤ ‖v i‖ + ∑ j ∈ t, ‖v j‖ :=
      add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
    exact hq.trans (mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right rate.one hd]) nn)
  rcases le_total ((∑ i ∈ s, ‖v i‖) + ∑ i ∈ t, ‖v i‖) cut with close|far
  · exact near F δ hd hom defect bounded ι s t v hv eq hn close
  · exact twoAgainstThree rate add hlawka hd defect s t hv (by omega) (by omega) eq hn far

theorem normalizeRelation (rate : Rate cut K)
    (zero : C 0) (sm : ∀ (t : ℝ) x, 0 ≤ t → C x → C (t • x))
    (add : ∀ x y, C x → C y → C (x+y))
    (pointed : ∀ x y, C x → C y → x+y = 0 → x = 0)
    (near : NearAt cut K C)
    (hlawka : ∀ x y z, C x → C y → C z →
      ‖x+y‖ + ‖x+z‖ + ‖y+z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x+y+z‖)
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → C x → F (t • x) = t * F x)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (bounded : ∀ x, C x → |F x| ≤ 4/3*δ*‖x‖)
    (s t : Finset ι) (hv : ∀ i, C (v i))
    (card : s.card+t.card ≤ 5)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      K*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) := by
  classical
  by_cases h : ∑ i ∈ s, v i = 0
  · have hzero : F 0 = 0 := by simpa using hom 0 0 le_rfl zero
    have hc (u : Finset ι) : C (∑ j ∈ u, v j) := by
      induction u using Finset.induction_on with
      | empty => simpa using zero
      | @insert j u hj ih => rw [sum_insert hj]; exact add _ _ (hv j) ih
    have top (u : Finset ι) (hu : ∑ j ∈ u, v j = 0) : ∑ j ∈ u, F (v j) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [pointed _ _ (hv j) (hc (u.erase j)) ((add_sum_erase u v hj).trans hu),hzero]
    rw [top s h,top t (eq.symm.trans h),sub_zero,abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith only [rate.one]) hd) (add_nonneg
      (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _))
  let r := ‖∑ i ∈ s, v i‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr h)
  let w := fun i => r • v i
  have hw (i) : C (w i) := sm _ _ hr.le (hv i)
  have ew (u : Finset ι) : ∑ i ∈ u, w i = r • ∑ i ∈ u, v i :=
    Finset.smul_sum.symm
  have e : ∑ i ∈ s, w i = ∑ i ∈ t, w i := by rw [ew,ew,eq]
  have hn : ‖∑ i ∈ s, w i‖ = 1 := by
    rw [ew,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  have z := unitRelation rate zero add pointed near hlawka hd hom defect bounded s t hw card e hn
  have hf (u : Finset ι) : ∑ i ∈ u, F (w i) = r * ∑ i ∈ u, F (v i) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => hom _ _ hr.le (hv i))
  have hm (u : Finset ι) : ∑ i ∈ u, ‖w i‖ = r * ∑ i ∈ u, ‖v i‖ := by
    simp only [w,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_sum]
  rw [hf,hf,hm,hm,← mul_sub,abs_mul,abs_of_pos hr,← mul_add] at z
  apply le_of_mul_le_mul_left _ hr
  linarith only [z]


variable [Module.Finite ℝ X]

theorem upperTwo (rate : Rate cut K) (C : X → Prop) (zero : C 0)
    (sm : ∀ (t : ℝ) x, 0 ≤ t → C x → C (t • x))
    (add : ∀ x y, C x → C y → C (x+y))
    (pointed : ∀ x y, C x → C y → x+y = 0 → x = 0)
    (dim : Module.finrank ℝ X ≤ 4)
    (near : NearAt cut K C)
    (hlawka : ∀ x y z, C x → C y → C z →
      ‖x+y‖ + ‖x+z‖ + ‖y+z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x+y+z‖) :
    ConeBound C K := by
  intro F δ hd hom defect
  have rough : ConeBound C (4/3) :=
    Diagonal.lowRankBound C zero sm add pointed dim _ (by norm_num)
      (by intro; norm_num) (by intro; norm_num) (by intro; norm_num)
  obtain ⟨l,hl⟩ := rough F δ hd hom defect
  let G := fun x => F x - l x
  have hg : ∀ (t : ℝ) x, 0 ≤ t → C x → G (t • x) = t * G x := by
    intro t x ht hx
    simp only [G,hom _ _ ht hx,map_smul,smul_eq_mul,mul_sub]
  have dg : ∀ x y, C x → C y → |G (x+y)-G x-G y| ≤ δ*‖x+y‖ := by
    intro x y hx hy
    have e : G (x+y)-G x-G y = F (x+y)-F x-F y := by
      simp only [G,map_add]
      ring
    rw [e]
    exact defect x y hx hy
  have improve : ∃ u : X →ₗ[ℝ] ℝ, ∀ x, C x →
      |G x - u x| ≤ K*δ*‖x‖ := by
    apply Diagonal.ofSmallRelations C sm G hg _ (mul_nonneg (by linarith only [rate.one]) hd)
    intro s t v hv h eq
    exact (le_abs_self _).trans
      (normalizeRelation rate zero sm add pointed near hlawka hd hg dg hl s t hv (by omega) eq)
  obtain ⟨u,hu⟩ := improve
  refine ⟨l+u,fun x hx => ?_⟩
  rw [LinearMap.add_apply,← sub_sub]
  exact hu x hx

end Region

private theorem previousRate : Region.Rate 2.0036 (20009/15027) := by
  constructor
  · norm_num
  · intro a b ha hb h
    linarith

theorem twoAgainstThree
    (add : ∀ x y, C x → C y → C (x+y))
    (hlawka : ∀ x y z, C x → C y → C z →
      ‖x+y‖ + ‖x+z‖ + ‖y+z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x+y+z‖)
    (hd : 0 ≤ δ)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (s t : Finset ι) (hv : ∀ i, C (v i))
    (hs : s.card = 2) (ht : t.card = 3)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i)
    (hn : ‖∑ i ∈ s, v i‖ = 1)
    (far : 2.0036 ≤ (∑ i ∈ s, ‖v i‖) + ∑ i ∈ t, ‖v i‖) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      (20009/15027)*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) :=
  Region.twoAgainstThree previousRate add hlawka hd defect s t hv hs ht eq hn far

variable [NormedSpace ℝ X]

theorem unitRelation
    (zero : C 0) (add : ∀ x y, C x → C y → C (x+y))
    (pointed : ∀ x y, C x → C y → x+y = 0 → x = 0)
    (near : Near C)
    (hlawka : ∀ x y z, C x → C y → C z →
      ‖x+y‖ + ‖x+z‖ + ‖y+z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x+y+z‖)
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → C x → F (t • x) = t * F x)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (bounded : ∀ x, C x → |F x| ≤ 4/3*δ*‖x‖)
    (s t : Finset ι) (hv : ∀ i, C (v i))
    (card : s.card+t.card ≤ 5)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i)
    (hn : ‖∑ i ∈ s, v i‖ = 1) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      (20009/15027)*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) :=
  Region.unitRelation previousRate zero add pointed near hlawka hd hom defect bounded s t hv card eq hn

theorem normalizeRelation
    (zero : C 0) (sm : ∀ (t : ℝ) x, 0 ≤ t → C x → C (t • x))
    (add : ∀ x y, C x → C y → C (x+y))
    (pointed : ∀ x y, C x → C y → x+y = 0 → x = 0)
    (near : Near C)
    (hlawka : ∀ x y z, C x → C y → C z →
      ‖x+y‖ + ‖x+z‖ + ‖y+z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x+y+z‖)
    (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → C x → F (t • x) = t * F x)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (bounded : ∀ x, C x → |F x| ≤ 4/3*δ*‖x‖)
    (s t : Finset ι) (hv : ∀ i, C (v i))
    (card : s.card+t.card ≤ 5)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      (20009/15027)*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) :=
  Region.normalizeRelation previousRate zero sm add pointed near hlawka hd hom defect bounded s t hv card eq

variable [Module.Finite ℝ X]

theorem upperTwo (C : X → Prop) (zero : C 0)
    (sm : ∀ (t : ℝ) x, 0 ≤ t → C x → C (t • x))
    (add : ∀ x y, C x → C y → C (x+y))
    (pointed : ∀ x y, C x → C y → x+y = 0 → x = 0)
    (dim : Module.finrank ℝ X ≤ 4)
    (near : Near C)
    (hlawka : ∀ x y z, C x → C y → C z →
      ‖x+y‖ + ‖x+z‖ + ‖y+z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x+y+z‖) :
    ConeBound C (20009/15027) :=
  Region.upperTwo previousRate C zero sm add pointed dim near hlawka


end
end ConeStability.Two
