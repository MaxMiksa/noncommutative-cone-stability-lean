import NoncommutativeConeStability.CycleFive

noncomputable section
namespace ConeStability.Diagonal.Cycle
open Finset

abbrev V := Vec 4

def LinearRays (F : V → ℝ) := ∀ (t : ℝ) (x : V), 0 ≤ t → 0 ≤ x → F (t • x) = t * F x

def TwoThree (K : ℝ) :=
  ∀ (F : V → ℝ) (δ : ℝ), 0 ≤ δ → LinearRays F → Defect F δ →
    ∀ (a d u v w : V), 0 ≤ a → 0 ≤ d → 0 ≤ u → 0 ≤ v → 0 ≤ w →
      a+d = u+v+w → ‖a‖ ≤ ‖d‖ →
      |F a+F d-(F u+F v+F w)| ≤ K*δ*(‖a‖+‖d‖+(‖u‖+‖v‖+‖w‖))

variable {ι : Type} {F : V → ℝ} {δ K : ℝ}

private theorem sorted (hK : 1 ≤ K) (main : TwoThree K) (hd : 0 ≤ δ)
    (hom : LinearRays F) (df : Defect F δ) (s t : Finset ι) (v : ι → V)
    (hv : ∀ i, 0 ≤ v i) (ord : s.card ≤ t.card) (h : s.card + t.card ≤ 5)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      K * δ * ((∑ i ∈ s, ‖v i‖) + ∑ i ∈ t, ‖v i‖) := by
  classical
  have pt (x y : V) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x+y = 0) : x = 0 :=
    le_antisymm (by simpa [e] using (le_add_of_nonneg_right hy : x ≤ x+y)) hx
  have hf : F 0 = 0 := by simpa using hom 0 0 le_rfl le_rfl
  have hk : 0 ≤ K := by linarith
  by_cases small : s.card+t.card ≤ 4
  · exact smallTreeBound (C := fun x : V => 0 ≤ x) le_rfl (fun _ _ => add_nonneg)
      pt hd hf df hv s t h K hk (by intro; linarith) (by intro; linarith) (by omega) eq
  by_cases z : s.card = 0
  · rw [card_eq_zero.mp z,sum_empty] at eq
    have ez : ∑ i ∈ t, F (v i) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [pt _ _ (hv i) (show 0 ≤ ∑ j ∈ t.erase i, v j from sum_nonneg fun j _ => hv j)
        ((add_sum_erase t v hi).trans eq.symm),hf]
    rw [card_eq_zero.mp z,sum_empty,ez,sub_zero,abs_zero]
    exact mul_nonneg (mul_nonneg hk hd) (add_nonneg (sum_nonneg fun _ _ => norm_nonneg _)
      (sum_nonneg fun _ _ => norm_nonneg _))
  by_cases p : s.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp p
    simp only [sum_singleton] at eq ⊢
    have ht : t.card = 4 := by simp at h small; omega
    rw [eq]
    refine (quadCost (C := fun x : V => 0 ≤ x) hd df hv
      (fun _ => sum_nonneg fun j _ => hv j) t ht).trans ?_
    rw [← mul_add,mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hd (add_nonneg (norm_nonneg _)
      (sum_nonneg fun _ _ => norm_nonneg _))) hK
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (show s.card = 2 by omega)
  obtain ⟨l,m,n,hlm,hln,hmn,rfl⟩ := card_eq_three.mp (show t.card = 3 by
    simp [hij] at h small; omega)
  simp only [sum_insert (show i ∉ ({j} : Finset ι) by simp [hij]),
    sum_insert (show l ∉ ({m,n} : Finset ι) by simp [hlm,hln]),
    sum_insert (show m ∉ ({n} : Finset ι) by simp [hmn]),sum_singleton] at eq ⊢
  rw [← add_assoc (v l)] at eq
  rw [← add_assoc (F (v l)),← add_assoc ‖v l‖]
  rcases le_total ‖v i‖ ‖v j‖ with e|e
  · exact main F δ hd hom df _ _ _ _ _ (hv i) (hv j) (hv l) (hv m) (hv n) eq e
  rw [add_comm (F (v i)),add_comm ‖v i‖]
  exact main F δ hd hom df _ _ _ _ _ (hv j) (hv i) (hv l) (hv m) (hv n)
    ((add_comm _ _).trans eq) e

theorem ofTwoThree (hK : 1 ≤ K) (main : TwoThree K) :
    ConeBound (fun x : Fin 4 → ℝ => 0 ≤ x) K := by
  intro F δ hd hom df
  apply ofSmallRelations _ (fun _ _ ha hx i => mul_nonneg ha (hx i)) F hom (K*δ)
    (mul_nonneg (by linarith) hd)
  intro s t v hv h eq
  have h' : s.card+t.card ≤ 5 := by simpa using h
  apply (le_abs_self _).trans
  rcases le_total s.card t.card with e|e
  · exact sorted hK main hd hom df s t v hv e h' eq
  rw [abs_sub_comm,add_comm (∑ i ∈ s, ‖v i‖)]
  exact sorted hK main hd hom df t s v hv e (by omega) eq.symm

theorem treePair (hd : 0 ≤ δ) (df : Defect F δ)
    {a d u v w : V} (ha : 0 ≤ a) (hd' : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (eq : a+d = u+v+w) :
    |F a+F d-(F u+F v+F w)| ≤ δ*(2*‖a+d‖+‖u‖+‖v‖) := by
  have p := df _ _ ha hd'
  have q := df _ _ hu hv
  have r := df _ _ (add_nonneg hu hv) hw
  rw [← eq] at r
  rw [abs_le] at p q r ⊢
  constructor <;> linarith only [p,q,r,mul_le_mul_of_nonneg_left (norm_add_le u v) hd]

theorem treeMean (hd : 0 ≤ δ) (df : Defect F δ)
    {a d u v w : V} (ha : 0 ≤ a) (hd' : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (eq : a+d = u+v+w) :
    |F a+F d-(F u+F v+F w)| ≤ δ*(2*‖a+d‖+2/3*(‖u‖+‖v‖+‖w‖)) := by
  have h := treePair hd df ha hd' hu hv hw eq
  have k := treePair hd df ha hd' hu hw hv (eq.trans (add_right_comm _ _ _))
  have l := treePair hd df ha hd' hv hw hu (by rw [eq,add_assoc,add_comm u])
  rw [add_right_comm (F u)] at k
  rw [add_comm (F v+F w),← add_assoc (F u)] at l
  linarith only [h,k,l]

end ConeStability.Diagonal.Cycle
