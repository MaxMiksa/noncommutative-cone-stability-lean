import NoncommutativeConeStability.Samples
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace ConeStability.Two

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C : X → Prop} {S : X} {F : X → ℝ} {ι : Type}

structure Distribution (C : X → Prop) (S : X) (F : X → ℝ)
    (s : Finset ι) (mass value : ℝ) where
  w : ι → ℝ
  x : ι → X
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i ∈ s, w i = 1
  positive : ∀ i, C (x i)
  size : ∀ i, ‖x i‖ = mass
  mean : ∑ i ∈ s, w i • x i = S
  eval : ∑ i ∈ s, w i * F (x i) = value

theorem normalize (sm : ∀ (t : ℝ) x, 0 ≤ t → C x → C (t • x))
    (hom : ∀ (t : ℝ) x, 0 ≤ t → C x → F (t • x) = t * F x)
    (hs : C S) (hu : ‖S‖ = 1)
    (s : Finset ι) (v : ι → X) (hv : ∀ i, C (v i)) (eq : ∑ i ∈ s, v i = S) :
    Nonempty (Distribution C S F s (∑ i ∈ s, ‖v i‖) (∑ i ∈ s, F (v i))) := by
  classical
  let a := ∑ i ∈ s, ‖v i‖
  have ha : 0 < a := by
    have h := norm_sum_le s v
    rw [eq,hu] at h
    exact lt_of_lt_of_le zero_lt_one h
  let w := fun i => ‖v i‖/a
  let x := fun i => if v i = 0 then a • S else (a/‖v i‖) • v i
  have hx (i) : w i • x i = v i := by
    unfold w x
    split
    · rename_i e; simp [e]
    · rename_i e
      rw [smul_smul,div_mul_div_cancel₀ ha.ne',div_self (norm_ne_zero_iff.mpr e),one_smul]
  have hw (i) : 0 ≤ w i := div_nonneg (norm_nonneg _) ha.le
  have hp (i) : C (x i) := by
    unfold x
    split
    · exact sm _ _ ha.le hs
    · exact sm _ _ (div_nonneg ha.le (norm_nonneg _)) (hv i)
  refine ⟨⟨w,x,hw,?_,hp,?_,?_,?_⟩⟩
  · unfold w
    rw [← sum_div]
    exact div_self ha.ne'
  · intro i
    change ‖x i‖ = a
    unfold x
    split
    · rw [norm_smul,hu,mul_one,Real.norm_of_nonneg ha.le]
    · rename_i e
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg ha.le (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr e)]
  · simpa only [hx] using eq
  · exact sum_congr rfl fun i _ => by rw [← hom _ _ (hw i) (hp i),hx]

variable {s t : Finset ι} {a b m n δ : ℝ}

theorem Distribution.linear (D : Distribution C S F s a m) (f : X →ₗ[ℝ] ℝ) :
    ∑ i ∈ s, D.w i * f (D.x i) = f S := by
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg f D.mean

theorem averageAbs (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι)
    (f g : ι → ℝ) (h : ∀ i, |f i| ≤ g i) :
    |∑ i ∈ s, w i * f i| ≤ ∑ i ∈ s, w i * g i := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

theorem pairedAverage (A : Axis C S)
    (D : Distribution C S F s a m) (G : Distribution C S F t b n)
    (sample : ∀ i j,
      |F (D.x i) - F (G.x j) - (A.q (D.x i)-A.q (G.x j))*F A.Q| ≤
      δ*(2.266+102*((a-A.p (D.x i))+(b-A.p (G.x j)))-100*⟪A.u (D.x i),A.u (G.x j)⟫)) :
    |m-n| ≤ δ*(2.266+102*((a-1)+(b-1))) := by
  have first (i) :
      |F (D.x i) - n - (A.q (D.x i)-A.q S)*F A.Q| ≤
      δ*(2.266+102*((a-A.p (D.x i))+(b-1))) := by
    have cross : ∑ j ∈ t, G.w j * ⟪A.u (D.x i), A.u (G.x j)⟫ = 0 := by
      have h := congrArg (fun y => ⟪A.u (D.x i), A.u y⟫) G.mean
      simp only [map_sum,map_smul,inner_sum,real_inner_smul_right,A.diag,inner_zero_right] at h
      exact h
    have h := averageAbs G.w G.nonneg t _ _ (sample i)
    simp only [mul_sub,mul_add,← mul_assoc, sum_sub_distrib,sum_add_distrib] at h
    simp only [mul_assoc] at h
    simp only [mul_left_comm (G.w _) δ, mul_left_comm (G.w _) (102:ℝ),
      mul_left_comm (G.w _) (100:ℝ), ← mul_sum, ← sum_mul, G.total,G.eval,G.linear,
      cross,A.top] at h
    simp [← sum_mul,G.linear,G.total] at h
    linarith only [h]
  have h := averageAbs D.w D.nonneg s _ _ first
  simp only [mul_sub,mul_add,← mul_assoc,sum_sub_distrib,sum_add_distrib] at h
  simp only [mul_assoc] at h
  simp only [mul_left_comm (D.w _) δ, mul_left_comm (D.w _) (102:ℝ),
    ← mul_sum, ← sum_mul, D.total,D.eval,D.linear,A.top] at h
  simp [← sum_mul,D.linear,D.total] at h
  linarith only [h]

theorem nearBound (sm : ∀ (t : ℝ) x, 0 ≤ t → C x → C (t • x))
    (add : ∀ x y, C x → C y → C (x+y)) (zero : C 0)
    (axes : ∀ x, C x → ‖x‖ = 1 → Nonempty (Axis C x)) : Near C := by
  classical
  intro F δ hd hom defect size I s t v hv eq unit mass
  have pos (r : Finset I) : C (∑ i ∈ r, v i) := by
    induction r using Finset.induction_on with
    | empty => simpa using zero
    | @insert i r hi ih => rw [sum_insert hi]; exact add _ _ (hv i) ih
  obtain ⟨A⟩ := axes _ (pos s) unit
  obtain ⟨D⟩ := normalize sm hom (pos s) unit s v hv rfl
  obtain ⟨G⟩ := normalize sm hom (pos s) unit t v hv eq.symm
  have ha := norm_sum_le s v
  have hb := norm_sum_le t v
  rw [unit] at ha
  rw [← eq,unit] at hb
  have h := pairedAverage (δ := δ) A D G (by
    intro i j
    have p := A.sample sm add hd hom defect size (D.positive i) (G.positive j)
      (by rw [D.size]; exact ha) (by rw [G.size]; exact hb)
      (by rw [D.size]; linarith) (by rw [G.size]; linarith)
    rwa [D.size,G.size] at p)
  apply h.trans
  nlinarith [mul_le_mul_of_nonneg_left mass hd, mul_le_mul_of_nonneg_left ha hd,
    mul_le_mul_of_nonneg_left hb hd]

end ConeStability.Two
