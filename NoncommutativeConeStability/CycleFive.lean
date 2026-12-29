import NoncommutativeConeStability.CycleAverage

noncomputable section
namespace ConeStability.Diagonal.Cycle
open Finset

theorem enumerate {ι : Type} (s : Finset ι) (hs : s.card = 3) :
    ∃ u : Fin 3 → ι, (∀ i, u i ∈ s) ∧
      ∀ (A : Type) [AddCommMonoid A] (f : ι → A), ∑ i, f (u i) = ∑ i ∈ s, f i := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hs
  refine ⟨![i,j,k],?_,?_⟩
  · intro l
    fin_cases l <;> simp
  intro A inst f
  simp [Fin.sum_univ_three,hij,hik,hjk,add_assoc]

private theorem combine {a b m n s δ z : ℝ} (hd : 0 ≤ δ)
    (ha : s ≤ a) (hb : s ≤ b) (hm : a ≤ 3*m) (hn : b ≤ 3*n)
    (tree : z ≤ δ*(2*s + a+b-m-n))
    (cyc : 3*z ≤ 2*δ*(16*max m n-s)) :
    z ≤ 173/105 * δ * (a+b) := by
  have u : max m n + s/3 ≤ m+n := by
    rw [max_def]
    split <;> linarith
  linarith only [tree,cyc,mul_le_mul_of_nonneg_left u hd,
    mul_le_mul_of_nonneg_left ha hd,mul_le_mul_of_nonneg_left hb hd]

theorem balancedFive (F : Vec 5 → ℝ) (δ : ℝ) (hd : 0 ≤ δ) (df : Defect F δ) :
    Balanced F δ (173/105) := by
  intro ι s t v hv hs ht eq
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => ‖v i‖) (card_pos.mp (by omega))
  obtain ⟨j,hj,hn⟩ := t.exists_max_image (fun i => ‖v i‖) (card_pos.mp (by omega))
  refine combine (s := ‖∑ i ∈ s, v i‖) (m := ‖v i‖) (n := ‖v j‖) hd
    (norm_sum_le s v) (by rw [eq]; exact norm_sum_le t v) ?_ ?_ ?_ ?_
  · simpa [hs] using sum_le_card_nsmul s (fun i => ‖v i‖) ‖v i‖ hm
  · simpa [ht] using sum_le_card_nsmul t (fun i => ‖v i‖) ‖v j‖ hn
  · have a := tripleTree hd df v hv s hs i hi
    have b := tripleTree hd df v hv t ht j hj
    rw [← eq] at b
    rw [abs_le] at a b ⊢
    constructor <;> linarith only [a,b]
  obtain ⟨x,hx,ex⟩ := enumerate s hs
  obtain ⟨y,hy,ey⟩ := enumerate t ht
  have h := cycleBound hd df (fun k => v (x k)) (fun k => v (y k))
    (fun k => hv _) (fun k => hv _) (by rw [ex _ v,ey _ v,eq]) (max ‖v i‖ ‖v j‖)
    (fun k => (hm _ (hx k)).trans (le_max_left _ _))
    (fun k => (hn _ (hy k)).trans (le_max_right _ _))
  rw [ex _ v,ex _ (fun k => F (v k)),ey _ (fun k => F (v k))] at h
  exact h

end ConeStability.Diagonal.Cycle

namespace ConeStability.Diagonal

theorem upperFive : ConeBound (fun x : Fin 5 → ℝ => 0 ≤ x) (173/105) :=
  Cycle.ofBalanced (by norm_num) Cycle.balancedFive

end ConeStability.Diagonal
