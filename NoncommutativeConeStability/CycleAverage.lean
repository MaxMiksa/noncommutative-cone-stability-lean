import NoncommutativeConeStability.CycleMerge
import NoncommutativeConeStability.CycleExcess

noncomputable section
namespace ConeStability.Diagonal.Cycle
open Finset

variable {F : Vec 5 → ℝ} {δ : ℝ}

private theorem average (hd : 0 ≤ δ) (df : Defect F δ)
    (x y : Fin 3 → Vec 5) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (eq : ∑ i, x i = ∑ i, y i) (r : Fin 3 → Fin 3 → ℝ) (M : ℝ)
    (ux : ∀ i, ‖x i‖ ≤ M) (uy : ∀ i, ‖y i‖ ≤ M) (lo : ∀ i j, M ≤ r i j)
    (hi : ∀ i j k, (∑ l, x l) k - x i k - y j k ≤ r i j) :
    3 * |(∑ i, F (x i)) - ∑ i, F (y i)| ≤ 2*δ*(∑ i, ∑ j, r i j) := by
  simp only [Fin.sum_univ_three,Pi.add_apply] at eq hi ⊢
  have a (j : Fin 3) := (ux 0).trans (lo 1 j)
  have b (j : Fin 3) := (ux 1).trans (lo 2 j)
  have c (j : Fin 3) := (ux 2).trans (lo 0 j)
  have d (i j l : Fin 3) := (uy l).trans (lo i j)
  have u (j : Fin 3) (k : Fin 5) : x 0 k + x 2 k - y j k ≤ r 1 j := by
    linarith only [hi 1 j k]
  have v (j : Fin 3) (k : Fin 5) : x 1 k + x 0 k - y j k ≤ r 2 j := by
    linarith only [hi 2 j k]
  have w (j : Fin 3) (k : Fin 5) : x 2 k + x 1 k - y j k ≤ r 0 j := by
    linarith only [hi 0 j k]
  have p := merge hd df (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) eq
    (a 2) (d 1 2 0) (u 2) (b 0) (d 2 0 1) (v 0) (c 1) (d 0 1 2) (w 1)
  have q := merge hd df (hx 0) (hx 1) (hx 2) (hy 1) (hy 2) (hy 0)
    (by rw [eq,add_assoc,add_comm (y 0)])
    (a 0) (d 1 0 1) (u 0) (b 1) (d 2 1 2) (v 1) (c 2) (d 0 2 0) (w 2)
  have t := merge hd df (hx 0) (hx 1) (hx 2) (hy 2) (hy 0) (hy 1)
    (by rw [eq,add_assoc (y 2),add_comm (y 2)])
    (a 1) (d 1 1 2) (u 1) (b 2) (d 2 2 0) (v 2) (c 0) (d 0 0 1) (w 0)
  rw [add_comm (F (y 1)+_) (F (y 0)),← add_assoc (F (y 0))] at q
  rw [add_assoc (F (y 2)),add_comm (F (y 2))] at t
  linarith only [p,q,t]

theorem cycleBound (hd : 0 ≤ δ) (df : Defect F δ)
    (x y : Fin 3 → Vec 5) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (eq : ∑ i, x i = ∑ i, y i) (M : ℝ)
    (ux : ∀ i, ‖x i‖ ≤ M) (uy : ∀ i, ‖y i‖ ≤ M) :
    3 * |(∑ i, F (x i)) - ∑ i, F (y i)| ≤ 2*δ*(16*M - ‖∑ i, x i‖) := by
  let S := ∑ i, x i
  let e := fun (i j : Fin 3) (k : Fin 5) => excess (S k) M (x i k) (y j k)
  let r := fun i j => M + ∑ k, e i j k
  have nn (i j k) : 0 ≤ e i j k := le_max_right _ _
  have lo (i j) : M ≤ r i j := le_add_of_nonneg_right (sum_nonneg fun k _ => nn i j k)
  have hi (i j k) : S k - x i k - y j k ≤ r i j := by
    have u : S k - x i k - y j k - M ≤ e i j k := le_max_left _ _
    dsimp only [r]
    linarith only [u,single_le_sum (f := e i j) (fun l _ => nn i j l) (mem_univ k)]
  refine (average hd df x y hx hy eq r M ux uy lo hi).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let g := fun k => ∑ i, ∑ j, e i j k
  have bound (k) : g k ≤ min M (3*M - S k) := by
    apply excessTotal (fun i => x i k) (fun i => y i k)
    · simp [S,sum_apply]
    · simp [S,eq,sum_apply]
    · exact fun i => (coord _ k).trans (ux i)
    · exact fun i => (coord _ k).trans (uy i)
    · exact fun i => hx i k
    · exact fun i => hy i k
  obtain ⟨k,hk⟩ := peak S (sum_nonneg fun i _ => hx i)
  have z : ∑ l ∈ univ.erase k, g l ≤ 4*M := by
    have a := sum_le_card_nsmul (univ.erase k) g M
      (fun l _ => (bound l).trans (min_le_left _ _))
    simpa [card_erase_of_mem (mem_univ k)] using a
  have tot : ∑ l, g l ≤ 7*M - ‖S‖ := by
    rw [← add_sum_erase univ g (mem_univ k)]
    linarith only [z,hk,(bound k).trans (min_le_right _ _)]
  have perm : ∑ i, ∑ j, ∑ k, e i j k = ∑ k, g k := by
    unfold g
    rw [sum_comm (f := fun k i => ∑ j, e i j k)]
    exact sum_congr rfl fun i _ => sum_comm
  unfold r
  simp only [sum_add_distrib,perm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ ≤ 16*M - ‖S‖
  norm_num
  linarith only [tot]

end ConeStability.Diagonal.Cycle
