import NoncommutativeConeStability.SpikeExtension

noncomputable section
namespace ConeStability.Spike

theorem balance :
    (2 : ℝ) • leaf 0 + (2 : ℝ) • leaf 1 + (3 : ℝ) • leaf 2 =
    (2 : ℝ) • flipPoint (leaf 0) + (2 : ℝ) • flipPoint (leaf 1) +
    (3 : ℝ) • flipPoint (leaf 2) := by
  funext j
  have h : 2 * (digits 0 j : ℝ) + 2 * digits 1 j + 3 * digits 2 j =
      2 * digits 0 (swapIndex j) + 2 * digits 1 (swapIndex j) + 3 * digits 2 (swapIndex j) := by
    exact_mod_cast (by decide : ∀ k, 2 * digits 0 k + 2 * digits 1 k + 3 * digits 2 k =
      2 * digits 0 (swapIndex k) + 2 * digits 1 (swapIndex k) + 3 * digits 2 (swapIndex k)) j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,flipPoint,leaf]
  linarith

theorem sixValues {F : Space → ℝ} {K c : ℝ} (l : Space →ₗ[ℝ] ℝ)
    (hl : ∀ x, 0 ≤ x → |F x - l x| ≤ K * ‖x‖)
    (pos : ∀ i, F (leaf i) = c) (neg : ∀ i, F (flipPoint (leaf i)) = -c) : c ≤ K := by
  have r (i : Fin 3) : c - l (leaf i) ≤ K := by
    simpa only [leafNorm,pos,mul_one] using (abs_le.mp (hl _ (leafPos i))).2
  have s (i : Fin 3) : -K ≤ -c - l (flipPoint (leaf i)) := by
    simpa only [flipNorm,leafNorm,neg,mul_one] using (abs_le.mp (hl _ (flipPos (leafPos i)))).1
  have e := congrArg l balance
  simp only [map_add,map_smul,smul_eq_mul] at e
  linarith only [e,r 0,r 1,r 2,s 0,s 1,s 2]

theorem fiveCone {G : Space → ℝ} (b : Background G) {K : ℝ}
    (hk : ConeBound (fun x : Space => 0 ≤ x) K) : 800437/799904 ≤ K := by
  obtain ⟨l,hl⟩ := hk (extend G) cost (by norm_num) (extendScale b) (extendDefect b)
  have pos (i : Fin 3) : extend G (leaf i) = peak := by
    rw [valueRay (show Ray (leaf i) from ⟨i,by rw [leafNorm,one_smul]⟩),leafNorm,mul_one]
  have neg (i : Fin 3) : extend G (flipPoint (leaf i)) = -peak := by
    rw [extendOdd b (leafPos i),pos]
  have h := sixValues l hl pos neg
  unfold peak cost gain at h
  linarith

end ConeStability.Spike
