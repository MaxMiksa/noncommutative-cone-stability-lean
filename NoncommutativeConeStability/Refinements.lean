import NoncommutativeConeStability.Effects
import NoncommutativeConeStability.Outer

noncomputable section
namespace ConeStability
open Finset Effects

theorem allocation {I J : Type} [Fintype J]
    (a : I → ℝ) (b : J → I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j i, 0 ≤ b j i)
    (s : Finset I) (hs : s.Nonempty) (support : ∀ i, i ∈ s ↔ 0 < a i) :
    (∃ t : J → ℝ, (∀ j, 0 ≤ t j) ∧ (∑ j, t j = 1) ∧
      ∀ j i, t j*a i ≤ b j i) ↔ 1 ≤ ∑ j, s.inf' hs (fun i => b j i/a i) := by
  classical
  let m := fun j => s.inf' hs (fun i => b j i/a i)
  have hm (j) : 0 ≤ m j :=
    le_inf' hs (fun i => b j i/a i) (fun i _ => div_nonneg (hb j i) (ha i))
  constructor
  · rintro ⟨t,_,eq,h⟩
    rw [← eq]
    apply sum_le_sum
    intro j _
    apply le_inf'
    intro i hi
    exact (le_div_iff₀ ((support i).mp hi)).mpr (h j i)
  · intro h
    let L := ∑ j, m j
    have hl : 1 ≤ L := h
    have hp : 0 < L := by linarith
    refine ⟨fun j => m j/L,fun j => div_nonneg (hm j) hp.le,?_,?_⟩
    · rw [← sum_div]
      exact div_self hp.ne'
    intro j i
    rcases (ha i).eq_or_lt with e|e
    · rw [← e,mul_zero]; exact hb j i
    apply (le_div_iff₀ e).mp
    exact (div_le_self (hm j) hl).trans (inf'_le _ ((support i).mpr e))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {C E : X → Prop} {F : X → ℝ}

theorem residualCost (d : ConeData C E)
    (hom : Homogeneous C F)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ ‖x+y‖)
    {x y : X} (hx : C x) (b : Fin 3 → X) (t : Fin 3 → ℝ)
    (ht : ∀ j, 0 ≤ t j) (mass : ∑ j, t j = 1)
    (sumEq : ∑ j, b j = x+y) (res : ∀ j, C (b j - t j • x)) :
    let r := fun j => b j - t j • x
    |F x+F y-∑ j, F (b j)| ≤ (∑ j, ‖b j‖) + ‖y‖ +
      min ‖r 0+r 1‖ (min ‖r 0+r 2‖ ‖r 1+r 2‖) := by
  let r := fun j => b j - t j • x
  have eq : ∑ j, r j = y := by
    unfold r
    rw [sum_sub_distrib,sumEq,← Finset.sum_smul,mass,one_smul,add_sub_cancel_left]
  have col (j) : |F (b j)-t j*F x-F (r j)| ≤ ‖b j‖ := by
    have h := defect _ _ (d.scale _ _ (ht j) hx) (res j)
    rw [add_sub_cancel,hom _ _ (ht j) hx] at h
    exact h
  have h := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => col i)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,mass,one_mul] at h
  have bound (i j k : Fin 3) (e : r i + r j + r k = y)
      (f : F (r i)+F (r j)+F (r k) = ∑ j, F (r j)) :
      |F x+F y-∑ j, F (b j)| ≤ (∑ j, ‖b j‖)+‖y‖+‖r i+r j‖ := by
    have l := defect _ _ (show C (r i) from res i) (show C (r j) from res j)
    have u := defect _ _ (d.add _ _ (res i) (res j)) (res k)
    change |F (r i+r j+r k)-F (r i+r j)-F (r k)| ≤ ‖r i+r j+r k‖ at u
    rw [e] at u
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h,abs_le.mp l,abs_le.mp u,f]
  rw [Fin.sum_univ_three] at eq
  dsimp only
  rw [← sub_le_iff_le_add']
  apply le_min
  · linarith only [bound 0 1 2 eq (Fin.sum_univ_three (fun i => F (r i))).symm]
  apply le_min
  · linarith only [bound 0 2 1 (by rw [add_right_comm]; exact eq)
      (by rw [Fin.sum_univ_three,add_right_comm])]
  · linarith only [bound 1 2 0 (by rw [add_comm,← add_assoc]; exact eq)
      (by rw [Fin.sum_univ_three,add_comm (F (r 1)+_),← add_assoc])]

theorem largeRow {x y : X} (d : ConeData C E)
    (hom : Homogeneous C F)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ ‖x+y‖)
    (hx : C x) (b : Fin 3 → X) (t : Fin 3 → ℝ)
    (ht : ∀ j, 0 ≤ t j) (mass : ∑ j, t j = 1)
    (sumEq : ∑ j, b j = x+y) (res : ∀ j, C (b j - t j • x))
    (big : ‖y‖ ≤ ‖x‖) :
    |F x+F y-∑ j, F (b j)| ≤ ‖x‖+‖y‖+∑ j, ‖b j‖ := by
  let r := fun j => b j - t j • x
  have eq : ∑ j, r j = y := by
    unfold r
    rw [sum_sub_distrib,sumEq,← Finset.sum_smul,mass,one_smul,add_sub_cancel_left]
  rw [Fin.sum_univ_three] at eq
  have le := d.mono _ _ (d.add _ _ (res 0) (res 1)) (res 2)
  change ‖r 0+r 1‖ ≤ ‖r 0+r 1+r 2‖ at le
  rw [eq] at le
  have h := residualCost d hom defect hx b t ht mass sumEq res
  dsimp only at h
  apply h.trans
  have p := min_le_left ‖r 0+r 1‖ (min ‖r 0+r 2‖ ‖r 1+r 2‖)
  unfold r at *
  linarith

/-- A single linear predictor for all unit leaves near the same norm-one
positive element. This is stronger than the corresponding relation bound. -/
theorem nearCommon (d : ConeData C E) {u : X} (o : OrderUnit C u)
    {P : X} (cp : C P) (np : ‖P‖ = 1)
    {K η : ℝ} (hk : 0 ≤ K) (he : 0 ≤ η) (bound : ConeBound C K)
    (hom : Homogeneous C F)
    (defect : ∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ ‖x+y‖) :
    ∃ f : X →ₗ[ℝ] ℝ, ∀ x, C x → ‖x-P‖ ≤ η →
      |F x-f x| ≤ 1+η+2*K*η+K*η*(1+η) := by
  obtain ⟨l,hl⟩ := bound F 1 zero_le_one hom (by simpa using defect)
  obtain ⟨r,hr,hrp⟩ := exists_dual_vector ℝ P (by intro h; simp [h] at np)
  rw [np] at hrp
  let W := P + η • u
  let G := fun x => F x - l x
  have cw := d.add _ _ cp (d.scale η _ he (((d.effects _).mp (interval_of_unit d o).unit).1))
  have nu : ‖η • u‖ = η := by rw [norm_smul,Real.norm_of_nonneg he,o.norm,mul_one]
  have nw : ‖W‖ ≤ 1+η := by unfold W; simpa only [np,nu] using norm_add_le P (η • u)
  have hg (x : X) (hx : C x) : |G x| ≤ K*‖x‖ := by simpa only [G,mul_one] using hl x hx
  have gw := (hg W cw).trans (mul_le_mul_of_nonneg_left nw hk)
  refine ⟨l + G W • r.toLinearMap,fun x hx close => ?_⟩
  have gx : |G x-G W| ≤ 1+η+2*K*η := by
    have eq : W-x = η • u - (x-P) := by unfold W; abel
    have cx : C (W-x) := eq.symm ▸ ((o.ball _ _).mp close).2
    have nx : ‖W-x‖ ≤ 2*η := by rw [eq]; linarith [norm_sub_le (η • u) (x-P)]
    have h := defect x _ hx cx
    rw [add_sub_cancel] at h
    have t := (hg _ cx).trans (mul_le_mul_of_nonneg_left nx hk)
    unfold G at t ⊢
    rw [map_sub] at t
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h,abs_le.mp t,nw]
  have rx := r.le_opNorm (x-P)
  rw [hr,one_mul,map_sub,hrp,Real.norm_eq_abs] at rx
  have m := mul_le_mul gw (rx.trans close) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at m
  change |F x - (l x + G W * r x)| ≤ _
  have eq : F x - (l x + G W * r x) = G x - G W - G W * (r x - 1) := by
    dsimp only [G]
    ring
  rw [eq]
  exact (abs_sub _ _).trans ((add_le_add gx m).trans_eq (by ring))

end ConeStability
