import NoncommutativeConeStability.Shift

noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports
open Center Expanders Effects
variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {C E : X → Prop} {v : X → ℝ} {ε B T : ℝ}
variable (d : ConeData C E) (hd : Defect E v ε)

include d in
theorem groupNorm (x : I → X) (s : Finset I) (b : ℝ)
    (hx : ∀ i, C (x i) ∧ ‖x i‖ ≤ b) (h : s.card * b ≤ 1) : E (∑ i ∈ s, x i) := by
  apply (d.effects _).mpr
  refine ⟨coneSum d s x (fun i => (hx i).1), ?_⟩
  have p := (norm_sum_le s x).trans (sum_le_sum (fun i _ => (hx i).2))
  rw [sum_const,nsmul_eq_mul] at p
  exact p.trans h

include d hd in
theorem three (x : I → X) (s : Finset I) (hs : s.card = 3)
    (hx : ∀ i, C (x i) ∧ ‖x i‖ ≤ 1/3) :
    |v (∑ i ∈ s, x i) - ∑ i ∈ s, v (x i)| ≤ 2*ε := by
  classical
  have whole := groupNorm d x s _ hx (by rw [hs]; norm_num)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hs
  have one (i) := (d.effects _).mpr (show C (x i) ∧ ‖x i‖ ≤ 1 from
    ⟨(hx i).1,(hx i).2.trans (by norm_num)⟩)
  have two := groupNorm d x {b,c} _ hx (by simp [bc]; norm_num)
  simp [ab,ac,bc] at whole two ⊢
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (hd _ _ (one b) (one c) two),
    abs_le.mp (hd _ _ (one a) two whole)]

include d hd in
theorem six (x : I → X) (s : Finset I) (hs : s.card = 6)
    (hx : ∀ i, C (x i) ∧ ‖x i‖ ≤ 1/6) :
    E (∑ i ∈ s, x i) ∧
    |v (∑ i ∈ s, x i) - ∑ i ∈ s, v ((2:ℝ) • x i)/2| ≤ 4*ε := by
  classical
  have whole := groupNorm d x s _ hx (by rw [hs]; norm_num)
  have doubled (i) : C ((2:ℝ) • x i) ∧ ‖(2:ℝ) • x i‖ ≤ 1/3 := by
    refine ⟨d.scale _ _ (by norm_num) (hx i).1,?_⟩
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [(hx i).2]
  have half (t : Finset I) (ht : t.card = 3) :
      E (∑ i ∈ t, x i) ∧
      |v (∑ i ∈ t, x i) - ∑ i ∈ t, v ((2:ℝ) • x i)/2| ≤ 3/2*ε := by
    have h := groupNorm d x t _ hx (by rw [ht];norm_num)
    have h' := groupNorm d _ t _ doubled (by rw [ht];norm_num)
    have a := three d hd _ t ht doubled
    rw [← smul_sum,two_smul] at h' a
    rw [← sum_div]
    refine ⟨h,abs_le.mpr ?_⟩
    constructor <;> linarith only [abs_le.mp (hd _ _ h h h'),abs_le.mp a]
  obtain ⟨t,sub,ht⟩ := exists_subset_card_eq (s := s) (n := 3) (by omega)
  obtain ⟨l,hl⟩ := half (s \ t) (by rw [card_sdiff sub,hs,ht])
  obtain ⟨r,hr⟩ := half t ht
  have q := hd _ _ l r (by rwa [sum_sdiff sub])
  rw [sum_sdiff sub] at q
  refine ⟨whole,?_⟩
  rw [← sum_sdiff sub (f := fun i => v ((2:ℝ) • x i)/2)]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp q,abs_le.mp hl,abs_le.mp hr]

include d hd in
theorem sixScaled (ht : 1 ≤ T) (x : I → X) (s : Finset I) (hs : s.card = 6)
    (hx : ∀ i, C (x i) ∧ ‖x i‖ ≤ 2*(T/12)) :
    E (T⁻¹ • ∑ i ∈ s, x i) ∧
    |v (T⁻¹ • ∑ i ∈ s, x i) - ∑ i ∈ s, v ((2:ℝ) • T⁻¹ • x i)/2| ≤ 4*ε := by
  have hp : 0 < T := by linarith
  rw [smul_sum]
  apply six d hd _ s hs
  intro i
  refine ⟨d.scale _ _ (inv_nonneg.mpr hp.le) (hx i).1,?_⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp]
  linarith [(hx i).2]

include d hd in
theorem costPair (he : 0 ≤ ε) (hb : ∀ x, E x → |v x| ≤ B)
    (ht : 1 ≤ T) {x P N : X} (hx : E x) {b t a c : ℝ} (bs : |b| = 1)
    (ts : |t| = 1 ∨ t = 0) (eq : P - N = b • (t • x))
    (p : E (T⁻¹ • P) ∧ |v (T⁻¹ • P) - a| ≤ 4*ε)
    (n : E (T⁻¹ • N) ∧ |v (T⁻¹ • N) - c| ≤ 4*ε) :
    |t * v x - T * (b * (a-c))| ≤ (10*T+1)*ε := by
  have hp : 0 < T := by linarith
  have hy := scale_effect d hx (show T⁻¹ ∈ Set.Icc (0:ℝ) 1 from
    ⟨(inv_pos.mpr hp).le, inv_le_one_of_one_le₀ ht⟩)
  have rel : T⁻¹ • P - T⁻¹ • N = (b*t) • (T⁻¹ • x) := by
    rw [← smul_sub,eq,← mul_smul b t,smul_comm T⁻¹]
  have step : |v (T⁻¹ • P) - v (T⁻¹ • N) - b*t*v (T⁻¹ • x)| ≤ ε := by
    rcases ts with u|u
    · have e : |b*t| = 1 := by rw [abs_mul,bs,u,one_mul]
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e with z|z
      · rw [z,one_smul] at rel
        have g := sub_eq_iff_eq_add'.mp rel
        rw [z,one_mul,g]
        exact hd _ _ n.1 hy (by rw [← g]; exact p.1)
      · rw [z,neg_one_smul,show ∀ a b c : X, a - b = -c ↔ b - a = c from fun a b c => by rw [← neg_inj,neg_sub,neg_neg]] at rel
        have g := sub_eq_iff_eq_add'.mp rel
        have h := hd _ _ p.1 hy (by rw [← g]; exact n.1)
        rw [← g] at h
        rw [z]
        apply abs_le.mpr
        constructor <;> linarith [abs_le.mp h]
    · rw [u,mul_zero,zero_smul,sub_eq_zero] at rel
      simpa [rel,u] using he
  have rest : |b*t*(T*v (T⁻¹ • x)-v x)| ≤ (T+1)*ε := by
    rw [abs_mul,abs_mul,bs,one_mul]
    rcases ts with u|u
    · rw [u,one_mul]; exact restoreScale d hd he hb hx ht
    · simp only [u,abs_zero,zero_mul]; positivity
  have sq : b^2=1 := by rw [← sq_abs,bs,one_pow]
  rw [← one_mul |t * v x - T * (b * (a-c))|,← bs,← abs_mul,bs,
    show b * (t*v x-T*(b*(a-c))) = b*t*v x-T*(a-c) by
      linear_combination -T*(a-c)*sq]
  have cost : |a-c-b*t*v (T⁻¹ • x)| ≤ 9*ε := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp step,abs_le.mp p.2,abs_le.mp n.2]
  have w := mul_le_mul_of_nonneg_left (abs_le.mp cost).1 hp.le
  have z := mul_le_mul_of_nonneg_left (abs_le.mp cost).2 hp.le
  apply abs_le.mpr
  constructor <;> linarith only [w,z,abs_le.mp rest]

end ConeStability.Ports
