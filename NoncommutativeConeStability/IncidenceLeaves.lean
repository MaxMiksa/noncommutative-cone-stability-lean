import NoncommutativeConeStability.Incidence

noncomputable section
namespace ConeStability.Incidence
open Finset

variable {α β I : Type} [Fintype α] [Fintype β] [Fintype I]

theorem retract {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : X → Prop} {E : Y → Prop}
    (J : X →ₗ[ℝ] Y) (R : Y →ₗ[ℝ] X)
    (hJ : ∀ x, C x → E (J x)) (hR : ∀ y, E y → C (R y))
    (j : ∀ x, ‖J x‖ ≤ ‖x‖) (r : ∀ y, ‖R y‖ ≤ ‖y‖)
    (idJR : ∀ x, R (J x) = x) {K : ℝ} (hk : ConeBound E K) : ConeBound C K := by
  intro F δ hd hom defect
  obtain ⟨l,hl⟩ := hk (fun y => F (R y)) δ hd
    (fun t y ht hy => by dsimp only; rw [map_smul,hom t _ ht (hR y hy)])
    (fun y z hy hz => by
      dsimp only
      rw [map_add]
      apply (defect _ _ (hR y hy) (hR z hz)).trans
      rw [← map_add]
      exact mul_le_mul_of_nonneg_left (r _) hd)
  refine ⟨l.comp J, fun x hx => ?_⟩
  have he : ‖J x‖ = ‖x‖ := le_antisymm (j _) (by simpa [idJR] using r (J x))
  simpa only [idJR,he,LinearMap.comp_apply] using hl (J x) (hJ x hx)

abbrev ClassicalBound (α : Type) [Fintype α] :=
  ConeBound (fun x : α → ℝ => 0 ≤ x)

def restrict (e : α → β) : (β → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun x := x ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictNorm (e : α → β) (x : β → ℝ) : ‖restrict e x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x (e i)

theorem dimension [Nonempty α] (hc : Fintype.card α ≤ Fintype.card β)
    {K : ℝ} (hk : ClassicalBound β K) : ClassicalBound α K := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let p := Function.invFun e
  have hp : Function.LeftInverse p e := Function.leftInverse_invFun e.injective
  refine retract (restrict p) (restrict e) (fun _ hx a => hx (p a))
    (fun _ hx a => hx (e a)) (restrictNorm p) (restrictNorm e) ?_ hk
  intro x
  exact funext fun i => congrArg x (hp i)

variable [DecidableEq I] {D : α → Finset I} {n : ℕ}

def block (D : α → Finset I) (i : I) : α → ℝ := fun a => if i ∈ D a then 1 else 0

def other (D : α → Finset I) (b : ℝ) (i : I) : α → ℝ := 1 - b • block D i

omit [Fintype I] in
theorem blockUnit (D : α → Finset I) (i : I) : 0 ≤ block D i ∧ ‖block D i‖ ≤ 1 := by
  constructor
  · intro a
    simp [block]
    split <;> norm_num
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro a
    unfold block
    split <;> simp

omit [Fintype I] in
theorem otherUnit (D : α → Finset I) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (i : I) :
    0 ≤ other D b i ∧ ‖other D b i‖ ≤ 1 := by
  have h (a : α) : 0 ≤ other D b i a ∧ other D b i a ≤ 1 := by
    simp only [other,Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,block]
    split <;> constructor <;> linarith
  refine ⟨fun a => (h a).1,(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_⟩
  rw [Real.norm_of_nonneg (h a).1]
  exact (h a).2

omit [Fintype I] in
theorem blockHigh (h : Meets D n) (hn : 1 ≤ n) (i : I) :
    1 ≤ level D n (block D i) := by
  apply below h {i} (by simpa using hn)
  intro a ha
  simp [block,singleton_subset_iff.mp ha]

theorem otherLow (h : Meets D (n+1)) (b : ℝ) (i : I) :
    level D n (other D b i) ≤ 1-b := by
  obtain ⟨S,hs,u⟩ := attained (h.down (Nat.le_succ n)) (other D b i)
  obtain ⟨a,ha⟩ := h (insert i S) ((card_insert_le ..).trans (Nat.succ_le_succ hs))
  have hi := ha (mem_insert_self i S)
  have ha' : S ⊆ D a := (subset_insert i S).trans ha
  simpa [other,block,hi] using u a ha'

theorem leafComparison [Nonempty α] [Nonempty I] {k : ℕ} (reg : ∀ a, (D a).card = k)
    {b A B E : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hm : 0 ≤ (Fintype.card I : ℝ) - b*k)
    (F : (α → ℝ) → ℝ)
    (hi : ∀ i, A ≤ F (block D i)) (lo : ∀ i, F (other D b i) ≤ B)
    (l : (α → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ x, 0 ≤ x → |F x - l x| ≤ E * ‖x‖) :
    ((Fintype.card I : ℝ) - b*k) * (A-E) ≤ k * (B+E) := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := I))
  have hkd : 0 ≤ E := by
    have hp : 0 < ‖(1 : α → ℝ)‖ := norm_pos_iff.mpr one_ne_zero
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans
      (hl 1 (fun _ => zero_le_one))) hp
  have lower (i : I) : A-E ≤ l (block D i) := by
    obtain ⟨h0,h1⟩ := blockUnit D i
    linarith [hi i,(abs_le.mp (hl _ h0)).2,mul_le_mul_of_nonneg_left h1 hkd]
  have upper (i : I) : l (other D b i) ≤ B+E := by
    obtain ⟨h0,h1⟩ := otherUnit D hb hb' i
    linarith [lo i,(abs_le.mp (hl _ h0)).1,mul_le_mul_of_nonneg_left h1 hkd]
  have s : ∑ i, block D i = (k : ℝ) • (1 : α → ℝ) := by
    funext a
    simp [sum_apply,block,sum_boole,reg]
  have t : ∑ i, other D b i = (N-b*k) • (1 : α → ℝ) := by
    simp only [other,sum_sub_distrib,← smul_sum,s,sum_const,card_univ]
    rw [smul_smul,sub_smul]
    funext a
    simp [N]
  have u := sum_le_sum (s := univ) (fun i _ => lower i)
  have v := sum_le_sum (s := univ) (fun i _ => upper i)
  rw [← map_sum,s,map_smul,sum_const,card_univ,nsmul_eq_mul,smul_eq_mul] at u
  rw [← map_sum,t,map_smul,sum_const,card_univ,nsmul_eq_mul,smul_eq_mul] at v
  apply le_of_mul_le_mul_left _ hN
  dsimp [N] at *
  linarith only [mul_le_mul_of_nonneg_left u hm,
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) k)]

theorem certificate [Nonempty α] [Nonempty I] {k : ℕ} (reg : ∀ a, (D a).card = k)
    {b A B δ K : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hd : 0 ≤ δ)
    (hm : 0 ≤ (Fintype.card I : ℝ) - b*k)
    (F : (α → ℝ) → ℝ)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → 0 ≤ x → F (t • x) = t * F x)
    (defect : ∀ x y, 0 ≤ x → 0 ≤ y → |F (x+y)-F x-F y| ≤ δ * ‖x+y‖)
    (hi : ∀ i, A ≤ F (block D i)) (lo : ∀ i, F (other D b i) ≤ B)
    (hk : ClassicalBound α K) :
    ((Fintype.card I : ℝ) - b*k) * (A-K*δ) ≤ k * (B+K*δ) := by
  obtain ⟨l,hl⟩ := hk F δ hd hom defect
  exact leafComparison reg hb hb' hm F hi lo l hl

end ConeStability.Incidence
