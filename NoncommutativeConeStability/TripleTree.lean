import NoncommutativeConeStability.EffectTrees

noncomputable section
namespace ConeStability.Triple
open Effects Finset

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop} {v : X → ℝ} {ε : ℝ}

private theorem merge (a : ConeData C E) (h : Defect E v ε)
    {x y z : X} (hx : C x) (hy : C y) (hz : C z) (he : E (x+y+z)) :
    |v (x+y+z) - (v x + v y + v z)| ≤ 2*ε := by
  have parts {p q : X} (hp : C p) (hq : C q) (e : E (p+q)) : E p ∧ E q := by
    have k := ((a.effects _).mp e).2
    have m := a.mono q p hq hp
    rw [add_comm] at m
    exact ⟨(a.effects _).mpr ⟨hp,(a.mono p q hp hq).trans k⟩,
      (a.effects _).mpr ⟨hq,m.trans k⟩⟩
  obtain ⟨exy,ez⟩ := parts (a.add _ _ hx hy) hz he
  obtain ⟨ex,ey⟩ := parts hx hy exy
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (h _ _ ex ey exy), abs_le.mp (h _ _ exy ez he)]

private theorem half (a : ConeData C E) (h : Defect E v ε)
    {x : X} {b r : ℝ} (he : E x) (hb : |v x - b| ≤ r) :
    E ((2:ℝ)⁻¹ • x) ∧ |v ((2:ℝ)⁻¹ • x) - b/2| ≤ (r+ε)/2 := by
  have e := scale_effect a he (show (2:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
  have eq : (2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • x = x := by
    rw [← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
  have d := h _ _ e e (by rwa [eq])
  rw [eq] at d
  refine ⟨e,abs_le.mpr ?_⟩
  constructor <;> linarith [abs_le.mp d,abs_le.mp hb]

variable {I : Type} [DecidableEq I]

theorem branches (a : ConeData C E) (h : Defect E v ε) (x : I → X)
    (k : ℕ) (s : Finset I) (size : s.card = 3 * 2^k)
    (hx : ∀ i ∈ s, C (x i) ∧ ‖x i‖ ≤ 1/3) :
    E (((2:ℝ)^k)⁻¹ • ∑ i ∈ s, x i) ∧
    |v (((2:ℝ)^k)⁻¹ • ∑ i ∈ s, x i) - (∑ i ∈ s, v (x i))/2^k| ≤ (2+2*k)*ε := by
  induction k generalizing s with
  | zero =>
    simp only [pow_zero,mul_one] at size
    obtain ⟨i,j,l,hij,hil,hjl,rfl⟩ := card_eq_three.mp size
    obtain ⟨pi,ni⟩ := hx i (by simp)
    obtain ⟨pj,nj⟩ := hx j (by simp)
    obtain ⟨pl,nl⟩ := hx l (by simp)
    have e : E (x i + x j + x l) := by
      refine (a.effects _).mpr ⟨a.add _ _ (a.add _ _ pi pj) pl,?_⟩
      linarith [norm_add_le (x i) (x j),norm_add_le (x i + x j) (x l)]
    simpa [hij,hil,hjl,add_assoc] using And.intro e (merge a h pi pj pl e)
  | succ k ih =>
    rw [pow_succ,← mul_assoc,mul_two] at size
    obtain ⟨t,sub,ht⟩ := exists_subset_card_eq (s := s) (n := 3*2^k) (by omega)
    have hu : (s \ t).card = 3*2^k := by rw [card_sdiff sub,size,ht,Nat.add_sub_cancel]
    obtain ⟨el,bl⟩ := ih (s \ t) hu (fun i hi => hx i (mem_sdiff.mp hi).1)
    obtain ⟨er,br⟩ := ih t ht (fun i hi => hx i (sub hi))
    obtain ⟨l,hl⟩ := half a h el bl
    obtain ⟨r,hr⟩ := half a h er br
    have e : E (((2:ℝ)^k)⁻¹ • ∑ i ∈ s \ t, x i) := el
    have eq : (2:ℝ)⁻¹ • (((2:ℝ)^k)⁻¹ • ∑ i ∈ s \ t, x i) +
        (2:ℝ)⁻¹ • (((2:ℝ)^k)⁻¹ • ∑ i ∈ t, x i) = ((2:ℝ)^(k+1))⁻¹ • ∑ i ∈ s, x i := by
      rw [← smul_add,← smul_add,sum_sdiff sub,smul_smul,pow_succ,mul_inv_rev]
    have total : E (((2:ℝ)^(k+1))⁻¹ • ∑ i ∈ s, x i) := by
      rw [← eq,← smul_add]
      obtain ⟨px,nx⟩ := (a.effects _).mp e
      obtain ⟨py,ny⟩ := (a.effects _).mp er
      apply scaled_member a (a.add _ _ px py) (by norm_num)
      exact (norm_add_le _ _).trans (by linarith)
    have d := h _ _ l r (by rwa [eq])
    rw [eq,pow_succ] at d
    refine ⟨total,abs_le.mpr ?_⟩
    rw [← sum_sdiff sub (f := fun i => v (x i)),add_div,pow_succ,← div_div,← div_div]
    push_cast
    constructor <;> linarith only [abs_le.mp d,abs_le.mp hl,abs_le.mp hr]

theorem tree (a : ConeData C E) (h : Defect E v ε) (x : I → X)
    (s : Finset I) (size : s.card = 36)
    (hx : ∀ i ∈ s, C (x i) ∧ ‖x i‖ ≤ 1/3)
    (total : E ((8:ℝ)⁻¹ • ∑ i ∈ s, x i)) :
    |v ((8:ℝ)⁻¹ • ∑ i ∈ s, x i) - (∑ i ∈ s, v (x i))/8| ≤ 25/2*ε := by
  have block (t : Finset I) (sub : t ⊆ s) (ht : t.card = 12) :
      C ((8:ℝ)⁻¹ • ∑ i ∈ t, x i) ∧
      |v ((8:ℝ)⁻¹ • ∑ i ∈ t, x i) - (∑ i ∈ t, v (x i))/8| ≤ 7/2*ε := by
    obtain ⟨e,b⟩ := branches a h x 2 t ht (fun i hi => hx i (sub hi))
    obtain ⟨p,q⟩ := half a h e b
    rw [smul_smul] at p q
    rw [div_div] at q
    rw [show (2:ℝ)⁻¹ * (2^2)⁻¹ = (8:ℝ)⁻¹ by norm_num] at p q
    rw [show (2:ℝ)^2 * 2 = 8 by norm_num] at q
    push_cast at q
    exact ⟨((a.effects _).mp p).1,by linarith only [q]⟩
  obtain ⟨t,st,ht⟩ := exists_subset_card_eq (s := s) (n := 12) (by omega)
  have rest : (s \ t).card = 24 := by rw [card_sdiff st,size,ht]
  obtain ⟨u,su,hu⟩ := exists_subset_card_eq (s := s \ t) (n := 12) (by omega)
  have last : ((s \ t) \ u).card = 12 := by rw [card_sdiff su,rest,hu]
  obtain ⟨pt,bt⟩ := block t st ht
  obtain ⟨pu,bu⟩ := block u (su.trans sdiff_subset) hu
  obtain ⟨pl,bl⟩ := block _ (sdiff_subset.trans sdiff_subset) last
  have d := merge a h pl pu pt (by rwa [← smul_add,sum_sdiff su,← smul_add,sum_sdiff st])
  rw [← smul_add,sum_sdiff su,← smul_add,sum_sdiff st] at d
  rw [← sum_sdiff st (f := fun i => v (x i)),← sum_sdiff su (f := fun i => v (x i))]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp d,abs_le.mp bt,abs_le.mp bu,abs_le.mp bl]

end ConeStability.Triple
