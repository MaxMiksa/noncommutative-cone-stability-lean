import NoncommutativeConeStability.EffectTrees

open Finset
namespace ConeStability.Effects
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop} {v : X → ℝ} {ε B D : ℝ}

theorem fractionalCopies (d : ConeData C E) (hd : Defect E v ε) (he : 0 ≤ ε)
    (hb : ∀ x, E x → |v x| ≤ B) (est : SignedEstimate E v D)
    {I : Type} [Fintype I] (x : I → X) (s : I → ℝ)
    (hx : ∀ i, E (x i)) (hs : ∑ i, s i • x i = 0) :
    |∑ i, s i * v (x i)| ≤ D * ∑ i, |s i| := by
  classical
  let L := ∑ i, |s i|
  let W := ∑ i, s i * v (x i)
  have hl : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  rcases hl.eq_or_lt with hz|hp
  · have e : ∀ i, s i = 0 := fun i => abs_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (s i))).mp hz.symm i (mem_univ i))
    simp [e]
  change |W| ≤ D * L
  by_contra! bad
  let m := Fintype.card I
  obtain ⟨N,hN⟩ := exists_nat_gt (((m:ℝ)*D+m*(2*ε))*L / (|W|-D*L))
  obtain ⟨k,hk,hv⟩ := est m N
  have pk : (0:ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt hk
  let a := (k:ℝ)/L
  have pa : 0 < a := div_pos pk hp
  let n := fun i => ⌊a*|s i|⌋₊
  let t := fun i => a*|s i| - (n i:ℝ)
  let b := fun i => if 0 ≤ s i then (1:ℝ) else -1
  have ab (i) : |b i| = 1 := by unfold b; split <;> norm_num
  have ts (i) : t i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg pa.le (abs_nonneg _))),
      by unfold t n; linarith [Nat.lt_floor_add_one (a*|s i|)]⟩
  have coeff (i) : (n i:ℝ)*b i + b i*t i = a*s i := by
    unfold t b
    split
    · rename_i p
      rw [abs_of_nonneg p]
      ring
    · rename_i p
      rw [abs_of_neg (lt_of_not_ge p)]
      ring
  let V := (Σ i, Fin (n i)) ⊕ I
  have size : Fintype.card V ≤ k+m := by
    simp only [V,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
    have sn : (∑ i, (n i : ℝ)) ≤ k := calc
      _ ≤ ∑ i, a * |s i| := sum_le_sum fun i _ => Nat.floor_le
        (mul_nonneg pa.le (abs_nonneg _))
      _ = _ := by rw [← mul_sum]; exact div_mul_cancel₀ _ hp.ne'
    exact Nat.add_le_add_right (by exact_mod_cast sn) _
  let z : V → X := Sum.elim (fun i => x i.1) (fun i => t i • x i)
  let r : V → ℝ := Sum.elim (fun i => b i.1) b
  have hz : ∀ i, E (z i) := by
    rintro (i|i)
    · exact hx i.1
    · exact scale_effect d (hx i) (ts i)
  have hr : ∀ i, |r i| = 1 ∨ r i = 0 := by
    rintro (i|i)
    · exact Or.inl (ab i.1)
    · exact Or.inl (ab i)
  have ez : ∑ i, r i • z i = 0 := by
    simp only [V,z,r,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sigma,
      sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,← sum_add_distrib,
      smul_smul,← add_smul,coeff]
    simp only [mul_smul,← smul_sum,hs,smul_zero]
  have bound := hv V size z r hz hr ez
  let g := fun i => (n i:ℝ)*(b i*v (x i)) + b i*v (t i • x i)
  have gb : |∑ i, g i| ≤ ((k:ℝ)+m)*D := by
    simpa only [V,z,r,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sigma,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_add_distrib,g] using bound
  have err (i) : |a*(s i*v (x i)) - g i| ≤ 2*ε := by
    obtain ⟨c,hc⟩ := effect_ray d hd he hb (hx i)
    have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul,one_mul] at h1
    have h2 := hc _ (ts i)
    have e : a*(s i*v (x i)) - g i = b i*(t i*v (x i) - v (t i • x i)) := by
      unfold g
      rw [← mul_assoc,← coeff]
      ring
    rw [e,abs_mul,ab,one_mul]
    apply abs_le.mpr
    have lo := mul_le_mul_of_nonneg_left (abs_le.mp h1).1 (ts i).1
    have hi := mul_le_mul_of_nonneg_left (abs_le.mp h1).2 (ts i).1
    constructor <;> nlinarith [abs_le.mp h2,(ts i).2]
  have er := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => err i)
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at er
  have le : a*|W| ≤ ((k:ℝ)+m)*D + m*(2*ε) := by
    rw [← abs_of_pos pa,← abs_mul]
    have q := abs_sub_le (a*W) (∑ i, g i) 0
    rw [sub_zero,sub_zero] at q
    exact q.trans ((add_le_add er gb).trans_eq (add_comm _ _))
  have ls := mul_le_mul_of_nonneg_right le hp.le
  have e : a*L = k := div_mul_cancel₀ _ hp.ne'
  have lt := (div_lt_iff₀ (sub_pos.mpr bad)).mp (hN.trans (Nat.cast_lt.mpr hk))
  nlinarith only [ls,lt,congrArg (fun t : ℝ => t*|W|) e]

theorem signedCompression (d : ConeData C E) (g : Generating C)
    (supply : ShiftSupply E (scale 16)) (hd : Defect E v ε) (he : 0 ≤ ε)
    (hb : ∀ x, E x → |v x| ≤ B) :
    ∃ φ : X →ₗ[ℝ] ℝ, Continuous φ ∧ ∀ x, E x →
      |v x - φ x| ≤ (15*scale 16 + 1)*ε := by
  have ht : 1 ≤ scale 16 := le_add_of_nonneg_right
    (div_nonneg (by norm_num) radiusSixteen.1.le)
  have h := signedEstimate d hd he hb ht supply
  let D := (15*scale 16+1)*ε
  have hD : 0 ≤ D := mul_nonneg (by linarith) he
  let u : Subtype E → X := Subtype.val
  obtain ⟨l,hl⟩ := (relationCriterion u (fun i => v (u i)) (fun _ => D) (fun _ => hD)).mpr
    (by
      intro c hc
      simp only [Finsupp.linearCombination_apply,Finsupp.sum,cost,smul_eq_mul] at hc ⊢
      have r := fractionalCopies d hd he hb h (fun i : c.support => u i.val)
        (fun i => c i.val) (fun i => i.val.property) (by
          rw [univ_eq_attach,sum_attach c.support (fun i => c i • u i)]
          exact hc)
      rw [univ_eq_attach,sum_attach c.support (fun i => c i * v (u i)),
        sum_attach c.support (fun i => |c i|),mul_comm,sum_mul] at r
      exact r)
  have approx (x) (hx : E x) : |v x - l x| ≤ D := hl ⟨x,hx⟩
  refine ⟨l,continuous_on_span (B := B+D) d g ?_,approx⟩
  intro x hx
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (hb x hx),abs_le.mp (approx x hx)]

end ConeStability.Effects
