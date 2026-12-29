import NoncommutativeConeStability.Shift
import NoncommutativeConeStability.State

noncomputable section
open Finset Filter Topology
namespace ConeStability.Dyadic
open Effects
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop} {v : X → ℝ} {ε B : ℝ}

def retained (v : X → ℝ) (x : X) := 2*v ((2:ℝ)⁻¹ • x)

theorem mean (d : ConeData C E) (hd : Defect E v ε)
    {k : ℕ} {x a} (h : Average E (k+1) x a) :
    E x ∧ |v x - a (retained v)| ≤ (1+2*k)*ε := by
  induction k generalizing x a with
  | zero =>
    refine ⟨(meanCost d hd h).1,?_⟩
    cases h with
    | @pair k x y a b l r =>
      cases l with
      | leaf hx =>
        cases r with
        | leaf hy =>
          have he := (meanCost d hd (Average.pair (Average.leaf hx) (Average.leaf hy))).1
          have half (z : X) (hz : E z) := scale_effect d hz
            (show (2:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
          have z := hd _ _ (half _ hx) (half _ hy) (by rwa [← smul_add])
          rw [← smul_add] at z
          unfold retained
          apply abs_le.mpr
          push_cast
          constructor <;> linarith [abs_le.mp z]
  | succ k ih =>
    have he := (meanCost d hd h).1
    refine ⟨he,?_⟩
    cases h with
    | @pair j x y a b l r =>
      obtain ⟨ex,hx⟩ := ih l
      obtain ⟨ey,hy⟩ := ih r
      have half (z : X) (hz : E z) := scale_effect d hz
        (show (2:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
      have twice (z : X) : (2:ℝ)⁻¹ • z + (2:ℝ)⁻¹ • z = z := by
        rw [← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
      have dv (z : X) (hz : E z) := hd _ _ (half _ hz) (half _ hz) (by rwa [twice])
      have p := dv x ex
      have q := dv y ey
      rw [twice] at p q
      have z := hd _ _ (half _ ex) (half _ ey) (by rwa [← smul_add])
      rw [← smul_add] at z
      apply abs_le.mpr
      push_cast
      constructor <;> linarith [abs_le.mp z,abs_le.mp p,abs_le.mp q,abs_le.mp hx,abs_le.mp hy]

/-- At degree two to the power k+2 the expense is four times the depth minus five. -/
theorem root (d : ConeData C E) (hd : Defect E v ε)
    {k : ℕ} {x a} (h : Root E (k+1) x a) :
    |v x - a (retained v)| ≤ (4*k+3)*ε := by
  obtain ⟨he,y,z,b,c,l,r,rfl,eq⟩ := h
  obtain ⟨hy,hb⟩ := mean d hd l
  obtain ⟨hz,hc⟩ := mean d hd r
  rw [eq]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hb,abs_le.mp hc,abs_le.mp (hd _ _ hy hz he)]

variable {j : ℕ}

theorem translate (d : ConeData C E) (hd : Defect E v ε) (he : 0 ≤ ε)
    (hb : ∀ x, E x → |v x| ≤ B) {T : ℝ} (ht : 1 ≤ T)
    {x z w : X} (hx : E x) (hz : E z) {s : ℝ} (hs : |s| = 1)
    (eq : w = z + s • (T⁻¹ • x)) {a} (h : Root E (j+1) w a) :
    |s*v x - T*(a (retained v) - v z)| ≤ ((4*j+5)*T+1)*ε := by
  have r := root d hd h
  have p : 0 ≤ T := by linarith
  have b := restoreScale d hd he hb hx ht
  have hy := scale_effect d hx (show T⁻¹ ∈ Set.Icc (0:ℝ) 1 from
    ⟨inv_nonneg.mpr p,inv_le_one_of_one_le₀ ht⟩)
  have e : |v w - v z - s * v (T⁻¹ • x)| ≤ ε := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with h1|h1
    · rw [h1,one_smul] at eq
      rw [h1,one_mul,eq]
      exact hd _ _ hz hy (eq ▸ h.1)
    · rw [h1,neg_one_smul,← sub_eq_add_neg] at eq
      have em : w + T⁻¹ • x = z := by rw [eq, sub_add_cancel]
      have m := hd _ _ h.1 hy (by rwa [em])
      rw [em] at m
      rw [h1]
      apply abs_le.mpr
      constructor <;> linarith [abs_le.mp m]
  have b' : |s*(T*v (T⁻¹ • x) - v x)| ≤ (T+1)*ε := by rw [abs_mul,hs,one_mul]; exact b
  have l := mul_le_mul_of_nonneg_left (abs_le.mp e).1 p
  have m := mul_le_mul_of_nonneg_left (abs_le.mp e).2 p
  have n := mul_le_mul_of_nonneg_left (abs_le.mp r).1 p
  have o := mul_le_mul_of_nonneg_left (abs_le.mp r).2 p
  apply abs_le.mpr
  constructor <;> linarith only [l,m,n,o,abs_le.mp b']

/-- Paired ports after a common positive translation and scaling. Each
incident half has equal size; the two orientations use identical leaves. -/
def Supply (j : ℕ) (E : X → Prop) (T : ℝ) : Prop :=
  ∀ m N : ℕ, ∃ k : ℕ, N < k ∧
    ∀ (V : Type) [Fintype V], Fintype.card V = k+m →
    ∀ y : V → X, (∀ i, ‖y i‖ ≤ 1) → ∑ i, y i = 0 →
    ∀ η : ℝ, 0 < η → ∃ (z : X) (b : V → ℝ) (a : V → (X → ℝ) → ℝ),
      E z ∧ (∀ i, |b i| = 1) ∧ (∑ i, b i = 0) ∧
      (∀ i, Root E (j+1) (z + b i • ((T+η)⁻¹ • y i)) (a i)) ∧
      ∀ f, ∑ i, b i * a i f = 0

theorem estimateSigned (d : ConeData C E) (hd : Defect E v ε) (he : 0 ≤ ε)
    (hb : ∀ x, E x → |v x| ≤ B) {T : ℝ} (ht : 1 ≤ T)
    (supply : Supply j E T) : SignedEstimate E v (((4*j+5)*T+1)*ε) := by
  classical
  intro m N
  obtain ⟨k,hk,h⟩ := supply m N
  refine ⟨k,hk,?_⟩
  intro V _ hv x s hx hs hz
  let W := V ⊕ Fin (k+m-Fintype.card V)
  let z : W → X := Sum.elim x (fun _ => 0)
  let t : W → ℝ := Sum.elim s (fun _ => 0)
  let y : W → X := fun i => t i • z i
  have hw : Fintype.card W = k+m := by simp [W,Nat.add_sub_of_le hv]
  have hz' : ∀ i, E (z i) := by
    rintro (i|i)
    · exact hx i
    · exact (d.effects 0).mpr ⟨d.zero,by simp⟩
  have ht' : ∀ i, |t i| = 1 ∨ t i = 0 := by
    rintro (i|i)
    · exact hs i
    · exact Or.inr rfl
  have hy : ∀ i, ‖y i‖ ≤ 1 := by
    intro i
    rw [show y i = t i • z i from rfl,norm_smul,Real.norm_eq_abs]
    rcases ht' i with e|e
    · rw [e,one_mul]
      exact ((d.effects _).mp (hz' i)).2
    · simp [e]
  have ey : ∑ i, y i = 0 := by simp [W,y,t,z,Fintype.sum_sum_type,hz]
  have estimate (η : ℝ) (hp : 0 < η) :
      |∑ i, s i * v (x i)| ≤ ((k:ℝ)+m)*(((4*j+5)*(T+η)+1)*ε) := by
    obtain ⟨u,b,a,hu,hb',eb,ha,ho⟩ := h W hw y hy ey η hp
    have bounds (i : W) :
        |t i*v (z i) - (T+η)*(b i*a i (retained v) - b i*v u)| ≤ ((4*j+5)*(T+η)+1)*ε := by
      have p : 1 ≤ T+η := by linarith
      have tpos : 0 ≤ T+η := by linarith
      have h1 := ha i
      unfold y at h1
      rcases ht' i with e|e
      · have h2 := translate d hd he hb p (hz' i) hu
          (show |b i*t i|=1 by rw [abs_mul,hb',e,one_mul])
          (by rw [smul_comm (T+η)⁻¹ (t i),mul_smul]) h1
        have sq : b i ^ 2 = 1 := by rw [← sq_abs,hb',one_pow]
        have eq : b i * (b i*t i*v (z i) - (T+η)*(a i (retained v)-v u)) =
            t i*v (z i) - (T+η)*(b i*a i (retained v) - b i*v u) := by
          linear_combination (t i * v (z i)) * sq
        rw [← eq,abs_mul,hb',one_mul]
        exact h2
      · rw [e,zero_smul,smul_zero,smul_zero,add_zero] at h1
        have hr := root d hd h1
        rw [e,zero_mul,zero_sub,abs_neg,abs_mul,abs_of_nonneg tpos,
          ← mul_sub,abs_mul,hb',one_mul,abs_sub_comm]
        linarith only [mul_le_mul_of_nonneg_left hr tpos,mul_nonneg tpos he,he]
    have q := (Finset.abs_sum_le_sum_abs _ univ).trans (Finset.sum_le_sum (fun i _ => bounds i))
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ho (retained v), ← sum_mul, eb,zero_mul,
      sub_zero,mul_zero,sub_zero,sum_const,card_univ,hw,nsmul_eq_mul,Nat.cast_add] at q
    simpa [W,t,z,Fintype.sum_sum_type] using q
  have ct : Continuous (fun η : ℝ => ((k:ℝ)+m)*(((4*j+5)*(T+η)+1)*ε)) :=
    continuous_const.mul ((continuous_const.mul (continuous_const.add continuous_id)).add
      continuous_const |>.mul continuous_const)
  have lim := (ct.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  simp only [add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun η hp => estimate η hp)

theorem signedApprox {T : ℝ} (ht : 1 ≤ T) (d : ConeData C E) (g : Generating C)
    (supply : Supply j E T) (hd : Defect E v ε) (he : 0 ≤ ε)
    (hb : ∀ x, E x → |v x| ≤ B) :
    ∃ φ : X →ₗ[ℝ] ℝ, Continuous φ ∧ ∀ x, E x →
      |v x - φ x| ≤ ((4*j+5)*T + 1)*ε := by
  have h := estimateSigned d hd he hb ht supply
  let D := ((4*j+5)*T+1)*ε
  have hD : 0 ≤ D := by
    have : 0 ≤ T := by linarith
    unfold D
    positivity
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

end ConeStability.Dyadic
