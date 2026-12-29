import NoncommutativeConeStability.Effects
import NoncommutativeConeStability.Constants
import NoncommutativeConeStability.Splitting

open Filter Topology Finset
namespace ConeStability.Effects
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop} {v : X → ℝ} {ε B : ℝ}

/-- The second index evaluates any observable on the empirical distribution. -/
inductive Average (E : X → Prop) : ℕ → X → ((X → ℝ) → ℝ) → Prop
  | leaf {x : X} (hx : E x) : Average E 0 x (fun f => f x)
  | pair {k : ℕ} {x y : X} {a b : (X → ℝ) → ℝ}
      (l : Average E k x a) (r : Average E k y b) :
      Average E (k+1) ((2:ℝ)⁻¹ • (x+y)) (fun f => (a f+b f)/2)

theorem meanCost (d : ConeData C E) (hd : Defect E v ε)
    {k x a} (h : Average E k x a) :
    E x ∧ |v x - a v| ≤ 2*k*ε := by
  induction h with
  | leaf h => exact ⟨h,by simp⟩
  | @pair k x y a b l r il ir =>
    have half (z : X) (hz : E z) := scale_effect d hz
      (show (2:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    have twice (z : X) : (2:ℝ)⁻¹ • z + (2:ℝ)⁻¹ • z = z := by
      rw [← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
    have dv (z : X) (hz : E z) := hd _ _ (half _ hz) (half _ hz) (by rwa [twice])
    have ex := dv x il.1
    have ey := dv y ir.1
    rw [twice] at ex ey
    obtain ⟨px,nx⟩ := (d.effects _).mp il.1
    obtain ⟨py,ny⟩ := (d.effects _).mp ir.1
    have hm : E ((2:ℝ)⁻¹ • (x+y)) :=
      scaled_member d (d.add x y px py) (by norm_num) (by linarith [norm_add_le x y])
    have em := hd _ _ (half _ il.1) (half _ ir.1) (by rwa [← smul_add])
    rw [← smul_add] at em
    refine ⟨hm, abs_le.mpr ?_⟩
    push_cast
    constructor <;> linarith [abs_le.mp ex, abs_le.mp ey, abs_le.mp em,
      abs_le.mp il.2, abs_le.mp ir.2]

def Root (E : X → Prop) (k : ℕ) (x : X) (a : (X → ℝ) → ℝ) : Prop :=
  E x ∧ ∃ y z b c, Average E k y b ∧ Average E k z c ∧ y+z=x ∧
    ∀ f, a f = b f + c f

theorem rootCost (d : ConeData C E) (hd : Defect E v ε)
    {k x a} (h : Root E k x a) :
    |v x - a v| ≤ (4*k+1)*ε := by
  obtain ⟨he,y,z,b,c,l,r,rfl,eq⟩ := h
  obtain ⟨hy,hb⟩ := meanCost d hd l
  obtain ⟨hz,hc⟩ := meanCost d hd r
  rw [eq]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hb,abs_le.mp hc,abs_le.mp (hd _ _ hy hz he)]

theorem restoreScale (d : ConeData C E) (hd : Defect E v ε) (he : 0 ≤ ε)
    (hb : ∀ x, E x → |v x| ≤ B) {x : X} (hx : E x) {T : ℝ} (ht : 1 ≤ T) :
    |T*v (T⁻¹ • x) - v x| ≤ (T+1)*ε := by
  obtain ⟨z,hz⟩ := effect_ray d hd he hb hx
  have p : 0 < T := by linarith
  have h := hz 1 ⟨zero_le_one,le_rfl⟩
  rw [one_smul,one_mul] at h
  have e := abs_le.mp (hz T⁻¹ ⟨(inv_pos.mpr p).le,inv_le_one_of_one_le₀ ht⟩)
  have l := mul_le_mul_of_nonneg_left e.1 p.le
  have u := mul_le_mul_of_nonneg_left e.2 p.le
  rw [mul_sub, mul_inv_cancel_left₀ p.ne'] at l u
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp h]

theorem translatedCost (d : ConeData C E) (hd : Defect E v ε) (he : 0 ≤ ε)
    (hb : ∀ x, E x → |v x| ≤ B) {T : ℝ} (ht : 1 ≤ T)
    {x z w : X} (hx : E x) (hz : E z) {s : ℝ} (hs : |s| = 1)
    (eq : w = z + s • (T⁻¹ • x)) {a} (h : Root E 3 w a) :
    |s*v x - T*(a v - v z)| ≤ (15*T+1)*ε := by
  have r := rootCost d hd h
  norm_num at r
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
incident half has eight leaves; the two orientations use identical leaves. -/
def ShiftSupply (E : X → Prop) (T : ℝ) : Prop :=
  ∀ m N : ℕ, ∃ k : ℕ, N < k ∧
    ∀ (V : Type) [Fintype V], Fintype.card V = k+m →
    ∀ y : V → X, (∀ i, ‖y i‖ ≤ 1) → ∑ i, y i = 0 →
    ∀ η : ℝ, 0 < η → ∃ (z : X) (b : V → ℝ) (a : V → (X → ℝ) → ℝ),
      E z ∧ (∀ i, |b i| = 1) ∧ (∑ i, b i = 0) ∧
      (∀ i, Root E 3 (z + b i • ((T+η)⁻¹ • y i)) (a i)) ∧
      ∀ f, ∑ i, b i * a i f = 0

def SignedEstimate (E : X → Prop) (v : X → ℝ) (D : ℝ) : Prop :=
  ∀ m N : ℕ, ∃ k : ℕ, N < k ∧
    ∀ (V : Type) [Fintype V], Fintype.card V ≤ k+m →
    ∀ x : V → X, ∀ s : V → ℝ, (∀ i, E (x i)) →
      (∀ i, |s i| = 1 ∨ s i = 0) → ∑ i, s i • x i = 0 →
        |∑ i, s i * v (x i)| ≤ ((k:ℝ)+m)*D

theorem signedEstimate (d : ConeData C E) (hd : Defect E v ε) (he : 0 ≤ ε)
    (hb : ∀ x, E x → |v x| ≤ B) {T : ℝ} (ht : 1 ≤ T)
    (supply : ShiftSupply E T) : SignedEstimate E v ((15*T+1)*ε) := by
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
      |∑ i, s i * v (x i)| ≤ ((k:ℝ)+m)*((15*(T+η)+1)*ε) := by
    obtain ⟨u,b,a,hu,hb',eb,ha,ho⟩ := h W hw y hy ey η hp
    have bounds (i : W) :
        |t i*v (z i) - (T+η)*(b i*a i v - b i*v u)| ≤ (15*(T+η)+1)*ε := by
      have p : 1 ≤ T+η := by linarith
      have tpos : 0 ≤ T+η := by linarith
      have h1 := ha i
      unfold y at h1
      rcases ht' i with e|e
      · have h2 := translatedCost d hd he hb p (hz' i) hu
          (show |b i*t i|=1 by rw [abs_mul,hb',e,one_mul])
          (by rw [smul_comm (T+η)⁻¹ (t i),mul_smul]) h1
        have sq : b i ^ 2 = 1 := by rw [← sq_abs,hb',one_pow]
        have eq : b i * (b i*t i*v (z i) - (T+η)*(a i v-v u)) =
            t i*v (z i) - (T+η)*(b i*a i v - b i*v u) := by
          linear_combination (t i * v (z i)) * sq
        rw [← eq,abs_mul,hb',one_mul]
        exact h2
      · rw [e,zero_smul,smul_zero,smul_zero,add_zero] at h1
        have hr := rootCost d hd h1
        norm_num at hr
        rw [e,zero_mul,zero_sub,abs_neg,abs_mul,abs_of_nonneg tpos,
          ← mul_sub,abs_mul,hb',one_mul,abs_sub_comm]
        nlinarith [mul_le_mul_of_nonneg_left hr tpos,mul_nonneg tpos he]
    have q := (Finset.abs_sum_le_sum_abs _ univ).trans (Finset.sum_le_sum (fun i _ => bounds i))
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ho v, ← sum_mul, eb,zero_mul,
      sub_zero,mul_zero,sub_zero,sum_const,card_univ,hw,nsmul_eq_mul,Nat.cast_add] at q
    simpa [W,t,z,Fintype.sum_sum_type] using q
  have ct : Continuous (fun η : ℝ => ((k:ℝ)+m)*((15*(T+η)+1)*ε)) :=
    continuous_const.mul ((continuous_const.mul (continuous_const.add continuous_id)).add
      continuous_const |>.mul continuous_const)
  have lim := (ct.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  simp only [add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun η hp => estimate η hp)

end ConeStability.Effects
