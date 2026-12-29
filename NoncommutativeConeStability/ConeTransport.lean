import NoncommutativeConeStability.Transport

namespace ConeStability
variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]


noncomputable def signedValue (F : (selfAdjoint A) → ℝ) (x : (selfAdjoint A)) := F (up x) - F (down x)

theorem signedOdd (F : (selfAdjoint A) → ℝ) (x : (selfAdjoint A)) : signedValue F (-x) = -signedValue F x := by
  unfold signedValue
  rw [show up (-x) = down x from Subtype.ext (CFC.posPart_neg _),
      show down (-x) = up x from Subtype.ext (CFC.negPart_neg _), neg_sub]

variable {F : (selfAdjoint A) → ℝ} {δ : ℝ}

theorem splitFan (hd : 0 ≤ δ)
    (add : ∀ x y : (selfAdjoint A), Positive x → Positive y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖)
    {k R x a} (h : Fan (X := selfAdjoint A) k R x a) :
    ∃ p n : (selfAdjoint A), Positive p ∧ Positive n ∧ p - n = x ∧ ‖p+n‖ ≤ R ∧
      |F p - F n - a (signedValue F)| ≤ 2*k*δ*R ∧
      |F p - F n - a (signedValue F)| ≤ 2*(k-1:ℝ)*δ*R + δ*(‖p‖+‖n‖) + (if k = 0 then 2*δ*R else 0) := by
  induction h with
  | @leaf B x hx =>
    refine ⟨up x, down x, up_pos _, down_pos _, split _, by rwa [variation], ?_, ?_⟩
    · simp only [signedValue, sub_self, abs_zero, Nat.cast_zero, mul_zero, zero_mul, if_true, le_refl]
    · simp only [signedValue, sub_self, abs_zero, Nat.cast_zero, mul_zero, zero_mul, if_true]
      nlinarith [mul_nonneg hd (norm_nonneg (up x)), mul_nonneg hd (norm_nonneg (down x))]
  | @join k R x y a b l r il ir =>
    obtain ⟨p,n,hp,hn,hx,h1,h2,_⟩ := il
    obtain ⟨q,m,hq,hm,hy,h3,h4,_⟩ := ir
    have hpq := pos_add hp hq
    have hnm := pos_add hn hm
    have bnd : ‖p+q+(n+m)‖ ≤ R := by
      rw [show p+q+(n+m) = p+n+(q+m) by abel]
      linarith [norm_add_le (p+n) (q+m)]
    have e : |F (p+q) - F (n+m) - (a (signedValue F)+b (signedValue F))| ≤
        2*k*δ*R + δ*(‖p+q‖+‖n+m‖) := by
      apply abs_le.mpr
      constructor <;> linarith [abs_le.mp h2, abs_le.mp h4,
        abs_le.mp (add _ _ hp hq), abs_le.mp (add _ _ hn hm)]
    refine ⟨p+q,n+m,hpq,hnm,by rw [← hx, ← hy]; abel,bnd,?_,?_⟩
    · have u := (norm_left hpq hnm).trans bnd
      have v := norm_left hnm hpq
      rw [add_comm (n+m)] at v
      push_cast
      linarith [mul_le_mul_of_nonneg_left (add_le_add u (v.trans bnd)) hd]
    · simpa using e

theorem orderedCost {p n x : (selfAdjoint A)} {R : ℝ} (hd : 0 ≤ δ)
    (add : ∀ u v : (selfAdjoint A), Positive u → Positive v → |F (u+v) - F u - F v| ≤ δ * ‖u+v‖)
    (_hp : Positive p) (hn : Positive n) (hx : Positive x) (e : p-n=x)
    (b : ‖p+n‖ ≤ R) (c : ‖x‖ ≤ 1) :
    |F x - (F p - F n)| + δ*(‖p‖+‖n‖) ≤ δ*(3*R/2+1) := by
  have em : p = x + n := sub_eq_iff_eq_add.mp e
  have hh : 2*‖p‖ ≤ R+1 := by
    have t := norm_add_le (p+n) x
    rw [show p+n+x = (2:ℝ) • p by rw [two_smul, em]; abel, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)] at t
    linarith
  have hl : 2*‖n‖ ≤ R := by
    have t := norm_left (pos_add hn hn) hx
    rw [show n+n+x=p+n by rw [em]; abel, ← two_smul ℝ, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at t
    linarith
  have t := add x n hx hn
  rw [← em] at t
  rw [show F x - (F p - F n) = -(F p - F x - F n) by ring, abs_neg]
  linarith [mul_le_mul_of_nonneg_left hh hd, mul_le_mul_of_nonneg_left hl hd]

theorem coneCompression (supply : FlowSupply (selfAdjoint A) 4 (radius 16)) :
    ConeBound (Positive (A := A)) (1 + 30/gap 16) := by
  intro F δ hd hom add
  have hzero : Positive (0 : (selfAdjoint A)) := le_rfl
  have hz : F 0 = 0 := by simpa using hom 0 0 le_rfl hzero
  have localBound : ∀ (η : ℝ), 0 < η → ∀ x (t : ℝ) a, Positive x → ‖t • x‖ ≤ 1 →
      Fan 4 (radius 16+η) (t • x) a →
      |t * F x - a (signedValue F)| ≤ (1 + 30/gap 16)*δ + (15/2*δ)*η := by
    intro η _ x t a hx ht ha
    obtain ⟨p,n,hp,hn,he,b,_,cost⟩ := splitFan hd add ha
    norm_num only [Nat.cast_ofNat, show ¬ (4:ℕ)=0 by decide, if_false, add_zero] at cost
    have hR : 30/gap 16 = 15/2 * radius 16 := by unfold radius; ring
    rw [hR]
    have pos (s : ℝ) (hs : 0 ≤ s) : Positive (s • x) := smul_nonneg hs (show 0 ≤ x.val from hx)
    rcases le_total 0 t with h|h
    · have r := orderedCost hd add hp hn (pos _ h) he b ht
      rw [hom _ _ h hx] at r
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (t * F x - (F p - F n)),
        neg_le_abs (t * F x - (F p - F n)), abs_le.mp cost]
    · have e : n-p = (-t) • x := by rw [neg_smul, ← he, neg_sub]
      have r := orderedCost (R := radius 16 + η) hd add hn hp (pos _ (neg_nonneg.mpr h)) e
        (by rwa [add_comm]) (by rwa [neg_smul, norm_neg])
      rw [hom _ _ (neg_nonneg.mpr h) hx] at r
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (-t * F x - (F n - F p)),
        neg_le_abs (-t * F x - (F n - F p)), abs_le.mp cost]
  have hv := transport supply (signedOdd F) localBound (by
    intro η hη a ha
    simpa using localBound η hη 0 0 a hzero (by simp) (by simpa using ha))
  have hg := radiusSixteen.1
  exact vertexApproximation hv (by positivity) (by rintro x _ rfl; exact hz)

end ConeStability
