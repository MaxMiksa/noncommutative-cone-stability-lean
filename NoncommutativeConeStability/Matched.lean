import NoncommutativeConeStability.MatchedAverage
import NoncommutativeConeStability.Results

noncomputable section
namespace ConeStability.Two.Matched
open FiveRays.Bloch AxisModel Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

private theorem invLoss (a : ℝ) (ha : 1 ≤ a) :
    0 ≤ a⁻¹ ∧ a⁻¹ ≤ 1 ∧ 1-a⁻¹ ≤ a-1 := by
  have hp : 0 < a := by linarith
  refine ⟨(inv_pos.mpr hp).le,inv_le_one_of_one_le₀ ha,?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub a 1, mul_inv_cancel₀ hp.ne']
  linarith [sq_nonneg (a-1)]

private theorem mismatch (a b q : ℝ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ a*(a⁻¹*q-b⁻¹*q) ∧ a*(a⁻¹*q-b⁻¹*q) ≤ b-a := by
  have pa : 0 < a := by linarith
  have pb := pa.trans_le hab
  have eq : a*(a⁻¹*q-b⁻¹*q) = (b-a)*(b⁻¹*q) := by
    rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc b,mul_inv_cancel₀ pa.ne',
      mul_inv_cancel₀ pb.ne']
  have hi := invLoss b (ha.trans hab)
  rw [eq]
  exact ⟨mul_nonneg (sub_nonneg.mpr hab) (mul_nonneg hi.1 hq),
    mul_le_of_le_one_right (sub_nonneg.mpr hab) (mul_le_one₀ hi.2.1 hq hq')⟩

private theorem innerRate (a b q : ℝ) (ha : 1 ≤ a) (hab : a ≤ b)
    (small : a+b ≤ 2.00994) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    1.1482 + 17.06*((1-a⁻¹)+(1-b⁻¹)) +
      0.005*(a⁻¹*q + b⁻¹*q - 2*(a⁻¹*q)*(b⁻¹*q)) ≤ 1.321 := by
  obtain ⟨_,_,h₁⟩ := invLoss a ha
  obtain ⟨_,_,h₂⟩ := invLoss b (ha.trans hab)
  obtain ⟨h,k⟩ := mismatch a b q ha hab hq hq'
  have hp : 0 < a := by linarith
  have hn := nonneg_of_mul_nonneg_right h hp
  have d : a⁻¹*q-b⁻¹*q ≤ 0.01 := by
    linarith only [k,ha,small,mul_le_mul_of_nonneg_right ha hn]
  have hc : a⁻¹*q+b⁻¹*q-2*(a⁻¹*q)*(b⁻¹*q) ≤ 0.6 := by
    linarith only [mul_self_le_mul_self hn d,sq_nonneg (1-a⁻¹*q-b⁻¹*q)]
  linarith only [h₁,h₂,hc,small]

/-- Pair mass a on both sides. The remaining mass b - a and the signed diagonal
correction each cost at most four thirds times the defect times b - a. -/
private theorem restore (a b m n q r δ : ℝ) (hd : 0 ≤ δ)
    (ha : 1 ≤ a) (hab : a ≤ b) (small : a+b ≤ 2.00994)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : |r| ≤ 4/3*δ) (hn : |b⁻¹*n| ≤ 4/3*δ)
    (h : |a⁻¹*m-b⁻¹*n-(a⁻¹*q-b⁻¹*q)*r| ≤
      2*δ*(1.1482 + 17.06*((1-a⁻¹)+(1-b⁻¹)) +
        0.005*(a⁻¹*q + b⁻¹*q - 2*(a⁻¹*q)*(b⁻¹*q)))) :
    |m-n| ≤ 133499/100497*δ*(a+b) := by
  have pa : 0 < a := by linarith
  have pb := pa.trans_le hab
  have d := h.trans (mul_le_mul_of_nonneg_left (innerRate a b q ha hab small hq hq')
    (show 0 ≤ 2*δ by positivity))
  obtain ⟨h₀,h₁⟩ := mismatch a b q ha hab hq hq'
  have e : m-n = a*(a⁻¹*m-b⁻¹*n-(a⁻¹*q-b⁻¹*q)*r) +
      a*(a⁻¹*q-b⁻¹*q)*r - (b-a)*(b⁻¹*n) := by
    rw [mul_sub, mul_sub, sub_mul b a, ← mul_assoc a a⁻¹, ← mul_assoc b b⁻¹,
      mul_inv_cancel₀ pa.ne', mul_inv_cancel₀ pb.ne']
    ring
  rw [e]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul a,abs_mul (a * _) r,abs_mul (b-a),abs_of_pos pa,abs_of_nonneg h₀,
    abs_of_nonneg (sub_nonneg.mpr hab)]
  have u := mul_le_mul h₁ hr (abs_nonneg r) (sub_nonneg.mpr hab)
  linarith only [u, mul_le_mul_of_nonneg_left d pa.le,
    mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left ha hd, mul_le_mul_of_nonneg_left small hd,hd]

theorem near : Region.NearAt 2.00994 (133499/100497) cone := by
  classical
  intro F δ hd hom defect size I s t v hv eq unit mass
  wlog order : (∑ i ∈ s, ‖v i‖) ≤ ∑ i ∈ t, ‖v i‖ generalizing s t
  · rw [abs_sub_comm,add_comm (∑ i ∈ s, ‖v i‖)]
    exact this t s eq.symm (by rw [← eq]; exact unit)
      (by rw [add_comm]; exact mass) (le_of_not_ge order)
  have pos (u : Finset I) : cone (∑ i ∈ u, v i) := by
    induction u using Finset.induction_on with
    | empty => simp [cone]
    | @insert i s hi ih => rw [sum_insert hi]; exact cone_add (hv i) ih
  have hs := pos s
  obtain ⟨A,E⟩ := exactAxis _ hs unit
  have ha := norm_sum_le s v
  rw [unit] at ha
  obtain ⟨D⟩ := normalize (fun _ _ h p => cone_smul h p) hom hs unit s v hv rfl
  obtain ⟨G⟩ := normalize (fun _ _ h p => cone_smul h p) hom hs unit t v hv eq.symm
  obtain ⟨D'⟩ := rescale D ha hom
  obtain ⟨G'⟩ := rescale G (ha.trans order) hom
  have hq := (A.bounds _ hs).2.2
  exact restore _ _ _ _ _ _ _ hd ha order mass hq.1 (hq.2.trans unit.le)
    ((size _ A.proj).trans (mul_le_of_le_one_right (by positivity) A.size))
    (evalBound G' size) (paired A E hd hom defect size D' G')

/-- The outer estimate attains this ratio at masses 1 and 1.00994. -/
theorem rate : Region.Rate 2.00994 (133499/100497) := by
  constructor
  · norm_num
  · intro a b ha hb h
    linarith

theorem blochUpper : ConeBound cone (133499/100497) := by
  have zero : cone 0 := by simp [cone]
  have sm := fun (a : ℝ) (x : Hermitian) (ha : 0 ≤ a) (hx : cone x) => cone_smul ha hx
  have add := fun (x y : Hermitian) (hx : cone x) (hy : cone y) => cone_add hx hy
  apply Region.upperTwo rate cone zero sm add _ _ near hlawka
  · intro x y hx hy e
    have h := monotone hx hy
    rw [e,norm_zero] at h
    exact norm_le_zero_iff.mp h
  · rw [(WithLp.linearEquiv 1 ℝ (ℝ × Space)).finrank_eq,Module.finrank_prod,
      (WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq,Module.finrank_prod,
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq,Module.finrank_prod,Module.finrank_self]

theorem matrixUpper : ConeBound (@psd 2) (133499/100497) := by
  intro F δ hd hom defect
  obtain ⟨l,hl⟩ := blochUpper (fun x => F (encode x)) δ hd
    (by intro t x ht hx; dsimp only; rw [map_smul]; exact hom _ _ ht (encode_pos hx))
    (by
      intro x y hx hy
      have d := defect _ _ (encode_pos hx) (encode_pos hy)
      rw [← map_add,encode_norm (cone_add hx hy)] at d
      exact d)
  refine ⟨l.comp decode,fun x hx => ?_⟩
  have e := encode_decode (Matrix.PosSemidef.isHermitian hx)
  have p : cone (decode x) := decode_pos (by rw [e]; exact hx)
  have t := hl _ p
  rw [e,← encode_norm p,e] at t
  exact t

theorem matrixUpperWeak : ConeBound (@psd 2) (20017/15051) := by
  intro F δ hd hom defect
  obtain ⟨l,hl⟩ := matrixUpper F δ hd hom defect
  exact ⟨l,fun x hx => (hl x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hd) (norm_nonneg x))⟩

theorem matrixKUpper : matrixK 2 ≤ 133499/100497 :=
  best_le (by norm_num) matrixUpper

theorem matrixKUpperWeak : matrixK 2 ≤ 20017/15051 :=
  matrixKUpper.trans (by norm_num)

end ConeStability.Two.Matched
