import NoncommutativeConeStability.Matched
import NoncommutativeConeStability.EnvelopeAverage
import NoncommutativeConeStability.EnvelopeMass

noncomputable section
namespace ConeStability.Two.Envelope
open FiveRays.Bloch AxisModel Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

theorem innerBound : Region.NearAt 2.0118 1.32736 cone := by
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
  obtain ⟨D'⟩ := Matched.rescale D ha hom
  obtain ⟨G'⟩ := Matched.rescale G (ha.trans order) hom
  have hq := (A.bounds _ hs).2.2
  exact restore _ _ _ _ _ _ _ hd ha order mass hq.1 (hq.2.trans unit.le)
    ((size _ A.proj).trans (mul_le_of_le_one_right (by positivity) A.size))
    (Matched.evalBound G' size) (paired A E hd hom defect size D' G')

theorem near : Region.NearAt 2.0118 (4451/3353) cone := by
  intro F δ hd hom defect size I s t v hv eq unit mass
  apply (innerBound F δ hd hom defect size I s t v hv eq unit mass).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hd)
    (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/-- The outer estimate attains this ratio at masses 1 and 1.0118. -/
theorem rate : Region.Rate 2.0118 (4451/3353) := by
  constructor
  · norm_num
  · intro a b ha hb h
    linarith

theorem blochUpper : ConeBound cone (4451/3353) := by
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

theorem matrixUpper : ConeBound (@psd 2) (4451/3353) := by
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

theorem matrixKUpper : matrixK 2 ≤ 4451/3353 :=
  best_le (by norm_num) matrixUpper

end ConeStability.Two.Envelope
