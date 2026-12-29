import NoncommutativeConeStability.Probe

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset Incidence
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
variable {P : I → Matrix J J ℂ} {p : ℝ} {r : ℕ}

variable [Nonempty J]

/-- A single function, chosen before the diagonal nonlinearity or the linear correction. -/
def Obstruction (J : Type) [Fintype J] [DecidableEq J] (d : ℝ) : Prop :=
  ∃ F : Matrix J J ℂ → ℝ,
    (∀ (t : ℝ) X, 0 ≤ t → F (t • X) = t * F X) ∧
    (∀ X Y, X.PosSemidef → Y.PosSemidef → |F (X+Y)-F X-F Y| ≤ ‖X+Y‖) ∧
    ∀ (f : (J → ℝ) → ℝ), (∀ t : ℝ, 0 ≤ t → f (t • (1 : J → ℝ)) = t*f 1) →
    ∀ (l : Matrix J J ℂ →ₗ[ℝ] ℝ) (K : ℝ),
      (∀ X, X.PosSemidef → |F X-(f (diagonal X)+l X)| ≤ K*‖X‖) → d ≤ K

variable [DecidableEq I]

theorem Flat.transfer (h : Flat P p r) {A B b δ d : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hd : 0 < δ) (calcBound : (1-b*p+p)*d*δ ≤ (1-b*p)*A-p*B)
    (G : (SampleSet I r → ℝ) → ℝ)
    (mono : ∀ {x y}, 0 ≤ x → x ≤ y → G x ≤ G y)
    (hom : ∀ (t : ℝ) x, 0 ≤ t → G (t • x) = t*G x)
    (defect : ∀ x y, 0 ≤ x → 0 ≤ y → |G (x+y)-G x-G y| ≤ δ * ‖x+y‖)
    (high : ∀ i, A ≤ G (block (fun s => s.val) i))
    (low : ∀ i, G (Incidence.other (fun s => s.val) b i) ≤ B) : Obstruction J d := by
  obtain ⟨Q,hq,nq,u,fix⟩ := h.probes
  let F := fun X => G (Q X) / δ
  refine ⟨F,fun t X ht => by simp only [F,map_smul,hom _ _ ht,mul_div_assoc],?_,?_⟩
  · intro X Y hx hy
    dsimp [F]
    rw [← sub_div,← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd,map_add,mul_comm]
    apply (defect _ _ (hq X hx) (hq Y hy)).trans
    rw [← map_add]
    exact mul_le_mul_of_nonneg_left (nq _) hd.le
  intro f hf l K bound
  have g := h.distance hb hb' f hf l F bound
  have e := h.lower
  have w : 0 ≤ 1-b*p := by linarith [mul_le_of_le_one_left e.le hb',h.upper]
  have point (i : I) : (1-b*p+p)*d ≤ (1-b*p)*F (P i)-p*F (other P b i) := by
    have t : block (fun s : SampleSet I r => s.val) i ≤ Q (P i) := by
      intro s
      simp only [block]
      split
      · exact (fix s i ‹_›).ge
      · exact hq _ (h.unit i).1 s
    have a := (high i).trans (mono (blockUnit _ _).1 t)
    have v : Q (other P b i) ≤ Incidence.other (fun s => s.val) b i := by
      intro s
      simp only [other,Incidence.other,map_sub,map_smul,Pi.sub_apply,Pi.one_apply,
        Pi.smul_apply,smul_eq_mul,u]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (t s) hb) 1
    have c := (mono (hq _ (h.otherUnit i hb hb').1) v).trans (low i)
    dsimp [F]
    rw [← mul_div_assoc,← mul_div_assoc,← sub_div,le_div_iff₀ hd]
    linarith only [calcBound,mul_le_mul_of_nonneg_left a w,mul_le_mul_of_nonneg_left c e.le]
  have z := (sum_le_sum (s := univ) (fun i _ => point i)).trans g
  rw [sum_const,card_univ,nsmul_eq_mul] at z
  obtain ⟨i,_,_⟩ := h.distinct
  haveI : Nonempty I := ⟨i⟩
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left z (by positivity)) (by positivity)

end ConeStability.Wedge
