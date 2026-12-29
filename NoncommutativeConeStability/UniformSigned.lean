import NoncommutativeConeStability.Translation
import NoncommutativeConeStability.UniformState
import NoncommutativeConeStability.Extended

noncomputable section
namespace ConeStability.Dyadic
open Effects Expanders Improved

def SignedBound (A : Type) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (K : ℝ) : Prop :=
  ∀ (v : selfAdjoint A → ℝ) (ε B : ℝ), Defect contractive v ε →
    0 ≤ ε → (∀ x, contractive x → |v x| ≤ B) →
    ∃ f : A →L[ℂ] ℂ, (∀ x : selfAdjoint A, (f x.val).im = 0) ∧
      ∀ x : selfAdjoint A, contractive x → ‖(v x : ℂ) - f x.val‖ ≤ K*ε

variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem liftSigned {K : ℝ}
    (a : ∀ (v : selfAdjoint A → ℝ) (ε B : ℝ), Defect contractive v ε →
      0 ≤ ε → (∀ x, contractive x → |v x| ≤ B) →
      ∃ φ : selfAdjoint A →ₗ[ℝ] ℝ, Continuous φ ∧ ∀ x, contractive x →
        |v x - φ x| ≤ K*ε) : SignedBound A K := by
  intro v ε B hd he hb
  obtain ⟨ρ,hρ,h⟩ := a v ε B hd he hb
  let l := realPart.mkContinuous 1 (fun x : A => by simpa using realPart.norm_le x)
  let g : selfAdjoint A →L[ℝ] ℝ := ⟨ρ,hρ⟩
  let f : A →L[ℂ] ℂ := (g.comp l).extendTo𝕜
  have eq (x : selfAdjoint A) : f x.val = (ρ x : ℂ) := by
    change (ρ (realPart x.val) : ℂ) - Complex.I * (ρ (realPart (Complex.I • x.val)) : ℂ) = _
    have hx : IsSelfAdjoint x.val := x.property
    rw [realPart_I_smul,hx.imaginaryPart,neg_zero,map_zero,Complex.ofReal_zero,
      mul_zero,sub_zero,show realPart x.val = x from Subtype.ext hx.coe_realPart]
  refine ⟨f,fun x => by rw [eq,Complex.ofReal_im],fun x hx => ?_⟩
  rw [eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h x hx

theorem signedBound (M : MSS 3) (color : ∀ i, Coloring (M.graph i))
    (T : ∀ i, TraceBase (selfAdjoint A) (Fin (M.order i))) (sm : ∀ i, regularity (T i)) :
    SignedBound A (9*(1+load 8)+1) ∧ best (SignedBound A) < 71.391 := by
  have b : SignedBound A (9*(1+load 8)+1) := by
    apply liftSigned
    intro v ε B hd he hb
    have h := linearBound (j:=1) M color T sm hd he hb
    norm_num at h ⊢
    exact h
  have h := load_pos (by norm_num : (2:ℝ)<8)
  exact ⟨b,(best_le (by positivity) b).trans_lt signedBudget⟩

end ConeStability.Dyadic
