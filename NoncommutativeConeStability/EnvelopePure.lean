import NoncommutativeConeStability.EnvelopeTrees

noncomputable section
namespace ConeStability.Two.Envelope
open FiveRays.Bloch AxisModel Finset

variable {F : Hermitian → ℝ} {δ : ℝ}

theorem subtractLinear
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (l : Hermitian →ₗ[ℝ] ℝ) :
    let G := fun x => F x-l x
    (∀ (r : ℝ) x, 0 ≤ r → cone x → G (r • x) = r * G x) ∧
    (∀ x y, cone x → cone y → |G (x+y)-G x-G y| ≤ δ*‖x+y‖) := by
  dsimp only
  constructor
  · intro r x hr hx
    rw [hom _ _ hr hx,map_smul,smul_eq_mul,mul_sub]
  · intro x y hx hy
    rw [map_add,show F (x+y)-(l x+l y)-(F x-l x)-(F y-l y) =
      F (x+y)-F x-F y by ring]
    exact defect _ _ hx hy

def Fit (F : Hermitian → ℝ) (δ K : ℝ) : Prop :=
  ∃ l : Hermitian →ₗ[ℝ] ℝ, ∀ x, Ray x → |F x-l x| ≤ K*δ*‖x‖

private theorem improve (K A C : ℝ)
    (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (hk : 0 ≤ K) (far : K ≤ A+4.5*0.9^2)
    (chord : ((K+1/2)*1.04038-0.1435)^2 ≤ 19*(A-1))
    (cert : A+4.5*0.03392 ≤ C) (hc : 1.3132 ≤ C)
    (fit : Fit F δ K) : Fit F δ C := by
  obtain ⟨l,hl⟩ := fit
  let G := fun x => F x-l x
  obtain ⟨hg,dg⟩ := subtractLinear hom defect l
  have dim : Module.finrank ℝ Hermitian ≤ 4 := by
    rw [(WithLp.linearEquiv 1 ℝ (ℝ × Space)).finrank_eq,Module.finrank_prod,
      (WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq,Module.finrank_prod,
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq,Module.finrank_prod,Module.finrank_self]
  have nextFit : Fit G δ C := by
    apply Diagonal.ofSmallRelations Ray (fun _ _ h p => p.smul h) G
      (fun _ _ h p => hg _ _ h p.pos) _ (mul_nonneg (by linarith) hd)
    intro s t v hv card eq
    apply (le_abs_self _).trans
    exact pureRelation A C hd hg dg
      (fun _ _ hx hy => purePair A hd dg hl hk far chord hx hy)
      cert hc s t hv (by omega) eq
  obtain ⟨m,hm⟩ := nextFit
  refine ⟨l+m,fun x hx => ?_⟩
  rw [LinearMap.add_apply,← sub_sub]
  exact hm _ hx

/-- A single linear functional controls every pure ray. Only the defect and
homogeneity are required on the full cone. Two finite improvements avoid any
assumption that a worst input exists. -/
theorem pureUpper
    (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖) :
    ∃ l : Hermitian →ₗ[ℝ] ℝ, ∀ x, Ray x → |F x-l x| ≤ 1.3132*δ*‖x‖ := by
  have initial : Fit F δ 1.328 := by
    obtain ⟨l,hl⟩ := blochUpper F δ hd hom defect
    refine ⟨l,fun x hx => (hl x hx.pos).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hd)
      (norm_nonneg _)
  have middle := improve 1.328 1.163 1.316 hd hom defect (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) initial
  exact improve 1.316 1.1605 1.3132 hd hom defect (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) middle

end ConeStability.Two.Envelope
