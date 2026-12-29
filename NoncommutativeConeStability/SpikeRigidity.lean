import NoncommutativeConeStability.SpikeFive

noncomputable section
namespace ConeStability.Spike

def triple (a b c : ℝ) : Space := a • leaf 0 + b • leaf 1 + c • leaf 2

theorem tripleCoordinates (a b c : ℝ) :
    triple a b c = ![a,a+c,a+b,b+c,7*b/8+3*c/4] := by
  funext j
  fin_cases j <;> norm_num [triple,leaf,show digits 2 = ![0,8,0,8,6] by rfl,
    show digits 0 = ![8,8,8,0,0] by rfl,show digits 1 = ![0,0,8,8,7] by rfl]
  ring

/-- Every signed dependence is a scalar multiple of the displayed balance. -/
theorem rigidity (a b c d e f : ℝ)
    (eq : triple a b c = flipPoint (triple d e f)) :
    ∃ t : ℝ, a = 2*t ∧ b = 2*t ∧ c = 3*t ∧ d = 2*t ∧ e = 2*t ∧ f = 3*t := by
  rw [tripleCoordinates,tripleCoordinates] at eq
  have h : a = d := congrFun eq 0
  have i : a+c = e+f := congrFun eq 1
  have j : a+b = 7*e/8+3*f/4 := congrFun eq 2
  have k : b+c = d+f := congrFun eq 3
  have l : 7*b/8+3*c/4 = d+e := congrFun eq 4
  refine ⟨a/2,?_⟩
  repeat' apply And.intro
  all_goals linarith only [h,i,j,k,l]

theorem minimal (a b c d e f : ℝ)
    (eq : triple a b c = flipPoint (triple d e f))
    (missing : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨ e = 0 ∨ f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  obtain ⟨t,rfl,rfl,rfl,rfl,rfl,rfl⟩ := rigidity a b c d e f eq
  have h : t = 0 := by rcases missing with h|h|h|h|h|h <;> linarith
  simp [h]

theorem peakBound {G : Space → ℝ} (h : Background G) (x : Space) (hx : 0 ≤ x) :
    |extend G x| ≤ peak * ‖x‖ := by
  have hp : 0 ≤ peak * ‖x‖ := mul_nonneg (by norm_num [peak,cost,gain]) (norm_nonneg _)
  unfold extend
  split_ifs
  · exact (abs_of_nonneg hp).le
  · rw [abs_neg,abs_of_nonneg hp]
  · exact (h.small x hx).trans (mul_le_mul_of_nonneg_right
      (by norm_num [peak,cost,gain]) (norm_nonneg _))

theorem optimal {G : Space → ℝ} (h : Background G) (r : ℝ) :
    (∃ l : Space →ₗ[ℝ] ℝ, ∀ x, 0 ≤ x → |extend G x - l x| ≤ r * ‖x‖) ↔ peak ≤ r := by
  constructor
  · rintro ⟨l,hl⟩
    have pos (i : Fin 3) : extend G (leaf i) = peak := by
      rw [valueRay (show Ray (leaf i) from ⟨i,by rw [leafNorm,one_smul]⟩),leafNorm,mul_one]
    exact sixValues l hl pos (fun i => by rw [extendOdd h (leafPos i),pos])
  · intro hr
    refine ⟨0,fun x hx => ?_⟩
    rw [LinearMap.zero_apply,sub_zero]
    exact (peakBound h x hx).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

end ConeStability.Spike
