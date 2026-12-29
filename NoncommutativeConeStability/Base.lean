import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ConeStability
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def ConeBound (C : X → Prop) (K : ℝ) : Prop :=
  ∀ (F : X → ℝ) (δ : ℝ), 0 ≤ δ →
    (∀ (t : ℝ) (x : X), 0 ≤ t → C x → F (t • x) = t * F x) →
    (∀ x y, C x → C y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖) →
    ∃ l : X →ₗ[ℝ] ℝ, ∀ x, C x → |F x - l x| ≤ K * δ * ‖x‖
end ConeStability
