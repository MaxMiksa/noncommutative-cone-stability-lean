import NoncommutativeConeStability.Base
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace ConeStability.Two
noncomputable section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
structure Axis (C : X → Prop) (S : X) where
  p : X →ₗ[ℝ] ℝ
  q : X →ₗ[ℝ] ℝ
  u : X →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)
  Q : X
  top : p S = 1
  diag : u S = 0
  proj : C Q
  size : ‖Q‖ ≤ 1
  pQ : p Q = 0
  qQ : q Q = 1
  uQ : u Q = 0
  bounds : ∀ x, C x → 0 ≤ p x ∧ p x ≤ ‖x‖ ∧ 0 ≤ q x ∧ q x ≤ ‖x‖
  variance : ∀ x, C x → (‖x‖-p x)^2 + ‖u x‖^2 ≤ ‖x‖*(‖x‖-p x)
  inside : ∀ x, ‖u x‖ ≤ p x → ‖u x‖ ≤ q x → C x
  norm : ∀ x, C x → ‖x‖ ≤ max (p x) (q x) + ‖u x‖

def Near (C : X → Prop) : Prop :=
  ∀ (F : X → ℝ) (δ : ℝ), 0 ≤ δ →
  (∀ (t : ℝ) x, 0 ≤ t → C x → F (t • x) = t * F x) →
  (∀ x y, C x → C y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖) →
  (∀ x, C x → |F x| ≤ 4/3*δ*‖x‖) →
  ∀ (ι : Type) (s t : Finset ι) (v : ι → X), (∀ i, C (v i)) →
  (∑ i ∈ s, v i) = ∑ i ∈ t, v i → ‖∑ i ∈ s, v i‖ = 1 →
  (∑ i ∈ s, ‖v i‖) + (∑ i ∈ t, ‖v i‖) ≤ 2.0036 →
  |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤ (20009/15027)*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖))
end
end ConeStability.Two
