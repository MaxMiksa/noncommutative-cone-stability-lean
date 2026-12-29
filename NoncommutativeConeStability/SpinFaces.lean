import NoncommutativeConeStability.SpinFrame

noncomputable section
namespace ConeStability.Spin
open scoped RealInnerProductSpace

def Tip (i : Bool) (x : X) := ∃ j, 0 < x.1 ∧ x = x.1 • ray i j

def Face (i : Bool) (x : X) :=
  ∃ k m : Fin 3, k ≠ m ∧ ∃ b d : ℝ, 0 ≤ b ∧ 0 ≤ d ∧ 0 < b+d ∧
    x = b • ray i k + d • ray i m

end ConeStability.Spin
