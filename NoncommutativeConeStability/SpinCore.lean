import NoncommutativeConeStability.Chart

noncomputable section
namespace ConeStability.Spin

abbrev V := EuclideanSpace ℝ (Fin 5)
abbrev X := ℝ × V
def pos (x : X) := ‖x.2‖ ≤ x.1
def size (x : X) := (x.1 + ‖x.2‖)/2

def q : ℝ := 0.49
def s := Real.sqrt (1-q^2)
def B : ℝ := 0.45
def A := Real.sqrt (2*(1-B^2))
def c := (1+A*s+B*q)/2
def n := (1+Real.sqrt (q^2+s^2/4))/2
def M := B*q-A*s/2
def l : ℝ := 0.8
def f := (Real.sqrt (A^2+B^2)-1)/2

end ConeStability.Spin
