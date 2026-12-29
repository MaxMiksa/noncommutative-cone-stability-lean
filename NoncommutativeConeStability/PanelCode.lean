import NoncommutativeConeStability.PanelAssembly
import NoncommutativeConeStability.SpikeBoxes

noncomputable section
namespace ConeStability.Spike.Data

abbrev Code := Nat × Nat
def decode (p : Code) : Vertex := (point (vertex p.1), point (vertex p.2))
def cloud (s : List Code) : Set Vertex := {x | ∃ p ∈ s, decode p = x}

def bases : List (List Code) := [
  [(0,1), (5,4), (9,8), (41,48), (48,41), (8,9), (4,5), (1,0)],
  [(0,12), (16,15), (20,19), (165,5), (5,165), (19,20), (15,16), (12,0)],
  [(0,25), (29,28), (20,186), (177,9), (9,177), (186,20), (28,29), (25,0)],
  [(1,0), (168,5), (204,9), (40,41)],
  [(12,0), (58,59), (53,20), (56,57), (47,48), (49,50), (38,45), (40,46)],
  [(25,0), (86,87), (74,75), (56,162), (189,48), (160,112), (64,65), (40,66)],
  [(1,0), (12,0)],
  [(1,0), (25,0)],
  [(12,0), (25,0)]
  ]

def base (n : Nat) : List Code := bases.getD n []

end ConeStability.Spike.Data
