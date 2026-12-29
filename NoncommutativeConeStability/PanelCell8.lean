import NoncommutativeConeStability.PanelTree

namespace ConeStability.Spike.Data

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def tree8 : Tree :=
  (.done 48 0)

theorem cover8 : panels.Covered (cloud (base 8)) :=
  Tree.sound tree8 _ (by decide +kernel)

end ConeStability.Spike.Data
