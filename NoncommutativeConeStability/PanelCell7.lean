import NoncommutativeConeStability.PanelTree

namespace ConeStability.Spike.Data

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def tree7 : Tree :=
  (.done 47 0)

theorem cover7 : panels.Covered (cloud (base 7)) :=
  Tree.sound tree7 _ (by decide +kernel)

end ConeStability.Spike.Data
