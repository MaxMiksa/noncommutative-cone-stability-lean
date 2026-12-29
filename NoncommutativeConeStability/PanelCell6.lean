import NoncommutativeConeStability.PanelTree

namespace ConeStability.Spike.Data

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def tree6 : Tree :=
  (.done 46 0)

theorem cover6 : panels.Covered (cloud (base 6)) :=
  Tree.sound tree6 _ (by decide +kernel)

end ConeStability.Spike.Data
