import NoncommutativeConeStability.PanelSlopes

namespace ConeStability.Spike.Data

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem rows100 : (List.range' 100 10).all rowOK = true := by decide +kernel

theorem rows110 : (List.range' 110 10).all rowOK = true := by decide +kernel

theorem rows120 : (List.range' 120 10).all rowOK = true := by decide +kernel

theorem rows130 : (List.range' 130 10).all rowOK = true := by decide +kernel

theorem rows140 : (List.range' 140 10).all rowOK = true := by decide +kernel

end ConeStability.Spike.Data
