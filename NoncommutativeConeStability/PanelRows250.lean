import NoncommutativeConeStability.PanelSlopes

namespace ConeStability.Spike.Data

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem rows250 : (List.range' 250 10).all rowOK = true := by decide +kernel

theorem rows260 : (List.range' 260 10).all rowOK = true := by decide +kernel

theorem rows270 : (List.range' 270 10).all rowOK = true := by decide +kernel

theorem rows280 : (List.range' 280 10).all rowOK = true := by decide +kernel

theorem rows290 : (List.range' 290 10).all rowOK = true := by decide +kernel

end ConeStability.Spike.Data
