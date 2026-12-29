import NoncommutativeConeStability.PanelSlopes

namespace ConeStability.Spike.Data

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem rows300 : (List.range' 300 10).all rowOK = true := by decide +kernel

theorem rows310 : (List.range' 310 10).all rowOK = true := by decide +kernel

theorem rows320 : (List.range' 320 10).all rowOK = true := by decide +kernel

theorem rows330 : (List.range' 330 9).all rowOK = true := by decide +kernel

end ConeStability.Spike.Data
