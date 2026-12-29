import NoncommutativeConeStability.PanelSlopes

namespace ConeStability.Spike.Data

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem rows0 : (List.range' 0 10).all rowOK = true := by decide +kernel

theorem rows10 : (List.range' 10 10).all rowOK = true := by decide +kernel

theorem rows20 : (List.range' 20 10).all rowOK = true := by decide +kernel

theorem rows30 : (List.range' 30 10).all rowOK = true := by decide +kernel

theorem rows40 : (List.range' 40 10).all rowOK = true := by decide +kernel

end ConeStability.Spike.Data
