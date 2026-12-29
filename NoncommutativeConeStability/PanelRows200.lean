import NoncommutativeConeStability.PanelSlopes

namespace ConeStability.Spike.Data

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem rows200 : (List.range' 200 10).all rowOK = true := by decide +kernel

theorem rows210 : (List.range' 210 10).all rowOK = true := by decide +kernel

theorem rows220 : (List.range' 220 10).all rowOK = true := by decide +kernel

theorem rows230 : (List.range' 230 10).all rowOK = true := by decide +kernel

theorem rows240 : (List.range' 240 10).all rowOK = true := by decide +kernel

end ConeStability.Spike.Data
