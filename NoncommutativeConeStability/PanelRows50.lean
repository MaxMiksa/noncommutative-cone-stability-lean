import NoncommutativeConeStability.PanelSlopes

namespace ConeStability.Spike.Data

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem rows50 : (List.range' 50 10).all rowOK = true := by decide +kernel

theorem rows60 : (List.range' 60 10).all rowOK = true := by decide +kernel

theorem rows70 : (List.range' 70 10).all rowOK = true := by decide +kernel

theorem rows80 : (List.range' 80 10).all rowOK = true := by decide +kernel

theorem rows90 : (List.range' 90 10).all rowOK = true := by decide +kernel

end ConeStability.Spike.Data
