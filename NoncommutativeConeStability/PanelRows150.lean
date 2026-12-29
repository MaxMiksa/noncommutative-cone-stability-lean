import NoncommutativeConeStability.PanelSlopes

namespace ConeStability.Spike.Data

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem rows150 : (List.range' 150 10).all rowOK = true := by decide +kernel

theorem rows160 : (List.range' 160 10).all rowOK = true := by decide +kernel

theorem rows170 : (List.range' 170 10).all rowOK = true := by decide +kernel

theorem rows180 : (List.range' 180 10).all rowOK = true := by decide +kernel

theorem rows190 : (List.range' 190 10).all rowOK = true := by decide +kernel

end ConeStability.Spike.Data
