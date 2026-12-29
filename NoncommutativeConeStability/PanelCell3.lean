import NoncommutativeConeStability.PanelTree

namespace ConeStability.Spike.Data

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def tree3 : Tree :=
  (.fork (168,5) (204,9) (1,0) (40,41)
    (.fork (168,5) (40,41) (42,3) (42,3)
    (.done 107 108)
    (.done 20 21))
    (.fork (204,9) (40,41) (146,147) (146,147)
    (.fork (204,9) (146,147) (205,206) (205,206)
    (.done 183 184)
    (.fork (205,206) (146,147) (236,237) (236,237)
    (.fork (205,206) (236,237) (230,208) (230,208)
    (.fork (205,206) (230,208) (229,210) (229,210)
    (.done 327 328)
    (.done 267 268))
    (.done 273 274))
    (.fork (236,237) (146,147) (144,145) (144,145)
    (.done 321 322)
    (.done 81 82))))
    (.fork (146,147) (40,41) (64,113) (64,113)
    (.done 121 122)
    (.fork (64,113) (40,41) (38,39) (38,39)
    (.done 127 128)
    (.done 18 19)))))

theorem cover3 : panels.Covered (cloud (base 3)) :=
  Tree.sound tree3 _ (by decide +kernel)

end ConeStability.Spike.Data
