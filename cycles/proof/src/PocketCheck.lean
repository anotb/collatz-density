import PocketTree

namespace Winding.FirstPocket

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem checked : tree (2^19) 180 2 2 1 1 = true := by decide +kernel

#print axioms checked
end Winding.FirstPocket
