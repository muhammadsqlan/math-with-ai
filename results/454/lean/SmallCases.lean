-- The original report checks eight blocks at each of times zero, one and two.
import Planar172

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace Planar172

theorem throughTwo : ∀ n : Fin 3, ∀ b : Fin 8,
    4^(n.val+2) * count n.val b.val = 2^(area n.val) * weight n.val b.val := by
  decide +kernel

end Planar172
