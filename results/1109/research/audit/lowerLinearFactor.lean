import Std
namespace Fence1109
theorem lowerLinearFactor (b d u v w : Int) (hbd : b ≤ d)
    (hlc : u*w ≤ v*v) :
    (u+b*v)*(v+d*w) ≤ (v+b*w)*(u+d*v) := by
  have h := Int.mul_nonneg (show 0 ≤ d-b by omega)
    (show 0 ≤ v*v-u*w by omega)
  have e : (v+b*w)*(u+d*v) - (u+b*v)*(v+d*w) =
      (d-b)*(v*v-u*w) := by grind
  omega
end Fence1109
#print axioms Fence1109.lowerLinearFactor
