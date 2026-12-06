import Frame
import AllLinks
namespace Workings.Nine
open Workings.Catalogue
set_option maxHeartbeats 0
theorem verifiedLinks : reps8.all (fun g => checkLink (linkOf g)) = true := by native_decide

theorem ninePointMatching (H : Nat → Bool) (bounds : Bounded H) : Perfect H :=
  nine_from_checks covers8 verifiedLinks H bounds
#print axioms ninePointMatching
end Workings.Nine
