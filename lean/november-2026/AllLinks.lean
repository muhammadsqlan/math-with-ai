import Iso
import Catalogue1
import Catalogue2
import Catalogue3
import Catalogue4
import Catalogue5
import Catalogue6
import Catalogue7
import Catalogue8
namespace Workings.Catalogue
theorem covers1 : Covers 1 reps1 := next_covers zero_covers (moves:=moves1) (by native_decide)
theorem covers2 : Covers 2 reps2 := next_covers covers1 (moves:=moves2) (by native_decide)
theorem covers3 : Covers 3 reps3 := next_covers covers2 (moves:=moves3) (by native_decide)
theorem covers4 : Covers 4 reps4 := next_covers covers3 (moves:=moves4) (by native_decide)
theorem covers5 : Covers 5 reps5 := next_covers covers4 (moves:=moves5) (by native_decide)
theorem covers6 : Covers 6 reps6 := next_covers covers5 (moves:=moves6) (by native_decide)
theorem covers7 : Covers 7 reps7 := next_covers covers6 (moves:=moves7) (by native_decide)
theorem covers8 : Covers 8 reps8 := next_covers covers7 (moves:=moves8) (by native_decide)
#print axioms covers8
end Workings.Catalogue
