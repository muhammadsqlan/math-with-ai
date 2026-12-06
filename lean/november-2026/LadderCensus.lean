import Ladder
namespace Workings.Ladder
theorem baseCount : balance base = ⟨2,254,725⟩ := by native_decide
#print axioms baseCount
theorem onePointCensus : census false = oneExpected := by native_decide
#print axioms onePointCensus
theorem twoPointCensus : census true = twoExpected := by native_decide
#print axioms twoPointCensus
end Workings.Ladder
