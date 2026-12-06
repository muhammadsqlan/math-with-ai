import LadderWitness
namespace Workings.LadderWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem baseBalance : census [] = (254,725) := by native_decide
#print axioms baseBalance
theorem widthThree15 : census [(1,16352)] = (1219,3186) := by native_decide
#print axioms widthThree15
theorem widthThree16 : census [(11,16320),(31,16000)] = (2270,6129) := by native_decide
#print axioms widthThree16
theorem widthFour16 : census [(11,16128),(63,13312)] = (6713,17533) := by native_decide
#print axioms widthFour16
end Workings.LadderWitness
