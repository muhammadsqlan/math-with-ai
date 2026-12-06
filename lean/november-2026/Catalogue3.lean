import Std
namespace Workings.Catalogue
def reps3At0 : Array Nat := #[0,4,6,7]
def reps3 : Array Nat := (#[reps3At0] : Array (Array Nat)).flatten
def moves3At0 : Array Nat := #[136,16777345,16777352,33554568,16777282,33554449,33554512,50331784]
def moves3 : Array Nat := (#[moves3At0] : Array (Array Nat)).flatten
end Workings.Catalogue
