import Std
namespace Workings.Catalogue
def reps1At0 : Array Nat := #[0]
def reps1 : Array Nat := (#[reps1At0] : Array (Array Nat)).flatten
def moves1At0 : Array Nat := #[0]
def moves1 : Array Nat := (#[moves1At0] : Array (Array Nat)).flatten
end Workings.Catalogue
