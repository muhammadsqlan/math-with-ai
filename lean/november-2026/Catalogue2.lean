import Std
namespace Workings.Catalogue
def reps2At0 : Array Nat := #[0,1]
def reps2 : Array Nat := (#[reps2At0] : Array (Array Nat)).flatten
def moves2At0 : Array Nat := #[8,16777224]
def moves2 : Array Nat := (#[moves2At0] : Array (Array Nat)).flatten
end Workings.Catalogue
