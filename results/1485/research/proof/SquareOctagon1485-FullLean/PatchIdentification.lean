import FullDensity
import Mathlib.Data.Matrix.Notation
namespace Broadcast1485
open Port

def octagonCycle (x y : ℤ) : Fin 8 → Vertex :=
  ![((x,y),E),((x+1,y),W),((x+1,y),N),((x+1,y+1),S),
    ((x+1,y+1),W),((x,y+1),E),((x,y+1),S),((x,y),N)]

theorem octagonCycle_step (x y : ℤ) (i : Fin 8) :
    adjacent (octagonCycle x y i) (octagonCycle x y (i+1)) := by
  fin_cases i
  · change adjacent (octagonCycle x y 0) (octagonCycle x y 1)
    simp [octagonCycle,adjacent,next,step,cw,ccw,opposite]
  · change adjacent (octagonCycle x y 1) (octagonCycle x y 2)
    simp [octagonCycle,adjacent,next,step,cw,ccw,opposite,Matrix.cons_val]
  · change adjacent (octagonCycle x y 2) (octagonCycle x y 3)
    simp [octagonCycle,adjacent,next,step,cw,ccw,opposite,Matrix.cons_val]
  · change adjacent (octagonCycle x y 3) (octagonCycle x y 4)
    simp [octagonCycle,adjacent,next,step,cw,ccw,opposite,Matrix.cons_val]
  · change adjacent (octagonCycle x y 4) (octagonCycle x y 5)
    simp [octagonCycle,adjacent,next,step,cw,ccw,opposite,Matrix.cons_val]
  · change adjacent (octagonCycle x y 5) (octagonCycle x y 6)
    simp [octagonCycle,adjacent,next,step,cw,ccw,opposite,Matrix.cons_val]
  · change adjacent (octagonCycle x y 6) (octagonCycle x y 7)
    simp [octagonCycle,adjacent,next,step,cw,ccw,opposite,Matrix.cons_val]
  · change adjacent (octagonCycle x y 7) (octagonCycle x y 0)
    simp [octagonCycle,adjacent,next,step,cw,ccw,opposite,Matrix.cons_val]

theorem octagonCycle_vertices (x y : ℤ) : octagon x y = Finset.univ.image (octagonCycle x y) := by
  ext v
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro hv
    simp only [octagon,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with h|h|h|h|h|h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
    · exact ⟨4,h.symm⟩
    · exact ⟨5,h.symm⟩
    · exact ⟨6,h.symm⟩
    · exact ⟨7,h.symm⟩
  · rintro ⟨k,rfl⟩
    fin_cases k <;> simp [octagon,octagonCycle,Matrix.cons_val]

#print axioms octagonCycle_step
#print axioms octagonCycle_vertices
end Broadcast1485
