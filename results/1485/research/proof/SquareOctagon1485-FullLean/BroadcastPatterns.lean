import BroadcastMarks
open scoped BigOperators
namespace Broadcast1485
open Port

def periodThree : Placement := fun (x,y) p =>
  if (y-x)%3=0 then decide (p=E) else
  if (y-x)%3=1 then decide (p=N) else false

def oppositePair : Placement := fun _ p => decide (p=N ∨ p=S)

theorem pair_is_broadcast : covered2 oppositePair := by
  rintro ⟨l,p⟩
  rw [rec2_expanded]
  cases p <;> simp [normalReception2,oppositePair,on,cw,ccw,opposite]

theorem pair_local_count (l : Location) : localTowers oppositePair l = 2 := by
  rw [localTowers,portSum]; simp only [oppositePair]; decide

theorem period_three_is_broadcast : covered3 periodThree := by
  rintro ⟨⟨x,y⟩,p⟩
  rw [rec3_expanded]
  let q := (y-x)%3
  have hq₀ : 0 ≤ q := Int.emod_nonneg _ (by decide)
  have hq₁ : q < 3 := Int.emod_lt_of_pos _ (by decide)
  have hn : (y+1-x)%3 = (q+1)%3 := by dsimp [q]; omega
  have he : (y-(x+1))%3 = (q-1)%3 := by dsimp [q]; omega
  have hs : (y-1-x)%3 = (q-1)%3 := by dsimp [q]; omega
  have hw : (y-(x-1))%3 = (q+1)%3 := by dsimp [q]; omega
  have hr : (y-x)%3=q := rfl
  have hCases : q=0 ∨ q=1 ∨ q=2 := by omega
  cases p <;> rcases hCases with qr|qr|qr <;>
    norm_num [normalReception3,periodThree,cw,ccw,opposite,step,hn,he,hs,hw,hr,qr,on] <;> decide

theorem period_three_count (x y : ℤ) :
    localTowers periodThree (x,y) = if (y-x)%3=2 then 0 else 1 := by
  have h : (y-x)%3=0 ∨ (y-x)%3=1 ∨ (y-x)%3=2 := by omega
  rcases h with h|h|h <;>
    simp [localTowers,periodThree,portSum,h,on]

#print axioms pair_is_broadcast
#print axioms period_three_is_broadcast
#print axioms period_three_count
end Broadcast1485
