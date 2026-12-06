import BroadcastGraph
open scoped BigOperators
namespace Broadcast1485
open Port

theorem portSum (f : Port → ℕ) : ∑ p, f p = f N + f E + f S + f W := by
  change ∑ p ∈ ({N,E,S,W}:Finset Port), f p = _
  simp [add_assoc]

def localTowers (T : Placement) (l : Location) : ℕ := ∑ p, on (T l p)
def keep (T : Placement) (l : Location) : ℕ :=
  if T l N || T l E || T l S || T l W then 2 else 0
def sent (T : Placement) (l : Location) (p : Port) : ℕ :=
  on (T l p) + on (T l (cw p) && T l (ccw p))
def supply (T : Placement) (l : Location) : ℕ := keep T l + ∑ p, sent T l p
def receive (T : Placement) (l : Location) : ℕ :=
  keep T l + ∑ p, sent T (step l p) (opposite p)

theorem supply_bound (T : Placement) (l : Location) :
    supply T l ≤ 3*localTowers T l := by
  rw [supply,localTowers,portSum,portSum]
  have h := mark_supply (T l N) (T l E) (T l S) (T l W)
  cases hN : T l N <;> cases hE : T l E <;> cases hS : T l S <;> cases hW : T l W <;>
    simp [keep,sent,cw,ccw,marksSent,occupancy,hN,hE,hS,hW,on] at h ⊢

def direct (T : Placement) (l : Location) (p : Port) : ℕ := on (T (step l p) (opposite p))
def weak (T : Placement) (l : Location) (p : Port) : ℕ :=
  on (T (step l p) (cw p)) + on (T (step l p) (ccw p))
def bonus (T : Placement) (l : Location) (p : Port) : ℕ :=
  on (T (step l p) (cw p) && T (step l p) (ccw p))

theorem on_le_one (b : Bool) : on b ≤ 1 := by cases b <;> decide
theorem weak_le_two (T : Placement) (l : Location) (p : Port) : weak T l p ≤ 2 :=
  add_le_add (on_le_one _) (on_le_one _)

theorem bonus_of_weak (T : Placement) (l : Location) (p : Port) (h : weak T l p = 2) :
    1 ≤ bonus T l p := by
  unfold weak at h
  cases h1 : T (step l p) (cw p) <;> cases h2 : T (step l p) (ccw p) <;>
    simp [h1,h2,bonus,on] at h ⊢

theorem incoming_marks (T : Placement) (l : Location) (p : Port) :
    sent T (step l p) (opposite p) = direct T l p + bonus T l p := by
  cases p <;> simp [sent,direct,bonus,cw,ccw,opposite,Bool.and_comm]

theorem empty_formula (T : Placement) (l : Location) (p : Port)
    (h : ∀ q, T l q = false) :
    reception3 T (l,p) =
      2*direct T l p + direct T l (ccw p)+direct T l (cw p)+weak T l p := by
  rw [rec3_expanded]
  unfold normalReception3 direct weak
  simp only [h,on,Bool.false_eq_true,if_false,zero_add,mul_zero]
  omega

theorem recv_bound (T : Placement) (cover : covered3 T) (l : Location) :
    2 ≤ receive T l := by
  by_cases he : ∀ p, T l p = false
  · have h (p : Port) := cover (l,p)
    simp only [empty_formula T l _ he] at h
    have found := empty_covered_needs_two_marks (direct T l N) (direct T l E)
      (direct T l S) (direct T l W) (weak T l N) (weak T l E) (weak T l S) (weak T l W)
      (bonus T l N) (bonus T l E) (bonus T l S) (bonus T l W)
      (on_le_one _) (on_le_one _) (on_le_one _) (on_le_one _)
      (weak_le_two _ _ _) (weak_le_two _ _ _) (weak_le_two _ _ _) (weak_le_two _ _ _)
      (bonus_of_weak _ _ _) (bonus_of_weak _ _ _) (bonus_of_weak _ _ _) (bonus_of_weak _ _ _)
      (h N) (h E) (h S) (h W)
    simp [receive,keep,he,portSum,incoming_marks]
    omega
  · push_neg at he
    obtain ⟨p,h⟩ := he
    have h' : T l p = true := by cases ht : T l p <;> simp_all
    cases p <;> simp [receive,keep,h']

theorem step_inj (p : Port) : Function.Injective (fun l => step l p) := by
  intro a b h
  have e := congrArg (fun l => step l (opposite p)) h
  simpa only [step_inv] using e

theorem each_transfer (T : Placement) (small large : Finset Location)
    (around : ∀ p, small.image (fun l => step l p) ⊆ large)
    (p : Port) :
    (∑ l ∈ small, sent T (step l p) (opposite p)) ≤ ∑ l ∈ large, sent T l (opposite p) := by
  have hi : (∑ l ∈ small.image (fun l => step l p), sent T l (opposite p)) =
      ∑ l ∈ small, sent T (step l p) (opposite p) :=
    Finset.sum_image (step_inj p).injOn
  rw [← hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (around p) (fun _ _ _ => Nat.zero_le _)

theorem swap_port_sum (f : Port → ℕ) :
    (∑ p, f (opposite p)) = ∑ p, f p := by
  simp only [portSum,opposite]
  omega

theorem total_transfer (T : Placement) (small large : Finset Location)
    (inside : small ⊆ large)
    (around : ∀ p, small.image (fun l => step l p) ⊆ large) :
    (∑ l ∈ small, receive T l) ≤ ∑ l ∈ large, supply T l := by
  unfold receive supply
  simp only [Finset.sum_add_distrib]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => Nat.zero_le _)
  · rw [Finset.sum_comm,Finset.sum_comm (s := large)]
    calc
      _ ≤ ∑ p, ∑ l ∈ large, sent T l (opposite p) :=
        Finset.sum_le_sum (fun p _ => each_transfer T small large around p)
      _ = _ := swap_port_sum (fun p => ∑ l ∈ large, sent T l p)

theorem finite_mark_bound (T : Placement) (H : covered3 T)
    (small large : Finset Location) (inside : small ⊆ large)
    (around : ∀ p, small.image (fun l => step l p) ⊆ large) :
    2*small.card ≤ 3*(∑ l ∈ large,localTowers T l) :=
  region_lower_bound small large _ _ _ (fun l _ => recv_bound T H l)
    (fun l _ => supply_bound T l) (total_transfer T small large inside around)

theorem two_tower_local_bound (T : Placement) (H : covered2 T) (l : Location) :
    2 ≤ localTowers T l := by
  have h (p : Port) := H (l,p)
  simp only [rec2_expanded] at h
  have hN := h N
  have hE := h E
  have hS := h S
  have hW := h W
  have dN := on_le_one (T (step l N) S)
  have dE := on_le_one (T (step l E) W)
  have dS := on_le_one (T (step l S) N)
  have dW := on_le_one (T (step l W) E)
  rw [localTowers,portSum]
  cases hn : T l N <;> cases he : T l E <;> cases hs : T l S <;> cases hw : T l W <;>
    simp [normalReception2,cw,ccw,opposite,hn,he,hs,hw] at hN hE hS hW ⊢ <;>
    simp only [on,Bool.false_eq_true,if_false,if_true] at hN hE hS hW dN dE dS dW ⊢ <;> omega

#print axioms finite_mark_bound
#print axioms two_tower_local_bound
end Broadcast1485
