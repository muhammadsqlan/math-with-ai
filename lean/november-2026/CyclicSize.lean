import CyclicGraph
namespace Workings.CyclicGraph
open Workings.Words

private theorem subset_size {w l : List Nat} (unique : w.Nodup) (mem : ∀ a ∈ w, a ∈ l) :
    w.length ≤ l.length := by
  induction w generalizing l with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha,hu⟩ := List.nodup_cons.mp unique
    have head := mem a (by simp)
    have sub : ∀ b ∈ w, b ∈ l.erase a := by
      intro b hb
      have ne : b ≠ a := fun h => ha (h ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (mem b (by simp [hb]))
    have h := ih hu sub
    rw [List.length_erase_of_mem head] at h
    have pos : 0<l.length := List.length_pos_of_mem head
    simp only [List.length_cons]; omega

private theorem at_first {xs : List Nat} {x} (hx : x ∈ xs) : xs[xs.idxOf x]! = x := by
  have eq : xs[xs.idxOf x]? = some x := by
    induction xs with
    | nil => simp at hx
    | cons a l ih =>
      by_cases ha : a=x
      · subst a; simp
      · have h : x ∈ l := by simpa [Ne.symm ha] using hx
        have diff : (a == x) = false := beq_eq_false_iff_ne.mpr ha
        simpa [List.idxOf_cons,diff] using ih h
  simp [List.getElem!_eq_getElem?_getD,eq]

theorem forest_size (xs : List Nat) (m : Nat) (covers : ∀ x<m, x ∈ xs) :
    (forest xs).length + m ≤ xs.length := by
  let isRoot := fun i => decide (xs.idxOf xs[i]! = i)
  let roots := (List.range xs.length).filter isRoot
  let marks := (List.range m).map (fun x => xs.idxOf x)
  have unique : marks.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro a b ha hb ne eq
    have aa := at_first (covers a (List.mem_range.mp ha))
    have bb := at_first (covers b (List.mem_range.mp hb))
    rw [eq] at aa
    exact ne (aa.symm.trans bb)
  have sub : ∀ a ∈ marks, a ∈ roots := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have elem := covers x (List.mem_range.mp hx)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (List.idxOf_lt_length_of_mem elem),
      decide_eq_true (congrArg (fun v => xs.idxOf v) (at_first elem))⟩
  have low := subset_size unique sub
  simp only [marks,List.length_map,List.length_range] at low
  have part := List.length_eq_countP_add_countP (l:=List.range xs.length) isRoot
  rw [List.length_range,List.countP_eq_length_filter (p:=isRoot)] at part
  have size : (forest xs).length = (List.range xs.length).countP (fun i => decide (¬ isRoot i = true)) := by
    rw [forest,List.length_filterMap_eq_countP]
    congr 1; funext i
    by_cases h : xs.idxOf xs[i]! = i <;> simp only [h,if_true,if_false,isRoot,decide_true,
      decide_false,Option.isSome_some,Option.isSome_none] <;> decide
  change m ≤ ((List.range xs.length).filter isRoot).length at low
  omega

private theorem occurs (d a b p : Nat) (us : List Nat) (x : Nat)
    (h : x ∈ us ∨ x=0 ∨ (d=0 ∧ (x=a ∨ x=b))) : x ∈ layout d a b p us := by
  induction us generalizing p with
  | nil =>
    cases h with
    | inl no => simp at no
    | inr h =>
      rcases h with rfl|⟨rfl,rfl|rfl⟩
      · by_cases hd : d=0 <;> by_cases he : d=1 <;> simp [layout,tailLayout,hd,he]
      · simp [layout,tailLayout]
      · simp [layout,tailLayout]
  | cons u us ih =>
    rw [layout,List.mem_append]
    rcases h with hin|other
    · cases List.mem_cons.mp hin with
      | inl eq => simp [eq]
      | inr tail => exact Or.inr (ih _ (Or.inl tail))
    · exact Or.inr (ih _ (Or.inr other))

def blockCount (d k : Nat) := if d=0 then k+3 else k+1

theorem enough_blocks (d k : Nat) (x : Nat) (h : x < blockCount d k) : x ∈ cyclicBlocks d k := by
  apply occurs
  by_cases zero : x=0
  · exact Or.inr (Or.inl zero)
  by_cases hk : x≤k
  · apply Or.inl; exact List.mem_map.mpr ⟨x-1, List.mem_range.mpr (by omega), by omega⟩
  · unfold blockCount at h
    split at h
    · exact Or.inr (Or.inr ⟨by assumption,by omega⟩)
    · omega

theorem edge_budget (d k : Nat) :
    (forest (cyclicBlocks d k)).length + blockCount d k ≤ (cyclicBlocks d k).length :=
  forest_size _ _ (enough_blocks d k)
private theorem layout_len (d a b p : Nat) (us : List Nat) :
    (layout d a b p us).length = 3*us.length + (if d=0 then 9 else if d=1 then 4 else 5) := by
  induction us generalizing p with
  | nil => by_cases hd : d=0 <;> by_cases he : d=1 <;> simp [layout,tailLayout,hd,he]
  | cons u us ih => simp [layout,ih]; omega

private theorem params {n : Nat} (hn : 3<n) (odd : n%2=1) :
    ∃ d k, d<3 ∧ 3*k+(if d=0 then 9 else 3+d)=n ∧
      (cyclicBlocks d k).length=n ∧ blockCount d k=n/3 := by
  have h (d k : Nat) : (cyclicBlocks d k).length =
      3*k + (if d=0 then 9 else if d=1 then 4 else 5) := by simp [cyclicBlocks,layout_len]
  have split : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases split with e|e|e
  · refine ⟨0,n/3-3,by decide,?_⟩; simp [h,blockCount]; omega
  · refine ⟨1,n/3-1,by decide,?_⟩; simp [h,blockCount]; omega
  · refine ⟨2,n/3-1,by decide,?_⟩; simp [h,blockCount]; omega

def Legal (n : Nat) (W : List (Nat × Nat)) :=
  ∀ e ∈ W, e.1<n ∧ e.2<n ∧ e.1≠e.2

private theorem legal_forest (xs : List Nat) : Legal xs.length (forest xs) := by
  intro e he
  obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp he
  have hi' := List.mem_range.mp hi
  change (if xs.idxOf xs[i]! = i then none else some (xs.idxOf xs[i]!,i)) = some e at eq
  split at eq
  · contradiction
  · injection eq with same
    subst e
    have member : xs[i]! ∈ xs := by simp [getElem!_pos,hi']
    exact ⟨List.idxOf_lt_length_of_mem member,hi',by assumption⟩

def JoinsColor (n a : Nat) (W : List (Nat × Nat)) :=
  ∀ cut : Nat → Bool, ColorClosed n a cut → (∀ e ∈ W, cut e.1=cut e.2) →
    ∀ i<n, ∀ j<n, cut i=cut j

/-- Wild edges of the sharp cardinality upper bound for every odd cyclic coloring. -/
theorem roundRobin_odd {n : Nat} (hn : 3≤n) (odd : n%2=1) :
    ∃ W, Legal n W ∧ W.length ≤ n-n/3 ∧ ∀ a<n, JoinsColor n a W := by
  by_cases three : n=3
  · subst n
    refine ⟨[(0,1),(1,2)], (by intro e he; simp at he; rcases he with rfl|rfl <;> decide),by decide,?_⟩
    intro a ha cut _ hs i hi j hj
    have h₁ := hs (0,1) (by decide)
    have h₂ := hs (1,2) (by decide)
    have eq (v : Nat) (hv : v<3) : cut v = cut 1 := by
      have e : v=0 ∨ v=1 ∨ v=2 := by omega
      rcases e with rfl|rfl|rfl
      · exact h₁
      · rfl
      · exact h₂.symm
    exact (eq i hi).trans (eq j hj).symm
  · obtain ⟨d,k,hd,sum,len,blocks⟩ := params (by omega) odd
    refine ⟨forest (cyclicBlocks d k),len ▸ legal_forest _,?_,?_⟩
    · have le := edge_budget d k
      rw [len,blocks] at le
      omega
    · intro a ha
      unfold JoinsColor
      rw [← len] at ha ⊢
      exact every_color_connected hd (sum ▸ odd) a ha

#print axioms roundRobin_odd
end Workings.CyclicGraph
