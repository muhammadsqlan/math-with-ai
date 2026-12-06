import Init
namespace Cylinder11
abbrev Col := BitVec 11
def size (a : Col) := a.cpop.toNat
def inside (a : Col) := (a &&& (a.rotateLeft 1 ||| a.rotateLeft 2)) == 0
def near (a b : Col) := (a &&& (b ||| b.rotateLeft 1 ||| b.rotateRight 1)) == 0
def apart (a b : Col) := (a &&& b) == 0

def firstOK (f : Col → Bool) : List Col → Prop
  | [] => True
  | b :: _ => f b = true
def valid : List Col → Prop
  | [] => True
  | a :: l => inside a = true ∧ firstOK (near a) l ∧
      firstOK (apart a) l.tail ∧ valid l
def weight : List Col → Nat
  | [] => 0
  | a :: l => size a + weight l

def columns : List Col := ((List.range 2048).map (BitVec.ofNat 11)).filter inside
def triples := columns.filter fun a => decide (size a = 3)
def pairs := columns.filter fun a => decide (size a = 2)
theorem mem_columns {a : Col} (ha : inside a = true) : a ∈ columns :=
  List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a.toNat, List.mem_range.mpr a.isLt, by simp⟩, ha⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem cert1 : columns.all (fun a => decide (size a ≤ 3)) = true := by decide +kernel
theorem cert2 : triples.all (fun a => columns.all (fun b =>
  !(near a b) || decide (size b ≤ 2))) = true := by decide +kernel
theorem cert3 : triples.all (fun a => pairs.all (fun b => !(near a b) ||
  columns.all (fun c => !(near b c && apart a c) || decide (size c ≤ 1)))) = true := by decide +kernel

theorem cap {a : Col} (ha : inside a = true) : size a ≤ 3 := by
  simpa using List.all_eq_true.mp cert1 a (mem_columns ha)
theorem cap2 {a b : Col} (ha : inside a = true) (hb : inside b = true)
    (h3 : size a = 3) (h : near a b = true) : size b ≤ 2 := by
  have mem : a ∈ triples := List.mem_filter.mpr ⟨mem_columns ha, by simp [h3]⟩
  have x := List.all_eq_true.mp (List.all_eq_true.mp cert2 a mem) b (mem_columns hb)
  simpa [h] using x
theorem cap3 {a b c : Col} (ha : inside a = true) (hb : inside b = true)
    (hc : inside c = true) (h3 : size a = 3) (h2 : size b = 2)
    (hab : near a b = true) (hbc : near b c = true) (hac : apart a c = true) :
    size c ≤ 1 := by
  have ma : a ∈ triples := List.mem_filter.mpr ⟨mem_columns ha, by simp [h3]⟩
  have mb : b ∈ pairs := List.mem_filter.mpr ⟨mem_columns hb, by simp [h2]⟩
  have x := List.all_eq_true.mp (List.all_eq_true.mp cert3 a ma) b mb
  simp [hab] at x
  simpa [hbc,hac] using x c (mem_columns hc)
theorem upper : (l : List Col) → valid l → weight l ≤ 2*l.length+1
  | [], _ => by decide
  | a :: tail, h => by
    rcases h with ⟨ha, hab, hac, ht⟩
    have h3 := cap ha
    by_cases ha2 : size a ≤ 2
    · have hh := upper tail ht
      simp only [weight, List.length_cons]
      omega
    · have ha3 : size a = 3 := by omega
      cases tail with
      | nil => simp [weight]; omega
      | cons b tail =>
        rcases ht with ⟨hb, hbc, _, hrest⟩
        have hb2 := cap2 ha hb ha3 hab
        by_cases hb1 : size b ≤ 1
        · have hh := upper tail hrest
          simp only [weight, List.length_cons]
          omega
        · have hbt : size b = 2 := by omega
          cases tail with
          | nil => simp [weight]; omega
          | cons c rest =>
            have c1 := cap3 ha hb hrest.1 ha3 hbt hab hbc hac
            have hh := upper rest hrest.2.2.2
            simp only [weight, List.length_cons]
            omega
termination_by structural l => l
def T (s : Fin 11) : Col := (1168 : Col).rotateRight s.val
def U (s : Fin 11) : Col := (2 : Col).rotateRight s.val
def block (s : Fin 11) : Nat → List Col
  | 0 => [T s]
  | k+1 => T s :: U s :: block (s+1) k
theorem tiles : ∀ s : Fin 11,
    inside (T s) = true ∧ inside (U s) = true ∧ near (T s) (U s) = true ∧
    near (U s) (T (s+1)) = true ∧ apart (T s) (T (s+1)) = true ∧
    apart (U s) (U (s+1)) = true ∧ size (T s) = 3 ∧ size (U s) = 1 := by decide +kernel
theorem head_block (s : Fin 11) (k : Nat) (f : Col → Bool) (h : f (T s) = true) :
    firstOK f (block s k) := by cases k <;> exact h
theorem second_block (s : Fin 11) (k : Nat) (f : Col → Bool) (h : f (U s) = true) :
    firstOK f (block s k).tail := by cases k with
    | zero => trivial
    | succ k => exact h
theorem block_ok (k : Nat) (s : Fin 11) : valid (block s k) := by
  induction k generalizing s with
  | zero => exact ⟨(tiles s).1, trivial, trivial, trivial⟩
  | succ k ih =>
    obtain ⟨a,b,c,d,e,f,_,_⟩ := tiles s
    exact ⟨a, c, head_block _ _ _ e, b, head_block _ _ _ d, second_block _ _ _ f, ih _⟩
theorem block_data (k : Nat) (s : Fin 11) :
    (block s k).length = 2*k+1 ∧ weight (block s k) = 4*k+3 := by
  induction k generalizing s with
  | zero => simp [block,weight,(tiles s).2.2.2.2.2.2.1]
  | succ k ih =>
    obtain ⟨_,_,_,_,_,_,ht,hu⟩ := tiles s
    obtain ⟨hl,hw⟩ := ih (s+1)
    simp only [block, List.length_cons, weight, ht, hu, hl, hw]
    constructor <;> omega

def evenBlock (k : Nat) : List Col := 137 :: 544 :: 4 :: block 0 k
theorem even_ok (k : Nat) : valid (evenBlock k) := by
  refine ⟨by decide, (show near 137 544 = true from by decide),
    (show apart 137 4 = true from by decide), by decide,
    (show near 544 4 = true from by decide), ?_, by decide, ?_, ?_, block_ok _ _⟩
  · exact head_block _ _ _ (by decide)
  · exact head_block _ _ _ (by decide)
  · exact second_block _ _ _ (by decide)
theorem even_data (k : Nat) : (evenBlock k).length=2*k+4 ∧ weight (evenBlock k)=4*k+9 := by
  obtain ⟨hl,hw⟩ := block_data k 0
  have r : size 137 = 3 ∧ size 544 = 2 ∧ size 4 = 1 := by decide
  simp only [evenBlock,weight,List.length_cons,r.1,r.2.1,r.2.2,hl,hw]
  exact ⟨trivial, by omega⟩

theorem maximum_packing (n : Nat) (hn : 4 ≤ n) :
    (∀ l : List Col, l.length=n → valid l → weight l ≤ 2*n+1) ∧
    (∃ l : List Col, l.length=n ∧ valid l ∧ weight l = 2*n+1) := by
  constructor
  · intro l hl hv
    simpa [← hl] using upper l hv
  · by_cases ho : n%2=1
    · obtain ⟨hl,hw⟩ := block_data (n/2) 0
      exact ⟨block 0 (n/2), by omega, block_ok _ _, by omega⟩
    · obtain ⟨hl,hw⟩ := even_data (n/2-2)
      exact ⟨evenBlock (n/2-2), by omega, even_ok _, by omega⟩
#print axioms maximum_packing
end Cylinder11
