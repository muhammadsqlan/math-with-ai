import Init
namespace Whirl934

inductive Color | a | b | c deriving DecidableEq
open Color

def next : Color → Color | a => b | b => c | c => a
def mark (j x : Color) : Nat := if j = x then 1 else 0
def count (j : Color) : List Color → Nat
  | [] => 0
  | x :: xs => mark j x + count j xs

theorem count_append (j : Color) (xs ys : List Color) :
    count j (xs ++ ys) = count j xs + count j ys := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih => simp [count, ih, Nat.add_assoc]

abbrev Word := List Color
def Valid (w : Word) := ∀ j, 2 ≤ count j w
def old : Word → Color | [] => a | i :: _ => i
def free : Word → Bool | [] => false | i :: xs => decide (2 ≤ count i xs)
def out (w : Word) := if free w then next (old w) else old w
/-- The head is the next coordinate to visit. After the update it moves to the back. -/
def step : Word → Word | [] => [] | i :: xs => xs ++ [out (i :: xs)]
def held (j : Color) (w : Word) := if free w then 0 else mark j (old w)
def move (j : Color) (w : Word) := if free w then mark j (old w) else 0
def readC (j : Color) (w : Word) := mark j (old w)
def writeC (j : Color) (w : Word) := mark j (out w)

@[simp] theorem len_step (w : Word) : (step w).length = w.length := by
  cases w <;> simp [step]

theorem step_valid {w : Word} (hw : Valid w) : Valid (step w) := by
  cases w with
  | nil => exact hw
  | cons x xs =>
    intro j
    have hj := hw j
    simp only [step, count_append, count, Nat.add_zero]
    simp only [count] at hj
    by_cases h : 2 ≤ count x xs
    · by_cases e : j = x
      · subst j; omega
      · simp [mark, e] at hj; omega
    · simpa [out, free, old, h, Nat.add_comm] using hj

theorem held_tight (j : Color) (w : Word) (h : 0 < held j w) :
    count j w ≤ 2 := by
  cases w with
  | nil => simp [count]
  | cons x xs =>
    by_cases hf : 2 ≤ count x xs
    · simp [held, free, hf] at h
    · by_cases e : j = x
      · subst j; simp [count, mark]; omega
      · simp [held, free, old, hf, mark, e] at h

theorem read_split (j : Color) (w : Word) :
    readC j w = held j w + move j w := by
  cases h : free w <;> simp [readC, held, move, h]

theorem write_split (j : Color) (w : Word) :
    writeC (next j) w = held (next j) w + move j w := by
  cases h : free w <;> cases k : old w <;> cases j <;>
    simp [writeC, out, held, move, h, k, next, mark]

def walk {α : Type} (f : α → α) : Nat → α → α
  | 0, w => w
  | k+1, w => walk f k (f w)

def total {α : Type} (f : α → α) (g : α → Nat) : Nat → α → Nat
  | 0, _ => 0
  | k+1, w => g w + total f g k (f w)

theorem walk_add {α : Type} (f : α → α) (u v : Nat) (w : α) :
    walk f (u+v) w = walk f v (walk f u w) := by
  induction u generalizing w with
  | zero => simp [walk]
  | succ u ih => rw [Nat.succ_add]; exact ih (f w)

theorem total_add {α : Type} (f : α → α) (g : α → Nat) (u v : Nat) (w : α) :
    total f g (u+v) w = total f g u w + total f g v (walk f u w) := by
  induction u generalizing w with
  | zero => simp [total, walk]
  | succ u ih => simp only [Nat.succ_add, total, walk]; rw [ih]; omega

theorem total_split {α : Type} (f : α → α) {g p q : α → Nat}
    (he : ∀ x, g x = p x + q x) (k : Nat) (w : α) :
    total f g k w = total f p k w + total f q k w := by
  induction k generalizing w with
  | zero => simp [total]
  | succ k ih => simp only [total]; rw [he, ih]; omega

theorem len_walk (k : Nat) (w : Word) : (walk step k w).length = w.length := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => exact (ih (step w)).trans (len_step w)

theorem valid_walk (k : Nat) {w : Word} (hw : Valid w) : Valid (walk step k w) := by
  induction k generalizing w with
  | zero => exact hw
  | succ k ih => exact ih (step_valid hw)
theorem read_prefix (j : Color) (xs tail : Word) :
    total step (readC j) xs.length (xs ++ tail) = count j xs := by
  induction xs generalizing tail with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append, total, count, readC, old, step,
      List.append_assoc]
    rw [ih]

theorem write_prefix (j : Color) (xs tail : Word) :
    count j (walk step xs.length (xs ++ tail)) =
      count j tail + total step (writeC j) xs.length (xs ++ tail) := by
  induction xs generalizing tail with
  | nil => simp [walk, total]
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append, walk, total, step, List.append_assoc]
    rw [ih, count_append]
    simp only [count, Nat.add_zero, writeC]
    omega

/-- A block of one complete turn beginning with a held j has at least as many holds of next j. -/
theorem block (j : Color) (w : Word) (hw : Valid w) (hh : 0 < held j w) :
    total step (held j) w.length w ≤ total step (held (next j)) w.length w := by
  have hr := read_prefix j w []
  have hv := write_prefix (next j) w []
  simp only [List.append_nil, count, Nat.zero_add] at hr hv
  rw [total_split step (read_split j)] at hr
  rw [total_split step (write_split j)] at hv
  have ht := held_tight j w hh
  have hmin := valid_walk w.length hw (next j)
  omega

theorem held_le_one (j : Color) (w : Word) : held j w ≤ 1 := by
  cases hf : free w <;> by_cases he : j = old w <;> simp [held, hf, mark, he]

theorem held_le_length (j : Color) (k : Nat) (w : Word) :
    total step (held j) k w ≤ k := by
  induction k generalizing w with
  | zero => simp [total]
  | succ k ih =>
    simp only [total]; have := ih (step w); have := held_le_one j w; omega

/-- Discard individual visits or consume a full block. The last partial block costs at most n-1. -/
theorem greedy (j : Color) (n : Nat) (hn : 0 < n) (k : Nat) (w : Word)
    (hl : w.length = n) (hw : Valid w) :
    total step (held j) k w ≤ total step (held (next j)) k w + (n-1) := by
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases hk : k < n
    · have := held_le_length j k w; omega
    · have hkpos : 0 < k := by omega
      by_cases hh : 0 < held j w
      · have hb := block j w hw hh
        rw [hl] at hb
        have hi := ih (k-n) (by omega) (walk step n w) ((len_walk n w).trans hl)
          (valid_walk n hw)
        have hsum : k = n + (k-n) := by omega
        calc
          total step (held j) k w = total step (held j) n w +
              total step (held j) (k-n) (walk step n w) := by
                simpa only [← hsum] using total_add step (held j) n (k-n) w
          _ ≤ total step (held (next j)) n w +
              total step (held (next j)) (k-n) (walk step n w) + (n-1) := by omega
          _ = total step (held (next j)) k w + (n-1) := by
                rw [← total_add, ← hsum]
      · cases k with
        | zero => omega
        | succ k =>
          have hi := ih k (by omega) (step w) ((len_step w).trans hl) (step_valid hw)
          simp only [total]; omega

theorem repeat_total {α : Type} (f : α → α) (g : α → Nat) (p : Nat) (x : α)
    (h : walk f p x = x) (r : Nat) :
    total f g (r*p) x = r * total f g p x := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [Nat.succ_mul, Nat.add_comm (r*p) p, total_add, h, ih, Nat.succ_mul, Nat.add_comm]

theorem period_held_le (j : Color) (w : Word) (hw : Valid w) (hn : 0 < w.length)
    (p : Nat) (hp : walk step p w = w) :
    total step (held j) p w ≤ total step (held (next j)) p w := by
  have h := greedy j w.length hn (w.length*p) w rfl hw
  rw [repeat_total step _ p w hp, repeat_total step _ p w hp] at h
  apply Nat.le_of_not_lt
  intro hbad
  have hmul := Nat.mul_le_mul_left w.length hbad
  rw [Nat.mul_succ] at hmul
  omega
theorem single_flow (j : Color) (w : Word) :
    count j (step w) + readC j w = count j w + writeC j w := by
  cases w with
  | nil => rfl
  | cons x xs =>
    simp [step, count_append, count, readC, old, writeC, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc]

theorem flow (j : Color) (p : Nat) (w : Word) :
    count j (walk step p w) + total step (readC j) p w =
      count j w + total step (writeC j) p w := by
  induction p generalizing w with
  | zero => rfl
  | succ p ih =>
    have hh := ih (step w)
    have hm := single_flow j w
    simp only [walk, total]; omega

theorem period_reads_eq (j : Color) (w : Word) (hw : Valid w) (hn : 0 < w.length)
    (p : Nat) (hp : walk step p w = w) :
    total step (readC j) p w = total step (readC (next j)) p w := by
  have hflow := flow (next j) p w
  rw [hp, total_split step (read_split (next j)), total_split step (write_split j)] at hflow
  have ha := period_held_le a w hw hn p hp
  have hb := period_held_le b w hw hn p hp
  have hc := period_held_le c w hw hn p hp
  rw [total_split step (read_split j), total_split step (read_split (next j))]
  cases j <;> simp only [next] at * <;> omega

theorem tot_letters (k : Nat) (w : Word) :
    total step (readC a) k w + total step (readC b) k w +
      total step (readC c) k w = k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    have hi := ih (step w)
    have h1 : readC a w + readC b w + readC c w = 1 := by
      cases hh : old w <;> simp [readC, hh, mark]
    simp only [total]; omega

/-- After a full scan the cursor once again points to the first coordinate. -/
def sweep (w : Word) := walk step w.length w
@[simp] theorem len_sweep (w : Word) : (sweep w).length = w.length := len_walk _ _

theorem walk_rows (k : Nat) (w : Word) :
    walk sweep k w = walk step (k*w.length) w := by
  induction k generalizing w with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk, ih, len_sweep, Nat.succ_mul, Nat.add_comm (k*w.length), walk_add]; rfl

theorem read_rows (j : Color) (k : Nat) (w : Word) :
    total sweep (count j) k w = total step (readC j) (k*w.length) w := by
  induction k generalizing w with
  | zero => simp [total]
  | succ k ih =>
    have hr := read_prefix j w []
    rw [List.append_nil] at hr
    rw [total, ih, len_sweep, Nat.succ_mul, Nat.add_comm (k*w.length), total_add, hr]; rfl

theorem claim934 (n L : Nat) (w : Word) (j : Color) (hlen : w.length = n)
    (hn : 11 ≤ n) (hw : Valid w) (hcycle : walk sweep L w = w) :
    3 * total sweep (count j) L w = n*L := by
  have hp := (walk_rows L w).symm.trans hcycle
  have hpos : 0 < w.length := by omega
  have ha := period_reads_eq a w hw hpos (L*w.length) hp
  have hb := period_reads_eq b w hw hpos (L*w.length) hp
  have hs := tot_letters (L*w.length) w
  rw [read_rows, ← hlen, Nat.mul_comm w.length L]
  cases j <;> simp only [next] at * <;> omega

#print axioms claim934
end Whirl934
