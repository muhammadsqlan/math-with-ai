import Std
namespace Workings

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => change total n f + f n = total n g + g n; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem total_mono {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem total_const (n c : Nat) : total n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Nat.succ_mul]

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_factor (n c : Nat) (f : Nat → Nat) :
    total n (fun i => c * f i) = c * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Nat.mul_add]

theorem total_swap (a b : Nat) (f : Nat → Nat → Nat) :
    total a (fun i => total b (f i)) = total b (fun j => total a (fun i => f i j)) := by
  induction a with
  | zero => simp [total, total_const]
  | succ a ih => simp only [total, ih, total_add]

def hit (x y : Nat) := if x = y then 1 else 0

theorem total_hit (n k : Nat) : total n (fun i => hit i k) = if k < n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n (fun i => hit i k) + hit n k = _
    rw [ih]; unfold hit; split <;> split <;> split <;> omega

theorem mod_cancel {k a b m : Nat} (ha : a < m) (hb : b < m)
    (h : (k+a)%m = (k+b)%m) : a=b := by
  have h' := congrArg (fun v => (m-k%m+v)%m) h
  simp only [Nat.add_mod_mod] at h'
  rw [← Nat.mod_add_mod k m a, ← Nat.mod_add_mod k m b] at h
  have h'' := congrArg (fun v => (m-k%m+v)%m) h
  simp only [Nat.add_mod_mod, ← Nat.add_assoc] at h''
  have hk : m-k%m+k%m = m := by have := Nat.mod_lt k (by omega : 0<m); omega
  simpa [hk, Nat.add_comm m, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h''

theorem total_rotate_one (n : Nat) (hn : 0<n) (f : Nat → Nat) :
    total n (fun i => f ((i+1)%n)) = total n f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change total k (fun i => f ((i+1)%(k+1))) + f ((k+1)%(k+1)) = _
  rw [Nat.mod_self, total_congr (g:= fun i => f (i+1))
    (fun i hi => by rw [Nat.mod_eq_of_lt (by omega : i+1<k+1)])]
  have : ∀ t, total t (fun i => f (i+1)) + f 0 = total (t+1) f := by
    intro t
    induction t with
    | zero => simp [total]
    | succ t ih => change total t _ + f (t+1) + f 0 = total (t+1) f + f (t+1); omega
  exact this k

theorem total_rotate (n k : Nat) (hn : 0<n) (f : Nat → Nat) :
    total n (fun i => f ((i+k)%n)) = total n f := by
  induction k with
  | zero => apply total_congr; intro i hi; simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [← ih]
    simpa [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k] using
      total_rotate_one n hn (fun i => f ((i+k)%n))

end Workings
