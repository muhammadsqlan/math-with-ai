import Counting
namespace Workings.Circular
open Workings

def order (q : Nat) := 2*q+1
def copies (q : Nat) := q-1
def size (q : Nat) := order q * copies q
/-- The edge at position e joins vertices 2e and 2e+1 on the odd cycle. -/
def tip (q e b : Nat) := (2*e+b)%order q

/-- An integer circular edge coloring. At each palette position s the edges
    in colors s,...,s+D-1 form a matching. The pair (e,b) is a half-edge. -/
structure Coloring (q P D : Nat) where
  positive : 0 < D
  fits : D ≤ P
  color : Nat → Nat
  bound : ∀ e < size q, color e < P
  matching : ∀ s e f i j b c : Nat, e < size q → f < size q →
    i < D → j < D → b < 2 → c < 2 →
    (s+i)%P = color e → (s+j)%P = color f →
    tip q e b = tip q f c → e = f ∧ b = c

private theorem tip_mod (q x b : Nat) :
    tip q (x % size q) b = tip q x b := by
  have hd : order q ∣ size q := ⟨copies q, rfl⟩
  unfold tip
  rw [Nat.add_mod (2*(x%size q)), Nat.mul_mod 2 (x%size q),
      Nat.mod_mod_of_dvd _ hd, ← Nat.mul_mod, ← Nat.add_mod]

def witness (q : Nat) (hq : 2 < q) : Coloring q (size q) q where
  positive := by omega
  fits := by
    have h₁ : 1 ≤ copies q := by unfold copies; omega
    have := Nat.mul_le_mul_left (order q) h₁
    simp only [Nat.mul_one] at this
    unfold size order at *; omega
  color := id
  bound := fun _ he => he
  matching := by
    intro s e f i j b c he hf hi hj hb hc h₁ h₂ same
    change (s+i)%size q = e at h₁
    change (s+j)%size q = f at h₂
    subst e; subst f
    rw [tip_mod, tip_mod] at same
    simp only [tip, Nat.mul_add, Nat.add_assoc] at same
    have h := mod_cancel (k:=2*s) (m:=order q) (a:=2*i+b) (b:=2*j+c)
      (by unfold order; omega) (by unfold order; omega) same
    have hij : i=j := by omega
    subst j; exact ⟨rfl, by omega⟩

private theorem pack3 {A B C : Nat} (t : Nat → Nat → Nat → Bool)
    (uniq : ∀ a<A, ∀ b<B, ∀ c<C, ∀ x<A, ∀ y<B, ∀ z<C,
      t a b c = true → t x y z = true → a=x ∧ b=y ∧ c=z) :
    total A (fun a => total B (fun b => total C (fun c => (t a b c).toNat))) ≤ 1 := by
  by_cases ex : ∃ a<A, ∃ b<B, ∃ c<C, t a b c = true
  · obtain ⟨a,ha,b,hb,c,hc,ht⟩ := ex
    have eq : ∀ x<A, ∀ y<B, ∀ z<C,
        (t x y z).toNat = hit x a * (hit y b * hit z c) := by
      intro x hx y hy z hz
      by_cases yes : t x y z = true
      · obtain ⟨rfl,rfl,rfl⟩ := uniq x hx y hy z hz a ha b hb c hc yes ht
        simp [yes, hit]
      · by_cases h : x=a ∧ y=b ∧ z=c
        · obtain ⟨rfl,rfl,rfl⟩ := h; contradiction
        simp only [Bool.not_eq_true] at yes
        simp [yes, hit]; split <;> split <;> split <;> simp_all
    calc
      _ = total A (fun x => total B (fun y => total C (fun z =>
          hit x a * (hit y b * hit z c)))) := by
            apply total_congr; intro x hx; apply total_congr; intro y hy
            exact total_congr (eq x hx y hy)
      _ ≤ 1 := by simp [total_factor, total_hit, ha, hb, hc]
  · have eq : ∀ a<A, ∀ b<B, ∀ c<C, t a b c = false := by
      intro a ha b hb c hc
      cases h : t a b c with
      | false => rfl
      | true => exact False.elim (ex ⟨a,ha,b,hb,c,hc,h⟩)
    calc
      _ = total A (fun _ => total B (fun _ => total C (fun _ => 0))) := by
        apply total_congr; intro a ha; apply total_congr; intro b hb
        apply total_congr; intro c hc; simp [eq a ha b hb c hc]
      _ ≤ 1 := by simp [total_const]

private def useAt (q P : Nat) (color : Nat → Nat) (s v e i b : Nat) : Bool :=
  decide ((s+i)%P=color e ∧ v=tip q e b)

private theorem vertex {q P D : Nat} (K : Coloring q P D) (s v : Nat) :
    total (size q) (fun e => total D (fun i => total 2
      (fun b => (useAt q P K.color s v e i b).toNat))) ≤ 1 := by
  apply pack3; intro e he i hi b hb f hf j hj c hc h₁ h₂
  simp only [useAt, decide_eq_true_eq] at h₁ h₂
  obtain ⟨rfl,rfl⟩ := K.matching s e f i j b c he hf hi hj hb hc h₁.1 h₂.1
    (h₁.2.symm.trans h₂.2)
  exact ⟨rfl, mod_cancel (Nat.lt_of_lt_of_le hi K.fits) (Nat.lt_of_lt_of_le hj K.fits)
    (h₁.1.trans h₂.1.symm), rfl⟩

private theorem sumVertices (q P : Nat) (color : Nat → Nat) (s e i b : Nat) :
    total (order q) (fun v => (useAt q P color s v e i b).toNat) =
      hit ((s+i)%P) (color e) := by
  have hv : tip q e b < order q := Nat.mod_lt _ (by unfold order; omega)
  by_cases h : (s+i)%P=color e
  · simp [useAt, h, hit]
    rw [total_congr (g := fun v => hit v (tip q e b)) (fun v _ => by
      by_cases hvv : v = tip q e b <;> simp [hvv, hit]), total_hit, if_pos hv]
  · simp [useAt, h, hit, total_const]

private theorem capacity {q P D : Nat} (K : Coloring q P D) (s : Nat) :
    total (size q) (fun e => total D (fun i => hit ((s+i)%P) (K.color e))) ≤ q := by
  let F := fun v e i b => (useAt q P K.color s v e i b).toNat
  have le : total (order q) (fun v => total (size q) (fun e =>
        total D (fun i => total 2 (fun b => F v e i b)))) ≤ order q := by
    calc
      _ ≤ total (order q) (fun _ => 1) := total_mono (fun v _ => vertex K s v)
      _ = _ := by simp [total_const]
  rw [total_swap] at le
  have inner (e : Nat) :
      total (order q) (fun v => total D (fun i => total 2 (fun b => F v e i b))) =
        2 * total D (fun i => hit ((s+i)%P) (K.color e)) := by
    rw [total_swap, ← total_factor]
    apply total_congr; intro i _
    rw [total_swap]
    simp only [F, sumVertices, total_const]
  have le' := le
  rw [total_congr (fun e _ => inner e), total_factor] at le'
  unfold order at le'
  omega

/-- No integer circular coloring has ratio below (2q+1)(q-1)/q. -/
theorem lower {q P D : Nat} (K : Coloring q P D) : size q * D ≤ P*q := by
  have le := total_mono (n:=P) (g:=fun _=>q) (fun s _ => capacity K s)
  rw [total_const, total_swap] at le
  have inner (e : Nat) (he : e < size q) :
      total P (fun s => total D (fun i => hit ((s+i)%P) (K.color e))) = D := by
    rw [total_swap]
    have h (i : Nat) : total P (fun s => hit ((s+i)%P) (K.color e)) = 1 := by
      rw [total_rotate P i (by have := K.positive; have := K.fits; omega)
        (fun t => hit t (K.color e)), total_hit, if_pos (K.bound _ he)]
    simp [h, total_const]
  rw [total_congr inner, total_const] at le
  exact le

theorem exactRatio (q : Nat) (hq : 2 < q) :
    Nonempty (Coloring q (size q) q) ∧
    ∀ P D, Coloring q P D → size q * D ≤ P*q :=
  ⟨⟨witness q hq⟩, fun _ _ K => lower K⟩
def degree (q : Nat) := 2 * copies q

theorem numerator_identity {q : Nat} (hq : 2 < q) :
    size q + 1 = (degree q + 1) * q := by
  obtain ⟨k, hk⟩ : ∃ k, q = k+1 := ⟨q-1, by omega⟩
  subst q
  simp only [size, order, copies, degree, Nat.add_sub_cancel, Nat.mul_add,
    Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

theorem upperHalf {q : Nat} (hq : 2 < q) :
    (2*degree q+1)*q < 2*size q ∧ size q < (degree q+1)*q ∧
      Nat.gcd (size q) q = 1 := by
  have identity := numerator_identity hq
  have hd : Nat.gcd (size q) q ∣ (degree q+1)*q :=
    Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ _)
  rw [← identity] at hd
  have one := Nat.dvd_sub hd (Nat.gcd_dvd_left (size q) q)
  simp only [Nat.add_sub_cancel_left] at one
  constructor
  · simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at identity ⊢
    omega
  exact ⟨by omega, Nat.eq_one_of_dvd_one one⟩

private theorem concatenate (a b : Nat) (f : Nat → Nat) :
    total (a+b) f = total a f + total b (fun i => f (a+i)) := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    change total (a+b) f + f (a+b) = total a f + (total b (fun i => f (a+i)) + f (a+b))
    rw [ih, Nat.add_assoc]

private theorem twice (n : Nat) (f : Nat → Nat) :
    total n (fun i => f (2*i)+f (2*i+1)) = total (2*n) f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.mul_succ, total, ih, Nat.add_assoc]

private theorem repeated (k n : Nat) (v : Nat) (hv : v<n) :
    total (k*n) (fun i => hit (i%n) v) = k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.succ_mul, concatenate, ih]
    have step : total n (fun i => hit ((k*n+i)%n) v) = 1 := by
      rw [total_congr (g:=fun i => hit i v) (fun i hi => by simp [Nat.mod_eq_of_lt hi]),
        total_hit, if_pos hv]
    omega

/-- Degree is the number of incidences at v in this multigraph. -/
theorem degree_at {q v : Nat} (hv : v < order q) :
    total (size q) (fun e => total 2 (fun b => hit (tip q e b) v)) = degree q := by
  change total (size q) (fun e =>
    0 + hit ((2*e+0)%order q) v + hit ((2*e+1)%order q) v) = degree q
  simp only [Nat.zero_add, Nat.add_zero]
  rw [twice (size q) (fun i => hit (i%order q) v)]
  have hsize : 2*size q = degree q * order q := by
    simp [size, degree, Nat.mul_comm, Nat.mul_assoc]
  rw [hsize, repeated _ _ _ hv]

#print axioms degree_at
#print axioms upperHalf
#print axioms exactRatio
end Workings.Circular
