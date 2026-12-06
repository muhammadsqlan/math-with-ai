import Init
namespace Windmill950

inductive Vertex (k : Nat) where
  | hub
  | triLeft
  | triRight
  | a1 (i : Fin k)
  | a2 (i : Fin k)
  | a3 (i : Fin k)
  | a4 (i : Fin k)
  | a5 (i : Fin k)
  | b1 (i : Fin k)
  | b2 (i : Fin k)
  | b3 (i : Fin k)
  | b4 (i : Fin k)
  | b5 (i : Fin k)

inductive Edge (k : Nat) where
  | t0
  | t1
  | t2
  | a1 (i : Fin k)
  | a2 (i : Fin k)
  | a3 (i : Fin k)
  | a4 (i : Fin k)
  | a5 (i : Fin k)
  | a6 (i : Fin k)
  | b1 (i : Fin k)
  | b2 (i : Fin k)
  | b3 (i : Fin k)
  | b4 (i : Fin k)
  | b5 (i : Fin k)
  | b6 (i : Fin k)

def label {k : Nat} : Vertex k → Nat
  | .hub => 0
  | .triLeft => 5*k+2
  | .triRight => 7*k+3
  | .a1 i => i.val+1
  | .a2 i => 5*k+4+2*i.val
  | .a3 i => 3*k+2+i.val
  | .a4 i => k+2+2*i.val
  | .a5 i => 8*k+4+i.val
  | .b1 i => 10*k+4+i.val
  | .b2 i => 5*k+3+2*i.val
  | .b3 i => 9*k+4+i.val
  | .b4 i => k+1+2*i.val
  | .b5 i => 11*k+4+i.val

def ends {k : Nat} : Edge k → Vertex k × Vertex k
  | .t0 => (.hub, .triLeft)
  | .t1 => (.triLeft, .triRight)
  | .t2 => (.triRight, .hub)
  | .a1 i => (.hub, .a1 i)
  | .a2 i => (.a1 i, .a2 i)
  | .a3 i => (.a2 i, .a3 i)
  | .a4 i => (.a3 i, .a4 i)
  | .a5 i => (.a4 i, .a5 i)
  | .a6 i => (.a5 i, .hub)
  | .b1 i => (.hub, .b1 i)
  | .b2 i => (.b1 i, .b2 i)
  | .b3 i => (.b2 i, .b3 i)
  | .b4 i => (.b3 i, .b4 i)
  | .b5 i => (.b4 i, .b5 i)
  | .b6 i => (.b5 i, .hub)

def weight {k : Nat} : Edge k → Nat
  | .t0 => 5*k+2
  | .t1 => 2*k+1
  | .t2 => 7*k+3
  | .a1 i => 1+i.val
  | .a2 i => 5*k+3+i.val
  | .a3 i => 2*k+2+i.val
  | .a4 i => 2*k-i.val
  | .a5 i => 7*k+2-i.val
  | .a6 i => 8*k+4+i.val
  | .b1 i => 10*k+4+i.val
  | .b2 i => 5*k+1-i.val
  | .b3 i => 4*k+1-i.val
  | .b4 i => 8*k+3-i.val
  | .b5 i => 10*k+3-i.val
  | .b6 i => 11*k+4+i.val

def edgeDiff {k : Nat} (f : Vertex k → Nat) (e : Edge k) : Nat :=
  let a := f (ends e).1
  let b := f (ends e).2
  (a-b)+(b-a)

theorem actualWeight {k : Nat} (e : Edge k) : edgeDiff label e = weight e := by
  cases e <;> simp only [edgeDiff, ends, label, weight] <;> omega

theorem labelBound {k : Nat} (v : Vertex k) : label v ≤ 12*k+3 := by
  cases v <;> simp only [label] <;> omega

theorem labelInj {k : Nat} {v w : Vertex k} (h : label v = label w) : v=w := by
  cases v <;> cases w <;> simp only [label] at h <;>
    first | rfl | omega | (congr 1; apply Fin.ext; omega)

theorem weightInj {k : Nat} {e g : Edge k} (h : weight e = weight g) : e=g := by
  cases e <;> cases g <;> simp only [weight] at h <;>
    first | rfl | omega | (congr 1; apply Fin.ext; omega)

theorem weightBounds {k : Nat} (e : Edge k) : 1 ≤ weight e ∧ weight e ≤ 12*k+3 := by
  cases e <;> simp only [weight] <;> constructor <;> omega

theorem weightOnto {k d : Nat} (lo : 1 ≤ d) (hi : d ≤ 12*k+3) : ∃ e : Edge k, weight e = d := by
  by_cases h0 : d ≤ k
  · refine ⟨.a1 ⟨d-1, by omega⟩, ?_⟩
    simp only [weight]
    omega
  by_cases h1 : d ≤ 2*k
  · refine ⟨.a4 ⟨2*k-d, by omega⟩, ?_⟩
    simp only [weight]
    omega
  by_cases h2 : d ≤ 2*k+1
  · refine ⟨.t1, ?_⟩
    simp only [weight]
    omega
  by_cases h3 : d ≤ 3*k+1
  · refine ⟨.a3 ⟨d-(2*k+2), by omega⟩, ?_⟩
    simp only [weight]
    omega
  by_cases h4 : d ≤ 4*k+1
  · refine ⟨.b3 ⟨4*k+1-d, by omega⟩, ?_⟩
    simp only [weight]
    omega
  by_cases h5 : d ≤ 5*k+1
  · refine ⟨.b2 ⟨5*k+1-d, by omega⟩, ?_⟩
    simp only [weight]
    omega
  by_cases h6 : d ≤ 5*k+2
  · refine ⟨.t0, ?_⟩
    simp only [weight]
    omega
  by_cases h7 : d ≤ 6*k+2
  · refine ⟨.a2 ⟨d-(5*k+3), by omega⟩, ?_⟩
    simp only [weight]
    omega
  by_cases h8 : d ≤ 7*k+2
  · refine ⟨.a5 ⟨7*k+2-d, by omega⟩, ?_⟩
    simp only [weight]
    omega
  by_cases h9 : d ≤ 7*k+3
  · refine ⟨.t2, ?_⟩
    simp only [weight]
    omega
  by_cases h10 : d ≤ 8*k+3
  · refine ⟨.b4 ⟨8*k+3-d, by omega⟩, ?_⟩
    simp only [weight]
    omega
  by_cases h11 : d ≤ 9*k+3
  · refine ⟨.a6 ⟨d-(8*k+4), by omega⟩, ?_⟩
    simp only [weight]
    omega
  by_cases h12 : d ≤ 10*k+3
  · refine ⟨.b5 ⟨10*k+3-d, by omega⟩, ?_⟩
    simp only [weight]
    omega
  by_cases h13 : d ≤ 11*k+3
  · refine ⟨.b1 ⟨d-(10*k+4), by omega⟩, ?_⟩
    simp only [weight]
    omega
  refine ⟨.b6 ⟨d-(11*k+4), by omega⟩, ?_⟩
  simp only [weight]
  omega

def Graceful (k : Nat) (f : Vertex k → Nat) : Prop :=
  (∀ v, f v ≤ 12*k+3) ∧
  (∀ v w, f v = f w → v=w) ∧
  (∀ e, 1 ≤ edgeDiff f e ∧ edgeDiff f e ≤ 12*k+3) ∧
  (∀ d, 1 ≤ d → d ≤ 12*k+3 →
    ∃ e : Edge k, edgeDiff f e = d ∧ ∀ g : Edge k, edgeDiff f g = d → g=e)

theorem allPairs (k : Nat) : ∃ f : Vertex k → Nat, Graceful k f := by
  refine ⟨label, ?_, ?_, ?_, ?_⟩
  · exact fun v => labelBound v
  · exact fun _ _ h => labelInj h
  · intro e
    rw [actualWeight]
    exact weightBounds e
  · intro d lo hi
    obtain ⟨e, he⟩ := weightOnto lo hi
    refine ⟨e, (actualWeight e).trans he, ?_⟩
    intro g hg
    exact weightInj ((actualWeight g).symm.trans (hg.trans he.symm))

theorem registered (h : Nat) (_ : 4 ≤ h) (even : h % 2 = 0) :
    ∃ k : Nat, h = 2*k ∧ ∃ f : Vertex k → Nat, Graceful k f := by
  exact ⟨h/2, by omega, allPairs _⟩

#print axioms registered
end Windmill950
