import Init

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace Caterpillar460

abbrev V := Fin 7
abbrev Edge := V × V
abbrev Monomial := Nat × Nat × Nat
def vertices := List.finRange 7

def pathWithLeaves (a b c d : Fin 3) : List Edge :=
  let spine (i : Fin 3) : V := i.castLE (by decide)
  [(0,1), (1,2), (spine a,3), (spine b,4), (spine c,5), (spine d,6)]

def tree (s : Fin 3) := pathWithLeaves 0 1 2 s

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l =>
    let rest := subsets l
    rest ++ rest.map (a :: ·)

def terms (E : List Edge) : List Monomial :=
  let covers := (subsets E).filter fun F =>
    vertices.all fun v => F.any fun e => e.1 == v || e.2 == v
  covers.flatMap fun F =>
    let sides := (subsets vertices).filter fun X =>
      F.all fun e => X.contains e.1 != X.contains e.2
    sides.map fun X => (X.length, 7 - X.length, F.length)

def expected : List Monomial :=
  [3,4].flatMap fun a =>
    List.replicate 4 (a,7-a,4) ++
    List.replicate 4 (a,7-a,5) ++ [(a,7-a,6)]

theorem coefficients :
    (terms (tree 0)).Perm expected ∧ (terms (tree 1)).Perm expected := by decide

def coeff (E : List Edge) (m : Monomial) : Nat :=
  @List.count Monomial instBEqOfDecidableEq m (terms E)

theorem equal_polynomials (a b c : Nat) :
    coeff (tree 0) (a,b,c) = coeff (tree 1) (a,b,c) :=
  (coefficients.1.trans coefficients.2.symm).count_eq _

def adj (E : List Edge) (a b : V) : Prop := (a,b) ∈ E ∨ (b,a) ∈ E
instance (E : List Edge) (a b : V) : Decidable (adj E a b) := by
  unfold adj
  infer_instance

theorem no_four : ∀ p a : V, adj (tree 0) p a → ∀ b : V, adj (tree 0) p b →
    ∀ c : V, adj (tree 0) p c → ∀ d : V, adj (tree 0) p d →
    a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by decide

theorem no_embedding (f : V → V)
    (inj : ∀ {x y : V}, f x = f y → x = y)
    (pres : ∀ {x y : V}, adj (tree 1) x y → adj (tree 0) (f x) (f y)) : False := by
  have h := no_four (f 1) (f 0) (pres (by decide)) (f 2) (pres (by decide))
    (f 4) (pres (by decide)) (f 6) (pres (by decide))
  rcases h with h | h | h | h | h | h
  all_goals have bad := inj h
  all_goals revert bad
  all_goals decide

def HasSpinePresentation (E : List Edge) : Prop :=
  ∃ a b c d : Fin 3, E = pathWithLeaves a b c d

def Embeds (E H : List Edge) : Prop :=
  ∃ f : V → V, (∀ {x y : V}, f x = f y → x = y) ∧
    (∀ {x y : V}, adj E x y → adj H (f x) (f y))

theorem counterexample :
    ∃ E H : List Edge, HasSpinePresentation E ∧ HasSpinePresentation H ∧
      (∀ a b c, coeff E (a,b,c) = coeff H (a,b,c)) ∧ ¬ Embeds H E := by
  refine ⟨tree 0, tree 1, ⟨0,1,2,0,rfl⟩, ⟨0,1,2,1,rfl⟩, equal_polynomials, ?_⟩
  intro emb
  obtain ⟨f, inj, pres⟩ := emb
  exact no_embedding f (@inj) (@pres)

#print axioms counterexample
end Caterpillar460
