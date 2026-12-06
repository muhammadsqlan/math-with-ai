import Upper
import Bridge6
import Bridge7
import Bridge8
import Bridge9
import Bridge10

namespace Doubled1500

theorem lowerZero (n : ℕ) (h : 6 ≤ n) (h' : n ≤ 10) (g : Graph n) :
    ¬ NoDoubling g := by
  intro hn
  obtain ⟨q,hq,hs⟩ := normalize_zero g hn
  have H : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl
  · exact bridge6none q hq hs
  · exact bridge7none q hq hs
  · exact bridge8none q hq hs
  · exact bridge9none q hq hs
  · exact bridge10none q hq hs

theorem lowerOneNormalized (n : ℕ) (h : 6 ≤ n) (h' : n ≤ 10) (g : Graph n)
    {a b : Fin n} (hab : a ≠ b) (hD : OneDoubling g a b)
    (hR : 0 < g.r a b) : False := by
  obtain ⟨q, hq, hs, hp⟩ := normalize_one n (by omega) g hab hD
  have H : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl
  · have h1 : 0 < q.r 0 1 := by rw [hp 0 1 rfl rfl]; exact hR
    have h2 : q.r 0 1 + q.b 0 1 = 2 := hq 0 1
    have hm : q.r 0 1 = 1 ∨ q.r 0 1 = 2 := by omega
    rcases hm with hm|hm
    · exact bridge6mixed q hq hs hm
    · exact bridge6mono q hq hs hm
  · have h1 : 0 < q.r 0 1 := by rw [hp 0 1 rfl rfl]; exact hR
    have h2 : q.r 0 1 + q.b 0 1 = 2 := hq 0 1
    have hm : q.r 0 1 = 1 ∨ q.r 0 1 = 2 := by omega
    rcases hm with hm|hm
    · exact bridge7mixed q hq hs hm
    · exact bridge7mono q hq hs hm
  · have h1 : 0 < q.r 0 1 := by rw [hp 0 1 rfl rfl]; exact hR
    have h2 : q.r 0 1 + q.b 0 1 = 2 := hq 0 1
    have hm : q.r 0 1 = 1 ∨ q.r 0 1 = 2 := by omega
    rcases hm with hm|hm
    · exact bridge8mixed q hq hs hm
    · exact bridge8mono q hq hs hm
  · have h1 : 0 < q.r 0 1 := by rw [hp 0 1 rfl rfl]; exact hR
    have h2 : q.r 0 1 + q.b 0 1 = 2 := hq 0 1
    have hm : q.r 0 1 = 1 ∨ q.r 0 1 = 2 := by omega
    rcases hm with hm|hm
    · exact bridge9mixed q hq hs hm
    · exact bridge9mono q hq hs hm
  · have h1 : 0 < q.r 0 1 := by rw [hp 0 1 rfl rfl]; exact hR
    have h2 : q.r 0 1 + q.b 0 1 = 2 := hq 0 1
    have hm : q.r 0 1 = 1 ∨ q.r 0 1 = 2 := by omega
    rcases hm with hm|hm
    · exact bridge10mixed q hq hs hm
    · exact bridge10mono q hq hs hm

theorem lowerOne (n : ℕ) (h : 6 ≤ n) (h' : n ≤ 10) (g : Graph n) {a b : Fin n}
    (hab : a ≠ b) : ¬ OneDoubling g a b := by
  intro hD
  by_cases hr : 0 < g.r a b
  · exact lowerOneNormalized n h h' g hab hD hr
  · have hb : 0 < (flip g).r a b := by
      have he := hD a b
      have hp : pair a b a b := Or.inl ⟨rfl,rfl⟩
      simp [totalBound, hab, hp] at he
      change 0 < g.b a b
      omega
    have hflip : OneDoubling (flip g) a b := by
      intro i j
      change g.b i j + g.r i j = _
      rw [Nat.add_comm]
      exact hD i j
    exact lowerOneNormalized n h h' (flip g) hab hflip hb

/-- Two distinct doubled pairs suffice; zero or one distinct doubled pair cannot suffice. -/
theorem exactTwo (n : ℕ) (h : 6 ≤ n) (h' : n ≤ 10) :
    (∃ (g : Graph n) (a b c : Fin n), (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧ TwoDoubling g a b b c) ∧
    (∀ g : Graph n, ¬ NoDoubling g) ∧
    (∀ (g : Graph n) (a b : Fin n), a ≠ b → ¬ OneDoubling g a b) :=
  ⟨upper n h h', lowerZero n h h', fun g a b => lowerOne n h h' g (a:=a) (b:=b)⟩

#print axioms normalize_zero
#print axioms normalize_one
#print axioms lowerZero
#print axioms lowerOne
#print axioms exactTwo
end Doubled1500
