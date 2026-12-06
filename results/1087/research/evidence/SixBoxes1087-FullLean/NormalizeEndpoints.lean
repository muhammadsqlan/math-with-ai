import SixBoxes1087
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Audit1087

theorem brick_ext {B C : Brick} (lo : ∀ k, B.lo k = C.lo k) (hi : ∀ k, B.hi k = C.hi k) : B=C := by
  cases B; cases C; congr 1
  · exact funext lo
  · exact funext hi

theorem diagonal_endpoints {b : Fin 6 → Brick} (H : Partition b)
    (anchor : ∀ i, ∃ v, pt v ∈ carrier (b i))
    (C000 : ![(0:ℝ),0,0] ∈ carrier (b 0))
    (C001 : ![(0:ℝ),0,1] ∈ carrier (b 4))
    (C010 : ![(0:ℝ),1,0] ∈ carrier (b 2))
    (C011 : ![(0:ℝ),1,1] ∈ carrier (b 1))
    (C100 : ![(1:ℝ),0,0] ∈ carrier (b 0))
    (C101 : ![(1:ℝ),0,1] ∈ carrier (b 5))
    (C110 : ![(1:ℝ),1,0] ∈ carrier (b 3))
    (C111 : ![(1:ℝ),1,1] ∈ carrier (b 1))
    : Normal b := by
  have n000 : (b 0).lo 0 = 0 := by
    have h : (b 0).lo 0 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C000.1 (0:Fin 3)
    exact le_antisymm h (H.good 0 0).1
  have n010 : (b 0).lo 1 = 0 := by
    have h : (b 0).lo 1 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C000.1 (1:Fin 3)
    exact le_antisymm h (H.good 0 1).1
  have n020 : (b 0).lo 2 = 0 := by
    have h : (b 0).lo 2 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C000.1 (2:Fin 3)
    exact le_antisymm h (H.good 0 2).1
  have n400 : (b 4).lo 0 = 0 := by
    have h : (b 4).lo 0 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C001.1 (0:Fin 3)
    exact le_antisymm h (H.good 4 0).1
  have n410 : (b 4).lo 1 = 0 := by
    have h : (b 4).lo 1 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C001.1 (1:Fin 3)
    exact le_antisymm h (H.good 4 1).1
  have n421 : (b 4).hi 2 = 1 := by
    have h : (1:ℝ) ≤ (b 4).hi 2 := by simpa [Matrix.cons_val] using C001.2 (2:Fin 3)
    exact le_antisymm (H.good 4 2).2.2 h
  have n200 : (b 2).lo 0 = 0 := by
    have h : (b 2).lo 0 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C010.1 (0:Fin 3)
    exact le_antisymm h (H.good 2 0).1
  have n211 : (b 2).hi 1 = 1 := by
    have h : (1:ℝ) ≤ (b 2).hi 1 := by simpa [Matrix.cons_val] using C010.2 (1:Fin 3)
    exact le_antisymm (H.good 2 1).2.2 h
  have n220 : (b 2).lo 2 = 0 := by
    have h : (b 2).lo 2 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C010.1 (2:Fin 3)
    exact le_antisymm h (H.good 2 2).1
  have n100 : (b 1).lo 0 = 0 := by
    have h : (b 1).lo 0 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C011.1 (0:Fin 3)
    exact le_antisymm h (H.good 1 0).1
  have n111 : (b 1).hi 1 = 1 := by
    have h : (1:ℝ) ≤ (b 1).hi 1 := by simpa [Matrix.cons_val] using C011.2 (1:Fin 3)
    exact le_antisymm (H.good 1 1).2.2 h
  have n121 : (b 1).hi 2 = 1 := by
    have h : (1:ℝ) ≤ (b 1).hi 2 := by simpa [Matrix.cons_val] using C011.2 (2:Fin 3)
    exact le_antisymm (H.good 1 2).2.2 h
  have n001 : (b 0).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 0).hi 0 := by simpa [Matrix.cons_val] using C100.2 (0:Fin 3)
    exact le_antisymm (H.good 0 0).2.2 h
  have n501 : (b 5).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 5).hi 0 := by simpa [Matrix.cons_val] using C101.2 (0:Fin 3)
    exact le_antisymm (H.good 5 0).2.2 h
  have n510 : (b 5).lo 1 = 0 := by
    have h : (b 5).lo 1 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C101.1 (1:Fin 3)
    exact le_antisymm h (H.good 5 1).1
  have n521 : (b 5).hi 2 = 1 := by
    have h : (1:ℝ) ≤ (b 5).hi 2 := by simpa [Matrix.cons_val] using C101.2 (2:Fin 3)
    exact le_antisymm (H.good 5 2).2.2 h
  have n301 : (b 3).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 3).hi 0 := by simpa [Matrix.cons_val] using C110.2 (0:Fin 3)
    exact le_antisymm (H.good 3 0).2.2 h
  have n311 : (b 3).hi 1 = 1 := by
    have h : (1:ℝ) ≤ (b 3).hi 1 := by simpa [Matrix.cons_val] using C110.2 (1:Fin 3)
    exact le_antisymm (H.good 3 1).2.2 h
  have n320 : (b 3).lo 2 = 0 := by
    have h : (b 3).lo 2 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C110.1 (2:Fin 3)
    exact le_antisymm h (H.good 3 2).1
  have n101 : (b 1).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 1).hi 0 := by simpa [Matrix.cons_val] using C111.2 (0:Fin 3)
    exact le_antisymm (H.good 1 0).2.2 h
  have E0001 : (b 0).hi 1 = (b 2).lo 1 := by
    apply edge_split H anchor ![false,false,false] (1:Fin 3) (by decide : (0:Fin 6) ≠ 2)
    · have h : edgePoint ![false,false,false] (1:Fin 3) 0 = ![(0:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C000
    · have h : edgePoint ![false,false,false] (1:Fin 3) 1 = ![(0:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C010
  have E0002 : (b 0).hi 2 = (b 4).lo 2 := by
    apply edge_split H anchor ![false,false,false] (2:Fin 3) (by decide : (0:Fin 6) ≠ 4)
    · have h : edgePoint ![false,false,false] (2:Fin 3) 0 = ![(0:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C000
    · have h : edgePoint ![false,false,false] (2:Fin 3) 1 = ![(0:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C001
  have E0010 : (b 4).hi 0 = (b 5).lo 0 := by
    apply edge_split H anchor ![false,false,true] (0:Fin 3) (by decide : (4:Fin 6) ≠ 5)
    · have h : edgePoint ![false,false,true] (0:Fin 3) 0 = ![(0:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C001
    · have h : edgePoint ![false,false,true] (0:Fin 3) 1 = ![(1:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C101
  have E0011 : (b 4).hi 1 = (b 1).lo 1 := by
    apply edge_split H anchor ![false,false,true] (1:Fin 3) (by decide : (4:Fin 6) ≠ 1)
    · have h : edgePoint ![false,false,true] (1:Fin 3) 0 = ![(0:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C001
    · have h : edgePoint ![false,false,true] (1:Fin 3) 1 = ![(0:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C011
  have E0100 : (b 2).hi 0 = (b 3).lo 0 := by
    apply edge_split H anchor ![false,true,false] (0:Fin 3) (by decide : (2:Fin 6) ≠ 3)
    · have h : edgePoint ![false,true,false] (0:Fin 3) 0 = ![(0:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C010
    · have h : edgePoint ![false,true,false] (0:Fin 3) 1 = ![(1:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C110
  have E0102 : (b 2).hi 2 = (b 1).lo 2 := by
    apply edge_split H anchor ![false,true,false] (2:Fin 3) (by decide : (2:Fin 6) ≠ 1)
    · have h : edgePoint ![false,true,false] (2:Fin 3) 0 = ![(0:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C010
    · have h : edgePoint ![false,true,false] (2:Fin 3) 1 = ![(0:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C011
  have E1001 : (b 0).hi 1 = (b 3).lo 1 := by
    apply edge_split H anchor ![true,false,false] (1:Fin 3) (by decide : (0:Fin 6) ≠ 3)
    · have h : edgePoint ![true,false,false] (1:Fin 3) 0 = ![(1:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C100
    · have h : edgePoint ![true,false,false] (1:Fin 3) 1 = ![(1:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C110
  have E1002 : (b 0).hi 2 = (b 5).lo 2 := by
    apply edge_split H anchor ![true,false,false] (2:Fin 3) (by decide : (0:Fin 6) ≠ 5)
    · have h : edgePoint ![true,false,false] (2:Fin 3) 0 = ![(1:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C100
    · have h : edgePoint ![true,false,false] (2:Fin 3) 1 = ![(1:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C101
  have E1011 : (b 5).hi 1 = (b 1).lo 1 := by
    apply edge_split H anchor ![true,false,true] (1:Fin 3) (by decide : (5:Fin 6) ≠ 1)
    · have h : edgePoint ![true,false,true] (1:Fin 3) 0 = ![(1:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C101
    · have h : edgePoint ![true,false,true] (1:Fin 3) 1 = ![(1:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C111
  have E1102 : (b 3).hi 2 = (b 1).lo 2 := by
    apply edge_split H anchor ![true,true,false] (2:Fin 3) (by decide : (3:Fin 6) ≠ 1)
    · have h : edgePoint ![true,true,false] (2:Fin 3) 0 = ![(1:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C110
    · have h : edgePoint ![true,true,false] (2:Fin 3) 1 = ![(1:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C111
  let u : ℝ := (b 0).hi 1
  have n011 : (b 0).hi 1 = u := rfl
  have n210 : (b 2).lo 1 = u := E0001.symm
  have n310 : (b 3).lo 1 = u := E1001.symm
  have pos_u : u ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 0).hi 1 := (H.good 0 1).1.trans_lt (H.good 0 1).2.1
    have high : (b 2).lo 1 < 1 := (H.good 2 1).2.1.trans_le (H.good 2 1).2.2
    exact ⟨low,n210 ▸ high⟩
  let v : ℝ := (b 4).hi 1
  have n110 : (b 1).lo 1 = v := E0011.symm
  have n411 : (b 4).hi 1 = v := rfl
  have n511 : (b 5).hi 1 = v := E1011.trans (E0011.symm)
  have pos_v : v ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 4).hi 1 := (H.good 4 1).1.trans_lt (H.good 4 1).2.1
    have high : (b 1).lo 1 < 1 := (H.good 1 1).2.1.trans_le (H.good 1 1).2.2
    exact ⟨low,n110 ▸ high⟩
  let l : ℝ := (b 0).hi 2
  have n021 : (b 0).hi 2 = l := rfl
  have n420 : (b 4).lo 2 = l := E0002.symm
  have n520 : (b 5).lo 2 = l := E1002.symm
  have pos_l : l ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 0).hi 2 := (H.good 0 2).1.trans_lt (H.good 0 2).2.1
    have high : (b 4).lo 2 < 1 := (H.good 4 2).2.1.trans_le (H.good 4 2).2.2
    exact ⟨low,n420 ▸ high⟩
  let r : ℝ := (b 2).hi 2
  have n120 : (b 1).lo 2 = r := E0102.symm
  have n221 : (b 2).hi 2 = r := rfl
  have n321 : (b 3).hi 2 = r := E1102.trans (E0102.symm)
  have pos_r : r ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 2).hi 2 := (H.good 2 2).1.trans_lt (H.good 2 2).2.1
    have high : (b 1).lo 2 < 1 := (H.good 1 2).2.1.trans_le (H.good 1 2).2.2
    exact ⟨low,n120 ▸ high⟩
  let p : ℝ := (b 2).hi 0
  have n201 : (b 2).hi 0 = p := rfl
  have n300 : (b 3).lo 0 = p := E0100.symm
  have pos_p : p ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 2).hi 0 := (H.good 2 0).1.trans_lt (H.good 2 0).2.1
    have high : (b 3).lo 0 < 1 := (H.good 3 0).2.1.trans_le (H.good 3 0).2.2
    exact ⟨low,n300 ▸ high⟩
  let q : ℝ := (b 4).hi 0
  have n401 : (b 4).hi 0 = q := rfl
  have n500 : (b 5).lo 0 = q := E0010.symm
  have pos_q : q ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 4).hi 0 := (H.good 4 0).1.trans_lt (H.good 4 0).2.1
    have high : (b 5).lo 0 < 1 := (H.good 5 0).2.1.trans_le (H.good 5 0).2.2
    exact ⟨low,n500 ▸ high⟩
  have form : b = diagonal u v l r p q := by
    funext i
    fin_cases i <;> apply brick_ext <;> intro k <;> fin_cases k
    · change (b 0).lo 0 = 0; exact n000
    · change (b 0).lo 1 = 0; exact n010
    · change (b 0).lo 2 = 0; exact n020
    · change (b 0).hi 0 = 1; exact n001
    · change (b 0).hi 1 = u; exact n011
    · change (b 0).hi 2 = l; exact n021
    · change (b 1).lo 0 = 0; exact n100
    · change (b 1).lo 1 = v; exact n110
    · change (b 1).lo 2 = r; exact n120
    · change (b 1).hi 0 = 1; exact n101
    · change (b 1).hi 1 = 1; exact n111
    · change (b 1).hi 2 = 1; exact n121
    · change (b 2).lo 0 = 0; exact n200
    · change (b 2).lo 1 = u; exact n210
    · change (b 2).lo 2 = 0; exact n220
    · change (b 2).hi 0 = p; exact n201
    · change (b 2).hi 1 = 1; exact n211
    · change (b 2).hi 2 = r; exact n221
    · change (b 3).lo 0 = p; exact n300
    · change (b 3).lo 1 = u; exact n310
    · change (b 3).lo 2 = 0; exact n320
    · change (b 3).hi 0 = 1; exact n301
    · change (b 3).hi 1 = 1; exact n311
    · change (b 3).hi 2 = r; exact n321
    · change (b 4).lo 0 = 0; exact n400
    · change (b 4).lo 1 = 0; exact n410
    · change (b 4).lo 2 = l; exact n420
    · change (b 4).hi 0 = q; exact n401
    · change (b 4).hi 1 = v; exact n411
    · change (b 4).hi 2 = 1; exact n421
    · change (b 5).lo 0 = q; exact n500
    · change (b 5).lo 1 = 0; exact n510
    · change (b 5).lo 2 = l; exact n520
    · change (b 5).hi 0 = 1; exact n501
    · change (b 5).hi 1 = v; exact n511
    · change (b 5).hi 2 = 1; exact n521
  rw [form]; exact Normal.diag pos_u pos_v pos_l pos_r pos_p pos_q

theorem adjacent_endpoints {b : Fin 6 → Brick} (H : Partition b)
    (anchor : ∀ i, ∃ v, pt v ∈ carrier (b i))
    (C000 : ![(0:ℝ),0,0] ∈ carrier (b 0))
    (C001 : ![(0:ℝ),0,1] ∈ carrier (b 2))
    (C010 : ![(0:ℝ),1,0] ∈ carrier (b 1))
    (C011 : ![(0:ℝ),1,1] ∈ carrier (b 4))
    (C100 : ![(1:ℝ),0,0] ∈ carrier (b 0))
    (C101 : ![(1:ℝ),0,1] ∈ carrier (b 3))
    (C110 : ![(1:ℝ),1,0] ∈ carrier (b 1))
    (C111 : ![(1:ℝ),1,1] ∈ carrier (b 5))
    : Normal b := by
  have n000 : (b 0).lo 0 = 0 := by
    have h : (b 0).lo 0 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C000.1 (0:Fin 3)
    exact le_antisymm h (H.good 0 0).1
  have n010 : (b 0).lo 1 = 0 := by
    have h : (b 0).lo 1 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C000.1 (1:Fin 3)
    exact le_antisymm h (H.good 0 1).1
  have n020 : (b 0).lo 2 = 0 := by
    have h : (b 0).lo 2 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C000.1 (2:Fin 3)
    exact le_antisymm h (H.good 0 2).1
  have n200 : (b 2).lo 0 = 0 := by
    have h : (b 2).lo 0 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C001.1 (0:Fin 3)
    exact le_antisymm h (H.good 2 0).1
  have n210 : (b 2).lo 1 = 0 := by
    have h : (b 2).lo 1 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C001.1 (1:Fin 3)
    exact le_antisymm h (H.good 2 1).1
  have n221 : (b 2).hi 2 = 1 := by
    have h : (1:ℝ) ≤ (b 2).hi 2 := by simpa [Matrix.cons_val] using C001.2 (2:Fin 3)
    exact le_antisymm (H.good 2 2).2.2 h
  have n100 : (b 1).lo 0 = 0 := by
    have h : (b 1).lo 0 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C010.1 (0:Fin 3)
    exact le_antisymm h (H.good 1 0).1
  have n111 : (b 1).hi 1 = 1 := by
    have h : (1:ℝ) ≤ (b 1).hi 1 := by simpa [Matrix.cons_val] using C010.2 (1:Fin 3)
    exact le_antisymm (H.good 1 1).2.2 h
  have n120 : (b 1).lo 2 = 0 := by
    have h : (b 1).lo 2 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C010.1 (2:Fin 3)
    exact le_antisymm h (H.good 1 2).1
  have n400 : (b 4).lo 0 = 0 := by
    have h : (b 4).lo 0 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C011.1 (0:Fin 3)
    exact le_antisymm h (H.good 4 0).1
  have n411 : (b 4).hi 1 = 1 := by
    have h : (1:ℝ) ≤ (b 4).hi 1 := by simpa [Matrix.cons_val] using C011.2 (1:Fin 3)
    exact le_antisymm (H.good 4 1).2.2 h
  have n421 : (b 4).hi 2 = 1 := by
    have h : (1:ℝ) ≤ (b 4).hi 2 := by simpa [Matrix.cons_val] using C011.2 (2:Fin 3)
    exact le_antisymm (H.good 4 2).2.2 h
  have n001 : (b 0).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 0).hi 0 := by simpa [Matrix.cons_val] using C100.2 (0:Fin 3)
    exact le_antisymm (H.good 0 0).2.2 h
  have n301 : (b 3).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 3).hi 0 := by simpa [Matrix.cons_val] using C101.2 (0:Fin 3)
    exact le_antisymm (H.good 3 0).2.2 h
  have n310 : (b 3).lo 1 = 0 := by
    have h : (b 3).lo 1 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C101.1 (1:Fin 3)
    exact le_antisymm h (H.good 3 1).1
  have n321 : (b 3).hi 2 = 1 := by
    have h : (1:ℝ) ≤ (b 3).hi 2 := by simpa [Matrix.cons_val] using C101.2 (2:Fin 3)
    exact le_antisymm (H.good 3 2).2.2 h
  have n101 : (b 1).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 1).hi 0 := by simpa [Matrix.cons_val] using C110.2 (0:Fin 3)
    exact le_antisymm (H.good 1 0).2.2 h
  have n501 : (b 5).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 5).hi 0 := by simpa [Matrix.cons_val] using C111.2 (0:Fin 3)
    exact le_antisymm (H.good 5 0).2.2 h
  have n511 : (b 5).hi 1 = 1 := by
    have h : (1:ℝ) ≤ (b 5).hi 1 := by simpa [Matrix.cons_val] using C111.2 (1:Fin 3)
    exact le_antisymm (H.good 5 1).2.2 h
  have n521 : (b 5).hi 2 = 1 := by
    have h : (1:ℝ) ≤ (b 5).hi 2 := by simpa [Matrix.cons_val] using C111.2 (2:Fin 3)
    exact le_antisymm (H.good 5 2).2.2 h
  have E0001 : (b 0).hi 1 = (b 1).lo 1 := by
    apply edge_split H anchor ![false,false,false] (1:Fin 3) (by decide : (0:Fin 6) ≠ 1)
    · have h : edgePoint ![false,false,false] (1:Fin 3) 0 = ![(0:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C000
    · have h : edgePoint ![false,false,false] (1:Fin 3) 1 = ![(0:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C010
  have E0002 : (b 0).hi 2 = (b 2).lo 2 := by
    apply edge_split H anchor ![false,false,false] (2:Fin 3) (by decide : (0:Fin 6) ≠ 2)
    · have h : edgePoint ![false,false,false] (2:Fin 3) 0 = ![(0:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C000
    · have h : edgePoint ![false,false,false] (2:Fin 3) 1 = ![(0:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C001
  have E0010 : (b 2).hi 0 = (b 3).lo 0 := by
    apply edge_split H anchor ![false,false,true] (0:Fin 3) (by decide : (2:Fin 6) ≠ 3)
    · have h : edgePoint ![false,false,true] (0:Fin 3) 0 = ![(0:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C001
    · have h : edgePoint ![false,false,true] (0:Fin 3) 1 = ![(1:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C101
  have E0011 : (b 2).hi 1 = (b 4).lo 1 := by
    apply edge_split H anchor ![false,false,true] (1:Fin 3) (by decide : (2:Fin 6) ≠ 4)
    · have h : edgePoint ![false,false,true] (1:Fin 3) 0 = ![(0:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C001
    · have h : edgePoint ![false,false,true] (1:Fin 3) 1 = ![(0:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C011
  have E0102 : (b 1).hi 2 = (b 4).lo 2 := by
    apply edge_split H anchor ![false,true,false] (2:Fin 3) (by decide : (1:Fin 6) ≠ 4)
    · have h : edgePoint ![false,true,false] (2:Fin 3) 0 = ![(0:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C010
    · have h : edgePoint ![false,true,false] (2:Fin 3) 1 = ![(0:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C011
  have E0110 : (b 4).hi 0 = (b 5).lo 0 := by
    apply edge_split H anchor ![false,true,true] (0:Fin 3) (by decide : (4:Fin 6) ≠ 5)
    · have h : edgePoint ![false,true,true] (0:Fin 3) 0 = ![(0:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C011
    · have h : edgePoint ![false,true,true] (0:Fin 3) 1 = ![(1:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C111
  have E1001 : (b 0).hi 1 = (b 1).lo 1 := by
    apply edge_split H anchor ![true,false,false] (1:Fin 3) (by decide : (0:Fin 6) ≠ 1)
    · have h : edgePoint ![true,false,false] (1:Fin 3) 0 = ![(1:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C100
    · have h : edgePoint ![true,false,false] (1:Fin 3) 1 = ![(1:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C110
  have E1002 : (b 0).hi 2 = (b 3).lo 2 := by
    apply edge_split H anchor ![true,false,false] (2:Fin 3) (by decide : (0:Fin 6) ≠ 3)
    · have h : edgePoint ![true,false,false] (2:Fin 3) 0 = ![(1:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C100
    · have h : edgePoint ![true,false,false] (2:Fin 3) 1 = ![(1:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C101
  have E1011 : (b 3).hi 1 = (b 5).lo 1 := by
    apply edge_split H anchor ![true,false,true] (1:Fin 3) (by decide : (3:Fin 6) ≠ 5)
    · have h : edgePoint ![true,false,true] (1:Fin 3) 0 = ![(1:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C101
    · have h : edgePoint ![true,false,true] (1:Fin 3) 1 = ![(1:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C111
  have E1102 : (b 1).hi 2 = (b 5).lo 2 := by
    apply edge_split H anchor ![true,true,false] (2:Fin 3) (by decide : (1:Fin 6) ≠ 5)
    · have h : edgePoint ![true,true,false] (2:Fin 3) 0 = ![(1:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C110
    · have h : edgePoint ![true,true,false] (2:Fin 3) 1 = ![(1:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C111
  let u : ℝ := (b 0).hi 1
  have n011 : (b 0).hi 1 = u := rfl
  have n110 : (b 1).lo 1 = u := E1001.symm
  have pos_u : u ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 0).hi 1 := (H.good 0 1).1.trans_lt (H.good 0 1).2.1
    have high : (b 1).lo 1 < 1 := (H.good 1 1).2.1.trans_le (H.good 1 1).2.2
    exact ⟨low,n110 ▸ high⟩
  let v : ℝ := (b 2).hi 1
  have n211 : (b 2).hi 1 = v := rfl
  have n410 : (b 4).lo 1 = v := E0011.symm
  have pos_v : v ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 2).hi 1 := (H.good 2 1).1.trans_lt (H.good 2 1).2.1
    have high : (b 4).lo 1 < 1 := (H.good 4 1).2.1.trans_le (H.good 4 1).2.2
    exact ⟨low,n410 ▸ high⟩
  let V : ℝ := (b 3).hi 1
  have n311 : (b 3).hi 1 = V := rfl
  have n510 : (b 5).lo 1 = V := E1011.symm
  have pos_V : V ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 3).hi 1 := (H.good 3 1).1.trans_lt (H.good 3 1).2.1
    have high : (b 5).lo 1 < 1 := (H.good 5 1).2.1.trans_le (H.good 5 1).2.2
    exact ⟨low,n510 ▸ high⟩
  let l : ℝ := (b 0).hi 2
  have n021 : (b 0).hi 2 = l := rfl
  have n220 : (b 2).lo 2 = l := E0002.symm
  have n320 : (b 3).lo 2 = l := E1002.symm
  have pos_l : l ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 0).hi 2 := (H.good 0 2).1.trans_lt (H.good 0 2).2.1
    have high : (b 2).lo 2 < 1 := (H.good 2 2).2.1.trans_le (H.good 2 2).2.2
    exact ⟨low,n220 ▸ high⟩
  let r : ℝ := (b 1).hi 2
  have n121 : (b 1).hi 2 = r := rfl
  have n420 : (b 4).lo 2 = r := E0102.symm
  have n520 : (b 5).lo 2 = r := E1102.symm
  have pos_r : r ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 1).hi 2 := (H.good 1 2).1.trans_lt (H.good 1 2).2.1
    have high : (b 4).lo 2 < 1 := (H.good 4 2).2.1.trans_le (H.good 4 2).2.2
    exact ⟨low,n420 ▸ high⟩
  let p : ℝ := (b 2).hi 0
  have n201 : (b 2).hi 0 = p := rfl
  have n300 : (b 3).lo 0 = p := E0010.symm
  have pos_p : p ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 2).hi 0 := (H.good 2 0).1.trans_lt (H.good 2 0).2.1
    have high : (b 3).lo 0 < 1 := (H.good 3 0).2.1.trans_le (H.good 3 0).2.2
    exact ⟨low,n300 ▸ high⟩
  let q : ℝ := (b 4).hi 0
  have n401 : (b 4).hi 0 = q := rfl
  have n500 : (b 5).lo 0 = q := E0110.symm
  have pos_q : q ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 4).hi 0 := (H.good 4 0).1.trans_lt (H.good 4 0).2.1
    have high : (b 5).lo 0 < 1 := (H.good 5 0).2.1.trans_le (H.good 5 0).2.2
    exact ⟨low,n500 ▸ high⟩
  have form : b = adjacent u v V l r p q := by
    funext i
    fin_cases i <;> apply brick_ext <;> intro k <;> fin_cases k
    · change (b 0).lo 0 = 0; exact n000
    · change (b 0).lo 1 = 0; exact n010
    · change (b 0).lo 2 = 0; exact n020
    · change (b 0).hi 0 = 1; exact n001
    · change (b 0).hi 1 = u; exact n011
    · change (b 0).hi 2 = l; exact n021
    · change (b 1).lo 0 = 0; exact n100
    · change (b 1).lo 1 = u; exact n110
    · change (b 1).lo 2 = 0; exact n120
    · change (b 1).hi 0 = 1; exact n101
    · change (b 1).hi 1 = 1; exact n111
    · change (b 1).hi 2 = r; exact n121
    · change (b 2).lo 0 = 0; exact n200
    · change (b 2).lo 1 = 0; exact n210
    · change (b 2).lo 2 = l; exact n220
    · change (b 2).hi 0 = p; exact n201
    · change (b 2).hi 1 = v; exact n211
    · change (b 2).hi 2 = 1; exact n221
    · change (b 3).lo 0 = p; exact n300
    · change (b 3).lo 1 = 0; exact n310
    · change (b 3).lo 2 = l; exact n320
    · change (b 3).hi 0 = 1; exact n301
    · change (b 3).hi 1 = V; exact n311
    · change (b 3).hi 2 = 1; exact n321
    · change (b 4).lo 0 = 0; exact n400
    · change (b 4).lo 1 = v; exact n410
    · change (b 4).lo 2 = r; exact n420
    · change (b 4).hi 0 = q; exact n401
    · change (b 4).hi 1 = 1; exact n411
    · change (b 4).hi 2 = 1; exact n421
    · change (b 5).lo 0 = q; exact n500
    · change (b 5).lo 1 = V; exact n510
    · change (b 5).lo 2 = r; exact n520
    · change (b 5).hi 0 = 1; exact n501
    · change (b 5).hi 1 = 1; exact n511
    · change (b 5).hi 2 = 1; exact n521
  rw [form]; exact Normal.adj pos_u pos_v pos_V pos_l pos_r pos_p pos_q

theorem skewLayout_endpoints {b : Fin 6 → Brick} (H : Partition b)
    (anchor : ∀ i, ∃ v, pt v ∈ carrier (b i))
    (C000 : ![(0:ℝ),0,0] ∈ carrier (b 1))
    (C001 : ![(0:ℝ),0,1] ∈ carrier (b 0))
    (C010 : ![(0:ℝ),1,0] ∈ carrier (b 1))
    (C011 : ![(0:ℝ),1,1] ∈ carrier (b 2))
    (C100 : ![(1:ℝ),0,0] ∈ carrier (b 4))
    (C101 : ![(1:ℝ),0,1] ∈ carrier (b 0))
    (C110 : ![(1:ℝ),1,0] ∈ carrier (b 5))
    (C111 : ![(1:ℝ),1,1] ∈ carrier (b 3))
    : Normal b := by
  have n100 : (b 1).lo 0 = 0 := by
    have h : (b 1).lo 0 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C000.1 (0:Fin 3)
    exact le_antisymm h (H.good 1 0).1
  have n110 : (b 1).lo 1 = 0 := by
    have h : (b 1).lo 1 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C000.1 (1:Fin 3)
    exact le_antisymm h (H.good 1 1).1
  have n120 : (b 1).lo 2 = 0 := by
    have h : (b 1).lo 2 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C000.1 (2:Fin 3)
    exact le_antisymm h (H.good 1 2).1
  have n000 : (b 0).lo 0 = 0 := by
    have h : (b 0).lo 0 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C001.1 (0:Fin 3)
    exact le_antisymm h (H.good 0 0).1
  have n010 : (b 0).lo 1 = 0 := by
    have h : (b 0).lo 1 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C001.1 (1:Fin 3)
    exact le_antisymm h (H.good 0 1).1
  have n021 : (b 0).hi 2 = 1 := by
    have h : (1:ℝ) ≤ (b 0).hi 2 := by simpa [Matrix.cons_val] using C001.2 (2:Fin 3)
    exact le_antisymm (H.good 0 2).2.2 h
  have n111 : (b 1).hi 1 = 1 := by
    have h : (1:ℝ) ≤ (b 1).hi 1 := by simpa [Matrix.cons_val] using C010.2 (1:Fin 3)
    exact le_antisymm (H.good 1 1).2.2 h
  have n200 : (b 2).lo 0 = 0 := by
    have h : (b 2).lo 0 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C011.1 (0:Fin 3)
    exact le_antisymm h (H.good 2 0).1
  have n211 : (b 2).hi 1 = 1 := by
    have h : (1:ℝ) ≤ (b 2).hi 1 := by simpa [Matrix.cons_val] using C011.2 (1:Fin 3)
    exact le_antisymm (H.good 2 1).2.2 h
  have n221 : (b 2).hi 2 = 1 := by
    have h : (1:ℝ) ≤ (b 2).hi 2 := by simpa [Matrix.cons_val] using C011.2 (2:Fin 3)
    exact le_antisymm (H.good 2 2).2.2 h
  have n401 : (b 4).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 4).hi 0 := by simpa [Matrix.cons_val] using C100.2 (0:Fin 3)
    exact le_antisymm (H.good 4 0).2.2 h
  have n410 : (b 4).lo 1 = 0 := by
    have h : (b 4).lo 1 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C100.1 (1:Fin 3)
    exact le_antisymm h (H.good 4 1).1
  have n420 : (b 4).lo 2 = 0 := by
    have h : (b 4).lo 2 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C100.1 (2:Fin 3)
    exact le_antisymm h (H.good 4 2).1
  have n001 : (b 0).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 0).hi 0 := by simpa [Matrix.cons_val] using C101.2 (0:Fin 3)
    exact le_antisymm (H.good 0 0).2.2 h
  have n501 : (b 5).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 5).hi 0 := by simpa [Matrix.cons_val] using C110.2 (0:Fin 3)
    exact le_antisymm (H.good 5 0).2.2 h
  have n511 : (b 5).hi 1 = 1 := by
    have h : (1:ℝ) ≤ (b 5).hi 1 := by simpa [Matrix.cons_val] using C110.2 (1:Fin 3)
    exact le_antisymm (H.good 5 1).2.2 h
  have n520 : (b 5).lo 2 = 0 := by
    have h : (b 5).lo 2 ≤ (0:ℝ) := by simpa [Matrix.cons_val] using C110.1 (2:Fin 3)
    exact le_antisymm h (H.good 5 2).1
  have n301 : (b 3).hi 0 = 1 := by
    have h : (1:ℝ) ≤ (b 3).hi 0 := by simpa [Matrix.cons_val] using C111.2 (0:Fin 3)
    exact le_antisymm (H.good 3 0).2.2 h
  have n311 : (b 3).hi 1 = 1 := by
    have h : (1:ℝ) ≤ (b 3).hi 1 := by simpa [Matrix.cons_val] using C111.2 (1:Fin 3)
    exact le_antisymm (H.good 3 1).2.2 h
  have n321 : (b 3).hi 2 = 1 := by
    have h : (1:ℝ) ≤ (b 3).hi 2 := by simpa [Matrix.cons_val] using C111.2 (2:Fin 3)
    exact le_antisymm (H.good 3 2).2.2 h
  have E0000 : (b 1).hi 0 = (b 4).lo 0 := by
    apply edge_split H anchor ![false,false,false] (0:Fin 3) (by decide : (1:Fin 6) ≠ 4)
    · have h : edgePoint ![false,false,false] (0:Fin 3) 0 = ![(0:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C000
    · have h : edgePoint ![false,false,false] (0:Fin 3) 1 = ![(1:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C100
  have E0002 : (b 1).hi 2 = (b 0).lo 2 := by
    apply edge_split H anchor ![false,false,false] (2:Fin 3) (by decide : (1:Fin 6) ≠ 0)
    · have h : edgePoint ![false,false,false] (2:Fin 3) 0 = ![(0:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C000
    · have h : edgePoint ![false,false,false] (2:Fin 3) 1 = ![(0:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C001
  have E0011 : (b 0).hi 1 = (b 2).lo 1 := by
    apply edge_split H anchor ![false,false,true] (1:Fin 3) (by decide : (0:Fin 6) ≠ 2)
    · have h : edgePoint ![false,false,true] (1:Fin 3) 0 = ![(0:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C001
    · have h : edgePoint ![false,false,true] (1:Fin 3) 1 = ![(0:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C011
  have E0100 : (b 1).hi 0 = (b 5).lo 0 := by
    apply edge_split H anchor ![false,true,false] (0:Fin 3) (by decide : (1:Fin 6) ≠ 5)
    · have h : edgePoint ![false,true,false] (0:Fin 3) 0 = ![(0:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C010
    · have h : edgePoint ![false,true,false] (0:Fin 3) 1 = ![(1:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C110
  have E0102 : (b 1).hi 2 = (b 2).lo 2 := by
    apply edge_split H anchor ![false,true,false] (2:Fin 3) (by decide : (1:Fin 6) ≠ 2)
    · have h : edgePoint ![false,true,false] (2:Fin 3) 0 = ![(0:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C010
    · have h : edgePoint ![false,true,false] (2:Fin 3) 1 = ![(0:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C011
  have E0110 : (b 2).hi 0 = (b 3).lo 0 := by
    apply edge_split H anchor ![false,true,true] (0:Fin 3) (by decide : (2:Fin 6) ≠ 3)
    · have h : edgePoint ![false,true,true] (0:Fin 3) 0 = ![(0:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C011
    · have h : edgePoint ![false,true,true] (0:Fin 3) 1 = ![(1:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C111
  have E1001 : (b 4).hi 1 = (b 5).lo 1 := by
    apply edge_split H anchor ![true,false,false] (1:Fin 3) (by decide : (4:Fin 6) ≠ 5)
    · have h : edgePoint ![true,false,false] (1:Fin 3) 0 = ![(1:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C100
    · have h : edgePoint ![true,false,false] (1:Fin 3) 1 = ![(1:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C110
  have E1002 : (b 4).hi 2 = (b 0).lo 2 := by
    apply edge_split H anchor ![true,false,false] (2:Fin 3) (by decide : (4:Fin 6) ≠ 0)
    · have h : edgePoint ![true,false,false] (2:Fin 3) 0 = ![(1:ℝ),0,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C100
    · have h : edgePoint ![true,false,false] (2:Fin 3) 1 = ![(1:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C101
  have E1011 : (b 0).hi 1 = (b 3).lo 1 := by
    apply edge_split H anchor ![true,false,true] (1:Fin 3) (by decide : (0:Fin 6) ≠ 3)
    · have h : edgePoint ![true,false,true] (1:Fin 3) 0 = ![(1:ℝ),0,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C101
    · have h : edgePoint ![true,false,true] (1:Fin 3) 1 = ![(1:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C111
  have E1102 : (b 5).hi 2 = (b 3).lo 2 := by
    apply edge_split H anchor ![true,true,false] (2:Fin 3) (by decide : (5:Fin 6) ≠ 3)
    · have h : edgePoint ![true,true,false] (2:Fin 3) 0 = ![(1:ℝ),1,0] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C110
    · have h : edgePoint ![true,true,false] (2:Fin 3) 1 = ![(1:ℝ),1,1] := by
        funext x; fin_cases x <;> rfl
      rw [h]; exact C111
  let a : ℝ := (b 0).hi 1
  have n011 : (b 0).hi 1 = a := rfl
  have n210 : (b 2).lo 1 = a := E0011.symm
  have n310 : (b 3).lo 1 = a := E1011.symm
  have pos_a : a ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 0).hi 1 := (H.good 0 1).1.trans_lt (H.good 0 1).2.1
    have high : (b 2).lo 1 < 1 := (H.good 2 1).2.1.trans_le (H.good 2 1).2.2
    exact ⟨low,n210 ▸ high⟩
  let c : ℝ := (b 1).hi 0
  have n101 : (b 1).hi 0 = c := rfl
  have n400 : (b 4).lo 0 = c := E0000.symm
  have n500 : (b 5).lo 0 = c := E0100.symm
  have pos_c : c ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 1).hi 0 := (H.good 1 0).1.trans_lt (H.good 1 0).2.1
    have high : (b 4).lo 0 < 1 := (H.good 4 0).2.1.trans_le (H.good 4 0).2.2
    exact ⟨low,n400 ▸ high⟩
  let d : ℝ := (b 1).hi 2
  have n020 : (b 0).lo 2 = d := E0002.symm
  have n121 : (b 1).hi 2 = d := rfl
  have n220 : (b 2).lo 2 = d := E0102.symm
  have n421 : (b 4).hi 2 = d := E1002.trans (E0002.symm)
  have pos_d : d ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 1).hi 2 := (H.good 1 2).1.trans_lt (H.good 1 2).2.1
    have high : (b 0).lo 2 < 1 := (H.good 0 2).2.1.trans_le (H.good 0 2).2.2
    exact ⟨low,n020 ▸ high⟩
  let p : ℝ := (b 2).hi 0
  have n201 : (b 2).hi 0 = p := rfl
  have n300 : (b 3).lo 0 = p := E0110.symm
  have pos_p : p ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 2).hi 0 := (H.good 2 0).1.trans_lt (H.good 2 0).2.1
    have high : (b 3).lo 0 < 1 := (H.good 3 0).2.1.trans_le (H.good 3 0).2.2
    exact ⟨low,n300 ▸ high⟩
  let q : ℝ := (b 4).hi 1
  have n411 : (b 4).hi 1 = q := rfl
  have n510 : (b 5).lo 1 = q := E1001.symm
  have pos_q : q ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 4).hi 1 := (H.good 4 1).1.trans_lt (H.good 4 1).2.1
    have high : (b 5).lo 1 < 1 := (H.good 5 1).2.1.trans_le (H.good 5 1).2.2
    exact ⟨low,n510 ▸ high⟩
  let s : ℝ := (b 5).hi 2
  have n320 : (b 3).lo 2 = s := E1102.symm
  have n521 : (b 5).hi 2 = s := rfl
  have pos_s : s ∈ Ioo (0:ℝ) 1 := by
    have low : 0 < (b 5).hi 2 := (H.good 5 2).1.trans_lt (H.good 5 2).2.1
    have high : (b 3).lo 2 < 1 := (H.good 3 2).2.1.trans_le (H.good 3 2).2.2
    exact ⟨low,n320 ▸ high⟩
  have form : b = skewLayout a c d p q s := by
    funext i
    fin_cases i <;> apply brick_ext <;> intro k <;> fin_cases k
    · change (b 0).lo 0 = 0; exact n000
    · change (b 0).lo 1 = 0; exact n010
    · change (b 0).lo 2 = d; exact n020
    · change (b 0).hi 0 = 1; exact n001
    · change (b 0).hi 1 = a; exact n011
    · change (b 0).hi 2 = 1; exact n021
    · change (b 1).lo 0 = 0; exact n100
    · change (b 1).lo 1 = 0; exact n110
    · change (b 1).lo 2 = 0; exact n120
    · change (b 1).hi 0 = c; exact n101
    · change (b 1).hi 1 = 1; exact n111
    · change (b 1).hi 2 = d; exact n121
    · change (b 2).lo 0 = 0; exact n200
    · change (b 2).lo 1 = a; exact n210
    · change (b 2).lo 2 = d; exact n220
    · change (b 2).hi 0 = p; exact n201
    · change (b 2).hi 1 = 1; exact n211
    · change (b 2).hi 2 = 1; exact n221
    · change (b 3).lo 0 = p; exact n300
    · change (b 3).lo 1 = a; exact n310
    · change (b 3).lo 2 = s; exact n320
    · change (b 3).hi 0 = 1; exact n301
    · change (b 3).hi 1 = 1; exact n311
    · change (b 3).hi 2 = 1; exact n321
    · change (b 4).lo 0 = c; exact n400
    · change (b 4).lo 1 = 0; exact n410
    · change (b 4).lo 2 = 0; exact n420
    · change (b 4).hi 0 = 1; exact n401
    · change (b 4).hi 1 = q; exact n411
    · change (b 4).hi 2 = d; exact n421
    · change (b 5).lo 0 = c; exact n500
    · change (b 5).lo 1 = q; exact n510
    · change (b 5).lo 2 = 0; exact n520
    · change (b 5).hi 0 = 1; exact n501
    · change (b 5).hi 1 = 1; exact n511
    · change (b 5).hi 2 = s; exact n521
  rw [form]; exact Normal.skew pos_a pos_c pos_d pos_p pos_q pos_s

#print axioms diagonal_endpoints
#print axioms adjacent_endpoints
#print axioms skewLayout_endpoints

end Audit1087
