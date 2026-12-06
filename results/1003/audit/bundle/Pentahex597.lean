import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Nat.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Pentahex597
abbrev Cell := Int × Int
def dirs : List Cell := [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def add (p q : Cell) : Cell := (p.1+q.1,p.2+q.2)
def adj (p q : Cell) : Bool := dirs.any (fun d => add q d == p)
inductive Connected : Finset Cell → Prop
  | one (p : Cell) : Connected {p}
  | addCell {s : Finset Cell} {p q : Cell} :
      Connected s → q ∈ s → adj p q = true → Connected (insert p s)
def penta (s : Finset Cell) : Prop := s.card = 5 ∧ Connected s
inductive Motion where
  | ident
  | shift (v : Cell) (m : Motion)
  | turn (m : Motion)
  | flip (m : Motion)
  deriving Inhabited
def rot (p : Cell) : Cell := (-p.2,p.1+p.2)
def flip (p : Cell) : Cell := (p.2,p.1)
def act : Motion → Cell → Cell
  | .ident,p => p
  | .shift t m,p => add t (act m p)
  | .turn m,p => rot (act m p)
  | .flip m,p => flip (act m p)
def compose : Motion → Motion → Motion
  | .ident,m => m
  | .shift t m,h => .shift t (compose m h)
  | .turn m,h => .turn (compose m h)
  | .flip m,h => .flip (compose m h)
theorem apply_comp (m h : Motion) (p : Cell) : act (compose m h) p = act m (act h p) := by
  induction m <;> simp [compose, act, *]
def turns : Nat → Motion → Motion
  | 0,m => m
  | k+1,m => .turn (turns k m)
def rigid (u : Cell) (k : Nat) (m : Bool) :=
  Motion.shift u (turns k (if m then .flip .ident else .ident))
def congruent (s t : Finset Cell) : Prop := ∃ m, s.image (act m) = t
theorem congr_comp {s t r : Finset Cell} (a : congruent s t) (b : congruent t r) :
    congruent s r := by
  rcases a with ⟨m,rfl⟩
  rcases b with ⟨n,rfl⟩
  refine ⟨compose n m,?_⟩
  rw [Finset.image_image]
  apply Finset.image_congr
  intro p _
  exact apply_comp n m p
theorem rot_add (p q : Cell) : rot (add p q) = add (rot p) (rot q) := by
  ext <;> simp [rot,add] <;> omega
theorem flip_add (p q : Cell) : flip (add p q) = add (flip p) (flip q) := rfl
theorem rot_pre : ∀ d ∈ dirs, ∃ e ∈ dirs, rot e = d := by decide
theorem flip_pre : ∀ d ∈ dirs, ∃ e ∈ dirs, flip e = d := by decide
theorem pull (m : Motion) (p d : Cell) (hd : d ∈ dirs) :
    ∃ e ∈ dirs, act m (add p e) = add (act m p) d := by
  induction m generalizing d with
  | ident => exact ⟨d,hd,rfl⟩
  | shift t m ih =>
    obtain ⟨e,he,h⟩ := ih d hd
    refine ⟨e,he,?_⟩
    change add t (act m (add p e)) = add (add t (act m p)) d
    rw [h]
    ext <;> simp [add,Int.add_assoc]
  | turn m ih =>
    obtain ⟨q,hq,e⟩ := rot_pre d hd
    obtain ⟨v,hv,eq⟩ := ih q hq
    exact ⟨v,hv,by simp [act,eq,rot_add,e]⟩
  | flip m ih =>
    obtain ⟨q,hq,e⟩ := flip_pre d hd
    obtain ⟨v,hv,eq⟩ := ih q hq
    exact ⟨v,hv,by simp [act,eq,flip_add,e]⟩
theorem inj_act (m : Motion) : Function.Injective (act m) := by
  induction m with
  | ident => exact fun _ _ h => h
  | shift t m ih =>
    intro p q h
    apply ih
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> simp [act,add] at hx hy <;> omega
  | turn m ih =>
    intro p q h
    apply ih
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> simp [act,rot] at hx hy <;> omega
  | flip m ih =>
    intro p q h
    apply ih
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
def dist (p q : Cell) : Int :=
  let x := p.1-q.1
  let y := p.2-q.2
  x*x+x*y+y*y
theorem preserve_dist (m : Motion) (p q : Cell) : dist (act m p) (act m q) = dist p q := by
  induction m with
  | ident => rfl
  | shift t m ih => rw [← ih]; simp only [act,dist,add]; ring
  | turn m ih => rw [← ih]; simp only [act,dist,rot]; ring
  | flip m ih => rw [← ih]; simp only [act,dist,flip]; ring
def moment (s : Finset Cell) := ∑ p ∈ s, (∑ q ∈ s, dist p q)^2
theorem moment_congr {s t} (h : congruent s t) : moment s = moment t := by
  obtain ⟨m,rfl⟩ := h
  have hij := (inj_act m).injOn (s := (s : Set Cell))
  unfold moment
  rw [Finset.sum_image hij]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_image hij]
  simp_rw [preserve_dist]
abbrev Parts := Fin 22 → Finset Cell
def occupied (p : Parts) : Finset Cell := Finset.univ.biUnion p
def inventory (p : Parts) : Prop :=
  ∀ s, penta s → ∃! i, congruent (p i) s
structure Fence where
  parts : Parts
  shapes : ∀ i, penta (parts i)
  covers : inventory parts
  disjoint : ∀ i j, i ≠ j → Disjoint (parts i) (parts j)
  connected : Connected (occupied parts)
def Hole (o r : Finset Cell) : Prop :=
  Connected r ∧ Disjoint r o ∧ ∀ p ∈ r, ∀ d ∈ dirs, add p d ∈ r ∨ add p d ∈ o
def sizes (F : Fence) : Set Nat := {n | n = 0 ∨
  ∃ r, Hole (occupied F.parts) r ∧ r.card = n}
noncomputable def score (F : Fence) : Nat := sSup (sizes F)
def ExactMaximum : Prop := IsGreatest (Set.range score) 597

def linked : List Cell → Bool
  | [] => false
  | [_] => true
  | p::q::rest => linked (q::rest) && (q::rest).any (adj p)
theorem linked_connected : ∀ xs : List Cell, linked xs = true → Connected xs.toFinset
  | [], h => by simp [linked] at h
  | [p], _ => by simpa using Connected.one p
  | p::q::rest, h => by
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨v,hv,ha⟩ := List.any_eq_true.mp h₂
    have hc := linked_connected (q::rest) h₁
    simpa only [List.toFinset_cons] using
      (Connected.addCell hc (List.mem_toFinset.mpr hv) ha)

theorem greatest_from_holes (h : ∀ F : Fence, ∀ r, Hole (occupied F.parts) r → r.card ≤ 597)
    (wit : ∃ F : Fence, ∃ r, Hole (occupied F.parts) r ∧ r.card = 597) : ExactMaximum := by
  have bounded (F : Fence) : ∀ n ∈ sizes F, n ≤ 597 := by
    rintro n (rfl | ⟨r,hr,rfl⟩)
    · decide
    · exact h F r hr
  have upper (F : Fence) : score F ≤ 597 := csSup_le ⟨0, Or.inl rfl⟩ (bounded F)
  obtain ⟨F,r,hr,hc⟩ := wit
  have member : 597 ∈ sizes F := Or.inr ⟨r,hr,hc⟩
  refine ⟨⟨F, le_antisymm (upper F) (le_csSup ⟨597,bounded F⟩ member)⟩, ?_⟩
  rintro _ ⟨G,rfl⟩
  exact upper G

def witnessLists : Array (List Cell) := #[[(0,0),(-1,0),(-1,-1),(-1,-2),(-2,-2)],
[(-3,-5),(-2,-3),(-3,-4),(-3,-3),(-4,-3)],
[(-3,-8),(-3,-6),(-4,-7),(-4,-6),(-5,-6)],
[(-2,-11),(-3,-11),(-3,-10),(-3,-9),(-4,-9)],
[(-1,-16),(-3,-12),(-2,-15),(-3,-13),(-3,-14)],
[(3,-21),(2,-20),(1,-19),(0,-17),(0,-18)],
[(7,-25),(6,-25),(5,-24),(5,-23),(4,-22)],
[(11,-28),(10,-28),(9,-27),(9,-26),(8,-26)],
[(15,-30),(13,-31),(14,-30),(13,-30),(12,-29)],
[(18,-31),(17,-29),(18,-30),(17,-30),(16,-30)],
[(22,-31),(22,-30),(21,-30),(20,-30),(19,-30)],
[(25,-28),(25,-29),(24,-29),(24,-30),(23,-30)],
[(27,-27),(26,-25),(26,-26),(25,-26),(25,-27)],
[(26,-24),(27,-24),(27,-23),(26,-22),(25,-22)],
[(26,-18),(26,-19),(27,-20),(26,-20),(26,-21)],
[(27,-17),(26,-17),(26,-16),(26,-15),(25,-14)],
[(24,-13),(24,-12),(24,-11),(23,-10),(22,-10)],
[(21,-9),(21,-8),(20,-7),(19,-6),(18,-6)],
[(17,-5),(16,-4),(15,-3),(14,-3),(13,-2)],
[(12,-1),(11,-1),(11,0),(10,0),(9,0)],
[(8,0),(7,0),(6,0),(5,0),(4,0)],
[(2,1),(3,0),(1,1),(2,0),(1,0)]]
def witnessParts (i : Fin 22) := (witnessLists[i.val]!).toFinset
theorem individualShapes (i : Fin 22) : penta (witnessParts i) := by
  have h : ∀ j : Fin 22, (witnessParts j).card = 5 ∧ linked (witnessLists[j.val]!) = true := by decide
  exact ⟨(h i).1,linked_connected _ (h i).2⟩

def decode (i : Nat) : Cell := ((i%35:Int)-6,(i/35:Int)-32)
def key (p : Cell) : Nat := (p.1+6).toNat+35*(p.2+32).toNat
def unpack (data width index : Nat) := (data >>> (width*index)) % (2^width)
def owner (p : Cell) := unpack 0x16b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6ad6d6b5ad6b5ad6b5ad6b5ad6b5ad6b5a739d294a52b5a8016b5ad6b5ad6b5ad6b5ad6b5ad69ced6b5ad6b5ad6b02d6b5ad6b5ad6b5ad6b5ad6b5a56b5ad6b5ad6b5ad6002d6b5ad6b5ad6b5ad6b5ad295ad6b5ad6b5ad6b5ad608436b5ad6b5ad6b5ad6b4ad6b5ad6b5ad6b5ad6b5ad60dad6b5ad6b5ad6b5ad2b5ad6b5ad6b5ad6b5ad6b5ac1b5ad6b5ad6b5ad68c6d6b5ad6b5ad6b5ad6b5ad6b584215ad6b5ad6b5a36b5ad6b5ad6b5ad6b5ad6b5ad6b5856b5ad6b5ad68dad6b5ad6b5ad6b5ad6b5ad6b5ad615ad6b5ad6b5ad1b5ad6b5ad6b5ad6b5ad6b5ad6b5ac31dad6b5ad6842d6b5ad6b5ad6b5ad6b5ad6b5ad6b5876b5ad6b5a16b5ad6b5ad6b5ad6b5ad6b5ad6b5ad618ed6b5ad6b42d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad625ad6b5ad685ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ac4b5ad6b59f6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5896b5ad67dad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad625ad6b5acfb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5896b5ad6b3df6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad62dad6b5ad6b3ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ac5b5ad6b5ad675ad6b5ad6b5ad6b5ad6b5ad6b5ad6b16d6b5ad6b59ceb5ad6b5ad6b5ad6b5ad6b5ad6b5ac5b5ad6b5ad6b59d6b5ad6b5ad6b5ad6b5ad6b5ad6b16d6b5ad6b5ad6b35b6b5ad6b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5acdb5ad6b5ad6b5ad6b5ad6b5ad6b1ad6b5ad6b5ad6b59adb5ad6b5ad6b5ad6b5ad6b5ad635ad6b5ad6b5ad6b5996b5ad6b5ad6b5ad6b5ad6b18d6b5ad6b5ad6b5ad6b3196b5ad6b5ad6b5ad6b58e7b5ad6b5ad6b5ad6b5accb32d6b5ad6b5ad6b5ad6b1ed6b5ad6b5ad6b5ad6b5ad65dad6b5ad6b5ad6b58e7b5ad6b5ad6b5ad6b5ad6b5acb5dad6b5ac9b5ad645ad6b5ad6b5ad6b5ad6b5ad6b5acb5a94a5252942116b5ad6b5ad6b5ad6b5ad6b5ad6b5ad655ad64dad6b22d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6 5 (key p)
theorem interiorOwner : ∀ i : Fin 22, ∀ p ∈ witnessLists[i.val]!, owner p = i.val := by decide
theorem nonoverlap (i j : Fin 22) (ne : i ≠ j) : Disjoint (witnessParts i) (witnessParts j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  exact ne (Fin.ext ((interiorOwner i p (List.mem_toFinset.mp hi)).symm.trans
    (interiorOwner j p (List.mem_toFinset.mp hj))))

def pointO (n : Nat) := decode (unpack 0xbe95c2fc4e4d093838a710681153ce3c9050f145c8b4672501569cc4429510eadc322da0c6bf41f86263e1858f06068017db183b100179c285d74e171d305b7900d82d3ea0b30303dc0b13b0b44e44f17c386274711c11c08146f2031b891c6d28d1b0b446b3151a8d648b8d273a454683e119d09c6646b1952bc424f307d4e41e57efed71ae27f2fe982b277aeca1da34b722db5c838f 11 n)
def pointR (n : Nat) := decode (unpack 0x15b2284dcad1a038679904a2c49e9c8550cd1e044c9b1592f867ce11e54108ad27271528218548cc1de4489a9582f6678e09e440e8a926a70526ad96cafc10a2a0658ee2224d0ab97a33a700f1a0645293137a9256ab617d88414e32876910266558bc99c37e78902a284969b948ab45aebe98e88314c3247610f264554bc19b37c785022274949b5482b35acbe58e33f6c42084087f0fc1f43e0a51903ac871312a85dccd1bd3c080d132494d8a3d592d55f0c6d9f361708290518a21422804f89e18e3a8869302a65d8cc9bc3be80912a484d6a3958ad45eec69f4b3d78ed81d2b8318c314620c3184304600bf1d2430979522ea660dd9de40289123a6a51aac169c2c5ed0298cbe8678f19afba47043a0738e61ca390718e22164b8a897432e6e8eea0044691934a8c55f1356942b5eb0258c3e7676f15af3a37024288490820e418829042064b4a817332c6e4ee1ff4449153428b55d13168c2a5e90218bbe6674f11aeba27004b09592a2524a09392624a490a797232a6e0ed9fe44291133a8a55b12d684295e701d8b3e5672f0dae3a16fe538a694c296528a494828e5c4ca1b73b47f5102434cca255644a59f0a17940662af919c3c26b6e81bf1702de5b8b696c2d65a8b499336c764fe21f484995442ab892b3a13af180ac51f1b37782d69cfb7d324644c818f31c634c618b36a760fda1e48299143aaa890b36132f0808c4df1336780d65cf37c3686ccd91b13606bcd71ad3ae7e90ea404c6a1954c4759909577c03624f859abbf6b0e75bd9d63aa750e99d23a2740e79f94388fd3128555111965c245dd00988be0668ef9abb9c6f47e0fb9f63ea7d0f99f23e286d1f261508a9e22aca846bb600b107beccddeb56736de50d21943085d0b2154288f53028354d11164c225d900187bde664ef1aab9a6f08f11da3a4728e11ba364bea0952c4359108575bff61cf7598bbb6a8e65bba5e4ba9712da5a4b29613d281548b1e102ea7fcc35ee330774d4dcc3765009fd3f27d4f89ed4eaa358cba5feb0c7b6cbddcb5272edd5512a1540a7d4f2c058aba1fe30b7b4cb9dc35172cdd1622c3584b0573b0a7b2cb5dbb5072adcd732e55c8c25ec32c76cd3dca372610c1d8332b76ad39c9b71654ca5a6b926e0d31b7b6e 11 n)
def parentO (n : Nat) := unpack 0x35ead3a3364c78f162c382f5db972ddab362bd6ab529d2a13e74e9b325ca931a2c489121c28301fbd78eddba72e1bb66ad19b05ebd72e5ab15aa52a13a64a911a2427cf1c386cd1a3260b962a50992224078e18284890e1c3060a101820200000 7 n
def parentR (n : Nat) := unpack 0x2519164490e419023f8fa3d8f23b8e2378da358d2338ca318c22f8ba2d8b22b8aa268962488e228862087e1e8761c86e1a8661885e168561584e128461083e0e8360c82e0a8260881e068160480e02805ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1e478de2785e077dde775dc76dda765d875dd6755d474dd2745d073dce735cb729c9721c7719c5711c3709c1701bf6f9bd6f1bb6e9b96e1b76d9b46c9b06c1af6b9ad6b1ab6a9a969da6695a468da2685a067d9e6759c66d9a6659765593649916418f63d8f6398d6318b629896218861d866158460d82605805fd7e5f57c5ed795dd765d5745cd725c5705bd6f5bd6e5b56c5ad6a5a5685996559163589615815f5795d5715b5655855d565555454d525455053d4f53d4e5354c52d4a5254851d4551143509415013f4f93d4f13b4e5384dd364d5344cd324c5304bd2f4bd2e4b52c4ad2a4a52849d274992549123489214811f4791d46d1a4651845d164551444d12445114451043d0e4350c42d0a4250841d064150440d02405003f8fd3f0fb3e8f93e0f73d8f53d0f43d0f33c8f13c0ef3b8ed3b0eb3a8e93a0e7398e5390e2384e037cde374dc36cda364d8360d835cd6354d434cd2344d033cce334cc32cca324c7318c5310c3308c1300bf2f8bd2f4bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b4ac2acaa2a4a829ca6294a428ca328ca2284a027c9e2749c26c9a2649825c9625093248912408f2388d2308b2288a2288922087218852108320c82204801fc7d1f07b1e8791e0771d8751d0731cc731c8711c06f1b86d1b06b1a86919c661946418c621846017c5e1745d1745c16c5a1645815c5615053148511404f1384d1304b128491204812047118451104310842104400fc3e0f43c0ec3a0e4380dc360d8360d4340cc320c4310c02f0b82c0ac2a0a42809c26098260942408c22088220842007c1e0741c06c1a0681a0641805c170581404c12044100401003c0e0340c02c0a024080200801c06018050100300c0300802004010040000000 10 n
def rankO (p : Cell) := unpack 0x6eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76e407776eddbb76eddbb76eddbb76eddbb76eddbb76eddb982e58a94264888f9c3460b6eddbb76eddbb76eddbb76eddbb76eddbb76e68c776eddbb76eddbb76edc5376eddbb76eddbb76eddbb76eddbb76eddb9b6eddbb76eddbb76eddbb76e244376eddbb76eddbb76eddbb76eddbb73a71bb76eddbb76eddbb76eddbb76e1c285eeddbb76eddbb76eddbb76edcf376eddbb76eddbb76eddbb76eddbb76e0fbb76eddbb76eddbb76eddbb73fddbb76eddbb76eddbb76eddbb76eddbb705ddbb76eddbb76eddbb76e870776eddbb76eddbb76eddbb76eddbb76eddb818101bb76eddbb76eddba2eeddbb76eddbb76eddbb76eddbb76eddbb76eddb816eddbb76eddbb76e93bb76eddbb76eddbb76eddbb76eddbb76eddbb76e09bb76eddbb76eddbb74bddbb76eddbb76eddbb76eddbb76eddbb76eddbb70611bb76eddbb76e9f3776eddbb76eddbb76eddbb76eddbb76eddbb76eddb84eeddbb76eddba96eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76e1a3376eddbb76edd5376eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76e1fbb76eddbb76eadbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb711ddbb76eddbac6eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddb89eeddbb76eb5bb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76e2bbb76eddbb75cddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddb8beeddbb76edd7ef6eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76e33bb76eddbb76edd8776eddbb76eddbb76eddbb76eddbb76eddbb76eddbb71bddbb76eddbb76ec7bb76eddbb76eddbb76eddbb76eddbb76eddbb76edc7b76eddbb76eddbb3e6ddbb76eddbb76eddbb76eddbb76eddbb76eddbb721ddbb76eddbb76eddbb4eeddbb76eddbb76eddbb76eddbb76eddbb76edc8f76eddbb76eddbb76eddaf6eeddbb76eddbb76eddbb76eddbb76eddbb725ddbb76eddbb76eddbb76cddbb76eddbb76eddbb76eddbb76eddbb76edc9f76eddbb76eddbb76eddbb568ddbb76eddbb76eddbb76eddbb76eddbb76e53bb76eddbb76eddbb76eddbb26eddbb76eddbb76eddbb76eddbb76edcb55eeddbb76eddbb76eddbb76edd8b06eddbb76eddbb76eddbb76eddb992fddbb76eddbb76eddbb76eddbb765dd7776eddbb76eddbb76eddbb76edccf76eddbb76eddbb76eddbb76eddbb76eb7bb76eddbb76eddbb76eddb9bb5ddbb76eddbb76eddbb76eddbb76eddbb759afbb76eddbb747ddbb76e73bb76eddbb76eddbb76eddbb76eddbb76eddbb755a74274c951a24280f5deeddbb76eddbb76eddbb76eddbb76eddbb76eddbb76ea3bb76e91bb76edcfb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76e 7 (key p)
def rankR (p : Cell) := unpack 0x255956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956555e95a4e91c3fce3320ae2547e1a25595655956559565595655956559565595655956559565595655955985e1584e11a3f4e1318ac24c7c1985195655956559565595655956559565595655956559565595655955965d9564d9183ecdf310aa2447a1904f0f42d9565595655956559565595655956559565595655956556d5945d1544d1163e4dd308a823c781884d0ec2b07c1595655956559565595655956559565595655956556cd925c9524c9143dcdb300a6234761804b0e4290741302e55956559565595655956559565595655956556c5905c1504c1123d4d92f8a422c74178490dc2706c1102404956559565595655956559565595655955cf6c18f5bd4f4bd113d0d82f4a322873174480d8260681002003004009565595655956559565595655955eb741b2645715453144cf6368bf2948c1d45f128380a01c0480a014029565595655956559565595655956557b1d16d1935cd534cd153e0dc304a7238771844c0e82a078140300701a559565595655956559565595655805ed749b6655755553545cfa378c32a4901e4631383c0b0200580f0380d9565595655956559565595628856027b9d36dd975dd574dd193f0e0314ab2487b194500f82e084190601795655956559565595655956558a61680def751b8665795653946cfe388c72b4941f4671483f0bc250902308830956559565595655956559562a85e047c1d56e59a5ed5b4ed1d400e4324af2587f1a453100350d0330c831106559565595655956559563b8ae18815f1759ba66d7c5713c47901394ca2c0972006a150471184511043108559565595655956559564a8f22c866067c9d76ed9c5f55d4f51f408e632cb1260811ac5c16c5a1645815c569565595655956559565592e3d8b61a81df3761bc6757e5793e4810339ccc2c899208721c4701bc6e1b46c956559565595655956559564c8fa2e86e087d1d96f59e5fd5f4fd21410e8334b32688922087218852108395655956559565595655956559363f8be1c825f5769be67d8058140489053a4ce2d0a2284a027c9e2749c26e55956559565595655956559564e902308760a7d9db6fda06056150523418ea33cbc2ecba2e4b82dcb62d655956559565595655956559565593e418c61e82df7771c06858258942491073acd7358d5350d3348d13425595655956559565595655956559565090a3287e0c7e1dd705a260d6350d25420f33c8f13c0ef3b8ed3b255956559565595655956559565595655956438ce20835f9779c268d84591444991043d0e4350c42d0a4265595655956559565595655956559565595251912348860e7e9df70da4615655152e4b52c4ad2a4a52849e559565595655956559565595655956559565594a458d62283dfb781c4695865994e5354c52d4a5254851d46956559565595655956559565595655956559565391a3688e107f1e1715a661d6e5b56c5ad6a5a56859e559565595655956559565595655956559565595655956478de24845fd789c669d8e6358c62d8a625889565595655956559565595655956559565595655956559565592238896127f9e371daf6b9ad6b1ab6a9a96a255956559565595655956559565595655956559565595655956498e62684dff791ce735cc72dca725c895655956559565595655956559565595655956559565595655956559563a89e14801ea7a6557a1e7799e59565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655956559565595655 10 (key p)
def listed (p : Nat → Cell) (n : Nat) := (Finset.range n).image p
def region := listed pointR 597
theorem present {v : Nat → Cell} {n i : Nat} (h : i < n) : v i ∈ listed v n :=
  Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,rfl⟩
theorem connList (v : Nat → Cell) (par : Nat → Nat) (n : Nat) (hn : 0<n)
    (h : ∀ i, 0<i → i<n → par i<i ∧ adj (v i) (v (par i))=true) :
    Connected (listed v n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [listed] using Connected.one (v 0)
    | succ k =>
      have old := ih (by omega) (fun i h0 h1 => h i h0 (by omega))
      obtain ⟨h1,h2⟩ := h (k+1) (by omega) (by omega)
      have step := Connected.addCell old (present (v := v) h1) h2
      simpa only [listed, Finset.range_add_one, Finset.image_insert] using step
theorem equalsOccupied : occupied witnessParts = listed pointO 110 := by
  have h1 : ∀ i : Fin 22, ∀ p ∈ witnessLists[i.val]!,
      rankO p < 110 ∧ pointO (rankO p) = p := by decide
  have h2 : ∀ k : Fin 110, let p := pointO k.val
    p ∈ witnessParts ⟨owner p % 22, Nat.mod_lt _ (by decide)⟩ := by decide
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hm⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hi,e⟩ := h1 i p (List.mem_toFinset.mp hm)
    exact Finset.mem_image.mpr ⟨rankO p, Finset.mem_range.mpr hi,e⟩
  · intro hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,h2 ⟨j,Finset.mem_range.mp hj⟩⟩
theorem witnessConnected : Connected (occupied witnessParts) := by
  have cert : ∀ i : Fin 110, 0<i.val → parentO i.val<i.val ∧
      adj (pointO i.val) (pointO (parentO i.val))=true := by decide
  rw [equalsOccupied]
  exact connList pointO parentO 110 (by decide) (fun i h0 h1 => cert ⟨i,h1⟩ h0)
theorem regionConnected : Connected region := by
  have cert : ∀ i : Fin 597, 0<i.val → parentR i.val<i.val ∧
      adj (pointR i.val) (pointR (parentR i.val))=true := by decide
  exact connList pointR parentR 597 (by decide) (fun i h0 h1 => cert ⟨i,h1⟩ h0)
theorem inverseR : ∀ i : Fin 597, rankR (pointR i.val) = i.val := by decide
theorem countFromLookup (v : Nat → Cell) (inv : Cell → Nat) (n : Nat)
    (checked : ∀ i : Fin n, inv (v i.val) = i.val) : (listed v n).card = n := by
  have hinj : Set.InjOn v (↑(Finset.range n)) := by
    intro i hi j hj e
    calc
      i = inv (v i) := (checked ⟨i,Finset.mem_range.mp hi⟩).symm
      _ = inv (v j) := congrArg inv e
      _ = j := checked ⟨j,Finset.mem_range.mp hj⟩
  exact (Finset.card_image_of_injOn hinj).trans (Finset.card_range n)
theorem regionCard : region.card = 597 := countFromLookup pointR rankR 597 inverseR
def seg (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | k+1 => seg p lo k && p (lo+k)
theorem seg_spec (p : Nat → Bool) (lo k i : Nat) (h : seg p lo k = true)
    (h1 : lo ≤ i) (h2 : i < lo+k) : p i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨h',hl⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i=lo+k
    · simpa [e] using hl
    · exact ih h' (by omega)

theorem fromChunks (p : Nat → Bool)
    (h : ∀ k : Fin 19, seg p (32*k.val) 32 = true) (i : Fin 597) : p i.val = true := by
  have hi := i.isLt
  let k : Fin 19 := ⟨i.val/32,by omega⟩
  exact seg_spec p (32*k.val) 32 i.val (h k) (by dsimp [k]; omega) (by dsimp [k]; omega)
def edgeOK (n : Nat) : Bool := decide (n≥597 ∨ ∀ k : Fin 6,
    let p := add (pointR n) (dirs.get k)
    (rankR p<597 ∧ pointR (rankR p)=p) ∨ (rankO p<110 ∧ pointO (rankO p)=p))
private theorem edgeOK0 : seg edgeOK 0 32 = true := by decide
private theorem edgeOK1 : seg edgeOK 32 32 = true := by decide
private theorem edgeOK2 : seg edgeOK 64 32 = true := by decide
private theorem edgeOK3 : seg edgeOK 96 32 = true := by decide
private theorem edgeOK4 : seg edgeOK 128 32 = true := by decide
private theorem edgeOK5 : seg edgeOK 160 32 = true := by decide
private theorem edgeOK6 : seg edgeOK 192 32 = true := by decide
private theorem edgeOK7 : seg edgeOK 224 32 = true := by decide
private theorem edgeOK8 : seg edgeOK 256 32 = true := by decide
private theorem edgeOK9 : seg edgeOK 288 32 = true := by decide
private theorem edgeOK10 : seg edgeOK 320 32 = true := by decide
private theorem edgeOK11 : seg edgeOK 352 32 = true := by decide
private theorem edgeOK12 : seg edgeOK 384 32 = true := by decide
private theorem edgeOK13 : seg edgeOK 416 32 = true := by decide
private theorem edgeOK14 : seg edgeOK 448 32 = true := by decide
private theorem edgeOK15 : seg edgeOK 480 32 = true := by decide
private theorem edgeOK16 : seg edgeOK 512 32 = true := by decide
private theorem edgeOK17 : seg edgeOK 544 32 = true := by decide
private theorem edgeOK18 : seg edgeOK 576 32 = true := by decide
theorem edgeOKCert (i : Fin 597) : edgeOK i.val = true := by
  apply fromChunks
  intro k
  have hk := k.isLt
  interval_cases h : k.val 
  · exact edgeOK0
  · exact edgeOK1
  · exact edgeOK2
  · exact edgeOK3
  · exact edgeOK4
  · exact edgeOK5
  · exact edgeOK6
  · exact edgeOK7
  · exact edgeOK8
  · exact edgeOK9
  · exact edgeOK10
  · exact edgeOK11
  · exact edgeOK12
  · exact edgeOK13
  · exact edgeOK14
  · exact edgeOK15
  · exact edgeOK16
  · exact edgeOK17
  · exact edgeOK18
theorem certifyHole (inside outside : Nat → Cell) (rank : Cell → Nat) (n m : Nat)
    (conn : Connected (listed inside n)) (inv : ∀ i : Fin n, rank (inside i.val) = i.val)
    (free : ∀ j : Fin m, rank (outside j.val) = n)
    (edges : ∀ i : Fin n, ∀ k : Fin 6, let p := add (inside i.val) (dirs.get k)
      (∃ a ∈ Finset.range n, inside a = p) ∨ (∃ b ∈ Finset.range m, outside b = p)) :
    Hole (listed outside m) (listed inside n) := by
  refine ⟨conn,Finset.disjoint_left.mpr ?_,?_⟩
  · intro p hi ho
    obtain ⟨i,hidx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp ho
    have ee : n = i := (free ⟨j,Finset.mem_range.mp hj⟩).symm.trans
      ((congrArg rank eq).trans (inv ⟨i,Finset.mem_range.mp hidx⟩))
    exact (Nat.ne_of_lt (Finset.mem_range.mp hidx)) ee.symm
  · intro p hp d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hd
    exact (edges ⟨i,Finset.mem_range.mp hi⟩ k).imp Finset.mem_image.mpr Finset.mem_image.mpr
theorem actualHole : Hole (occupied witnessParts) region := by
  rw [equalsOccupied]
  apply certifyHole pointR pointO rankR 597 110 regionConnected inverseR
  · decide
  · intro i k
    have ht : ∀ l : Fin 6, let p := add (pointR i.val) (dirs.get l)
        (rankR p<597 ∧ pointR (rankR p)=p) ∨ (rankO p<110 ∧ pointO (rankO p)=p) :=
      (of_decide_eq_true (edgeOKCert i)).resolve_left (by omega)
    rcases ht k with ⟨h,e⟩ | ⟨h,e⟩
    · exact Or.inl ⟨_,Finset.mem_range.mpr h,e⟩
    · exact Or.inr ⟨_,Finset.mem_range.mpr h,e⟩
theorem lowerWitness (hi : inventory witnessParts) : ∃ F : Fence, ∃ r,
    Hole (occupied F.parts) r ∧ r.card = 597 :=
  ⟨⟨witnessParts,individualShapes,hi,nonoverlap,witnessConnected⟩,region,actualHole,regionCard⟩

def catalog : Array (Array (List Cell)) := #[#[],#[ [(0,0)] ],#[ [(0,0),(0,1)] ],#[ [(0,0),(0,1),(0,2)],[(0,0),(0,1),(1,0)],[(0,0),(0,1),(1,1)] ],#[ [(0,0),(0,1),(0,2),(0,3)],[(0,0),(0,1),(0,2),(1,0)],[(0,0),(0,1),(0,2),(1,2)],[(0,0),(0,1),(1,0),(1,1)],[(0,0),(0,1),(1,1),(1,2)],[(0,0),(0,1),(1,1),(2,0)],[(0,1),(1,1),(1,2),(2,0)] ],witnessLists]
def count (k : Nat) := (catalog.getD k #[]).size
def raw (k i : Nat) := (catalog.getD k #[]).getD i []
def shape (k i : Nat) := (raw k i).toFinset
def stepCode (k i : Nat) (p d : Cell) : Nat :=
  let off := (#[0,0,6,18,72] : Array Nat).getD k 0
  unpack 0x60d31106dcb2923b4c08000473b529e09311ced4c080009d4a5306da31a5f845b4f6c810001491da6040004ea5298100008e76a6923b4db4e0cbec2909e0eb275294c0800068d8609ac436043aac080005f710ebaca1a04000408755810000f5d58ada7062fb887810eab0200017b7c3db814c7aeac5020001edb96b4b1305cef0cbdbe1e040004087554f2c9f020001bc019bc5c467cd764a6f42eda7064b8293810000de00ce0400027964f970527020002db657a7b46c6f006702000235353449952b28ed76db2be040004b8293810eab020002040003f8115970527065d4e6d294c28375810001020002040004087558100010200020bedab45f897f022b020002141bab6803380db6705f6d6040004080006b6260de00ce040004b442a8b32a4c61e11bc019c080008b0c033d15a25a2154080004d4b4f020001bda97c58601810000de00ce44da8c2a4a580fcc0ded4be0400026a5a78ef4432e05ce040004080007f022aea5e89fc08ac080006f374745303eb22b526a5a7810001020002922b4b79ba3810000fe04565c0b9c74d8e7af4c34915a6040004080009688550200016de85555d459102e90e9296426c7408000776a5cb6f42a040004b442aac8ad5020001c5e453bb52e810001213639752d2c7817480b88ae2f22a0400056456a810a8b060d8e040004281818504c906158a0c1b1c0800082fd430dfe1a140c0c080008306cafe000a0c1b2417ea1810001060d8e0c040c181838100010200020c1b1c081018100010200020bfd1c08341810003060d8e0c0c1c1818181048305fe8e0400040800085030302000214030c0812287030102000a04000c080008102430a0186040004281818503050a0602140314081218100010200060c0c0c0800082ff4302048a140c041836283030506060203f81417fa1810001060606040d04081808102c105fe820c0c0408360 23 (off+6*(i*k+(raw k i).idxOf p)+dirs.idxOf d)
def idx (v : Nat) := v%32
def certMove (v : Nat) := rigid (((v/512%128:Int)-64),(((v/65536%128:Int)-64)))
  (v/32%8) (v/256%2 == 1)
abbrev GoodStep (k i : Nat) (p d : Cell) :=
  let v := stepCode k i p d
  let y := add p d
  y ∈ shape k i ∨ (idx v < count (k+1) ∧
    (shape (k+1) (idx v)).image (act (certMove v)) = insert y (shape k i))
theorem stepTable : ∀ k : Fin 5, ∀ i : Fin (count k.val), ∀ p ∈ raw k.val i.val,
    ∀ d ∈ dirs, GoodStep k.val i.val p d := by decide
def Rep (k : Nat) (s : Finset Cell) := ∃ i : Fin (count k), congruent (shape k i.val) s
theorem classified {s : Finset Cell} (h : Connected s) (bound : s.card ≤ 5) : Rep s.card s := by
  induction h with
  | one p =>
    rw [Finset.card_singleton]
    refine ⟨⟨0,by decide⟩,.shift p .ident,?_⟩
    change ({(0,0)} : Finset Cell).image (fun x => add p x) = {p}
    simp [add]
  | @addCell s p q hc hq ha ih =>
    by_cases hp : p ∈ s
    · rw [Finset.insert_eq_of_mem hp] at bound ⊢
      exact ih bound
    · rw [Finset.card_insert_of_not_mem hp] at bound ⊢
      obtain ⟨i,m,hm⟩ := ih (by omega)
      have hq' : q ∈ (shape s.card i.val).image (act m) := hm.symm ▸ hq
      obtain ⟨q0,hq0,eqQ⟩ := Finset.mem_image.mp hq'
      obtain ⟨d,hd,eqP⟩ := List.any_eq_true.mp ha
      have ep : add q d = p := beq_iff_eq.mp eqP
      obtain ⟨e,he,equ⟩ := pull m q0 d hd
      have maps : act m (add q0 e) = p := by rw [equ,eqQ,ep]
      have fresh : add q0 e ∉ shape s.card i.val := by
        intro contradiction
        exact hp (hm ▸ (Finset.mem_image.mpr ⟨add q0 e,contradiction,maps⟩))
      have step := stepTable ⟨s.card,by omega⟩ i q0 (List.mem_toFinset.mp hq0) e he
      obtain ⟨hi,eqNext⟩ := step.resolve_left fresh
      refine ⟨⟨_,hi⟩,congr_comp ⟨_,eqNext⟩ ⟨m,?_⟩⟩
      rw [Finset.image_insert,hm,maps]
def sig (i : Fin 22) : Int := (#[1460,616,460,340,1540,1780,978,592,866,314,
  940,1410,642,468,740,754,892,1202,1570,490,2350,250] : Array Int)[i.val]!
theorem sigValues : ∀ i : Fin 22, moment (witnessParts i) = sig i := by decide
theorem sigInjective : ∀ i j : Fin 22, sig i = sig j → i = j := by decide
theorem certifiedInventory : inventory witnessParts := by
  intro s hs
  have hr := classified hs.2 (le_of_eq hs.1)
  rw [hs.1] at hr
  obtain ⟨i,hi⟩ := hr
  let j : Fin 22 := ⟨i.val,by exact i.isLt⟩
  have hj : congruent (witnessParts j) s := by
    change congruent ((witnessLists.getD i.val []).toFinset) s at hi
    have hget : ∀ x : Fin 22, witnessLists.getD x.val [] = witnessLists[x.val]! := by decide
    rw [hget j] at hi
    exact hi
  refine ⟨j,hj,?_⟩
  intro r h
  apply sigInjective
  rw [← sigValues r,← sigValues j]
  exact (moment_congr h).trans (moment_congr hj).symm

abbrev V := ℚ × ℚ
def cross (u v : V) : ℚ := u.1*v.2-u.2*v.1
def vsum : List V → V
  | [] => (0,0)
  | v::vs => (v.1+(vsum vs).1,v.2+(vsum vs).2)
def twice : List V → ℚ
  | [] => 0
  | v::vs => cross v (vsum vs)+twice vs
theorem sectorPair (a b c d : ℚ) (ordered : 0 ≤ a*d-b*c) :
    twice [(a,0),(c,0),(0,b),(0,d)] - twice [(a,b),(c,d)] =
      a*b+c*d+2*min (a*d) (b*c) := by
  rw [min_eq_right (by linarith : b*c ≤ a*d)]
  simp [twice,cross,vsum]
  ring
def axialHex (u v w t : ℚ) : List V :=
  [(u+t/2,0),(0,v-t/2),(-(w+t/2),w+t/2),(-(u-t/2),0),(0,-(v+t/2)),(w-t/2,-(w-t/2))]
theorem hexShoelace (u v w t : ℚ) :
    twice (axialHex u v w t) = 2*(u*v+v*w+w*u-t^2/4) := by
  simp [axialHex,twice,cross,vsum]
  ring
theorem hexBound (u v w t : ℚ) :
    twice (axialHex u v w t)/2 ≤ (2*(u+v+w))^2/12 := by
  rw [hexShoelace]
  nlinarith only [sq_nonneg (u-v),sq_nonneg (v-w),sq_nonneg (w-u),sq_nonneg t]

structure Arc where
  x : Int
  y : Int
  z : Int
  deriving Inhabited, DecidableEq
def len (p : Arc) := p.x+p.y
def f (p : Arc) := 2*p.z-18*p.y*(p.x-p.y)
def wt (p : Arc) := f p - 198*p.y
def a (p : Arc) : Int := if p.y=2 then 1 else 0
def b (p : Arc) : Int := if p.y=3 then 1 else 0
def c (p : Arc) : Int := if p.y=5 then 1 else 0
abbrev Allowed (p : Arc) := p.y=0 ∨ (p.y=2 ∧ p.x≥4) ∨
  (p.y=3 ∧ p.x≥3) ∨ (p.y=5 ∧ p.x≥5)
structure Row where
  m : Int
  q : Int
  cap : Int
  variableCount : Int
  diagonalCount : Int
  choices : Array Arc
  deriving Inhabited
def rows : Array Row := #[⟨10,-360,4950,0,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,-15⟩,⟨2,0,0⟩,⟨2,1,-21⟩,⟨2,2,-72⟩,⟨3,0,3⟩,⟨3,1,-33⟩,⟨3,2,-87⟩,⟨4,0,0⟩,⟨4,1,-39⟩,⟨4,2,-108⟩,⟨5,0,3⟩,⟨5,1,-51⟩,⟨5,2,-123⟩,⟨6,0,0⟩,⟨6,1,-57⟩,⟨6,2,-144⟩,⟨7,0,3⟩,⟨7,1,-69⟩,⟨7,2,-159⟩,⟨8,0,0⟩,⟨8,1,-75⟩,⟨8,2,-180⟩,⟨9,0,-3⟩,⟨9,1,-87⟩,⟨10,0,-180⟩]⟩,
⟨8,-288,3960,0,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,3⟩,⟨3,1,33⟩,⟨3,2,57⟩,⟨3,3,-57⟩,⟨4,0,0⟩,⟨4,1,39⟩,⟨4,2,72⟩,⟨4,3,33⟩,⟨4,4,-72⟩,⟨5,0,3⟩,⟨5,1,-21⟩,⟨5,2,51⟩,⟨5,3,3⟩,⟨6,0,0⟩,⟨6,1,-15⟩,⟨6,2,-72⟩,⟨7,0,-3⟩,⟨7,1,-69⟩,⟨8,0,-144⟩]⟩,
⟨8,-288,3960,0,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,3⟩,⟨3,1,-33⟩,⟨3,2,15⟩,⟨3,3,-15⟩,⟨4,0,0⟩,⟨4,1,-33⟩,⟨4,2,-72⟩,⟨5,0,3⟩,⟨5,1,-51⟩,⟨5,2,-123⟩,⟨6,0,0⟩,⟨6,1,-57⟩,⟨6,2,-144⟩,⟨7,0,-3⟩,⟨7,1,-69⟩,⟨8,0,-144⟩]⟩,
⟨10,-756,4554,1,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,3⟩,⟨3,1,33⟩,⟨3,2,57⟩,⟨3,3,-87⟩,⟨4,0,0⟩,⟨4,1,39⟩,⟨4,2,72⟩,⟨4,3,-105⟩,⟨4,4,-72⟩,⟨5,0,3⟩,⟨5,1,51⟩,⟨5,2,93⟩,⟨5,3,-75⟩,⟨5,4,-33⟩,⟨6,0,0⟩,⟨6,1,57⟩,⟨6,2,108⟩,⟨6,3,51⟩,⟨6,4,-72⟩,⟨7,0,-3⟩,⟨7,1,-3⟩,⟨7,2,87⟩,⟨7,3,21⟩,⟨8,0,-72⟩,⟨8,1,3⟩,⟨8,2,-72⟩]⟩,
⟨6,-216,2970,0,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,-15⟩,⟨2,0,0⟩,⟨2,1,-21⟩,⟨2,2,-36⟩,⟨3,0,3⟩,⟨3,1,-33⟩,⟨3,2,-57⟩,⟨3,3,-87⟩,⟨4,0,0⟩,⟨4,1,-39⟩,⟨4,2,-108⟩,⟨5,0,-3⟩,⟨5,1,-51⟩,⟨6,0,-108⟩]⟩,
⟨8,-828,3420,1,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,36⟩,⟨2,1,51⟩,⟨2,2,0⟩,⟨3,0,75⟩,⟨3,1,39⟩,⟨3,2,-15⟩,⟨3,3,-87⟩,⟨4,0,72⟩,⟨4,1,33⟩,⟨4,2,0⟩,⟨4,3,-39⟩,⟨4,4,-144⟩,⟨5,0,69⟩,⟨5,1,21⟩,⟨5,2,-21⟩,⟨5,3,-69⟩,⟨6,0,-36⟩,⟨6,1,-87⟩,⟨6,2,-144⟩]⟩,
⟨6,-72,3114,0,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,36⟩,⟨2,1,51⟩,⟨2,2,0⟩,⟨3,0,75⟩,⟨3,1,39⟩,⟨3,2,-15⟩,⟨3,3,-87⟩,⟨4,0,72⟩,⟨4,1,33⟩,⟨4,2,-36⟩,⟨5,0,69⟩,⟨5,1,21⟩,⟨6,0,-36⟩]⟩,
⟨8,-828,3420,1,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,3⟩,⟨3,1,-33⟩,⟨3,2,15⟩,⟨3,3,-15⟩,⟨4,0,0⟩,⟨4,1,-33⟩,⟨4,2,0⟩,⟨4,3,-39⟩,⟨4,4,-144⟩,⟨5,0,-3⟩,⟨5,1,-51⟩,⟨5,2,-21⟩,⟨5,3,-69⟩,⟨6,0,-108⟩,⟨6,1,-87⟩,⟨6,2,-144⟩]⟩,
⟨8,-684,3564,1,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,3⟩,⟨3,1,33⟩,⟨3,2,57⟩,⟨3,3,-15⟩,⟨4,0,0⟩,⟨4,1,39⟩,⟨4,2,72⟩,⟨4,3,33⟩,⟨4,4,-72⟩,⟨5,0,-3⟩,⟨5,1,-21⟩,⟨5,2,51⟩,⟨5,3,3⟩,⟨6,0,-72⟩,⟨6,1,-15⟩,⟨6,2,-72⟩]⟩,
⟨10,-900,4410,1,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,3⟩,⟨3,1,33⟩,⟨3,2,57⟩,⟨3,3,-15⟩,⟨4,0,0⟩,⟨4,1,39⟩,⟨4,2,72⟩,⟨4,3,33⟩,⟨4,4,-72⟩,⟨5,0,-3⟩,⟨5,1,-51⟩,⟨5,2,51⟩,⟨5,3,3⟩,⟨5,4,-105⟩,⟨6,0,-108⟩,⟨6,1,-87⟩,⟨6,2,36⟩,⟨6,3,-21⟩,⟨6,4,-144⟩,⟨7,0,-141⟩,⟨7,1,-75⟩,⟨7,2,15⟩,⟨7,3,-51⟩,⟨8,0,-144⟩,⟨8,1,-69⟩,⟨8,2,-144⟩]⟩,
⟨8,-540,3708,1,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,36⟩,⟨2,1,51⟩,⟨2,2,72⟩,⟨3,0,75⟩,⟨3,1,105⟩,⟨3,2,129⟩,⟨3,3,57⟩,⟨4,0,72⟩,⟨4,1,111⟩,⟨4,2,144⟩,⟨4,3,105⟩,⟨4,4,0⟩,⟨5,0,3⟩,⟨5,1,51⟩,⟨5,2,123⟩,⟨5,3,75⟩,⟨6,0,0⟩,⟨6,1,57⟩,⟨6,2,0⟩]⟩,
⟨10,-876,4434,0,1,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,3⟩,⟨3,1,33⟩,⟨3,2,57⟩,⟨3,3,87⟩,⟨4,0,0⟩,⟨4,1,39⟩,⟨4,2,72⟩,⟨4,3,111⟩,⟨4,4,144⟩,⟨5,0,-3⟩,⟨5,1,-51⟩,⟨5,2,-51⟩,⟨5,3,-3⟩,⟨5,4,105⟩,⟨5,5,57⟩,⟨6,0,-108⟩,⟨6,1,-87⟩,⟨6,2,-36⟩,⟨6,3,21⟩,⟨6,4,-36⟩]⟩,
⟨8,-144,4104,0,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,36⟩,⟨2,1,51⟩,⟨2,2,36⟩,⟨3,0,75⟩,⟨3,1,39⟩,⟨3,2,15⟩,⟨3,3,-15⟩,⟨4,0,72⟩,⟨4,1,33⟩,⟨4,2,0⟩,⟨4,3,-39⟩,⟨4,4,-144⟩,⟨5,0,75⟩,⟨5,1,21⟩,⟨5,2,-21⟩,⟨5,3,-69⟩,⟨6,0,72⟩,⟨6,1,15⟩,⟨6,2,-72⟩,⟨7,0,69⟩,⟨7,1,3⟩,⟨8,0,-72⟩]⟩,
⟨8,-828,3420,1,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,36⟩,⟨2,1,51⟩,⟨2,2,36⟩,⟨3,0,75⟩,⟨3,1,39⟩,⟨3,2,15⟩,⟨3,3,-15⟩,⟨4,0,72⟩,⟨4,1,33⟩,⟨4,2,0⟩,⟨4,3,-39⟩,⟨4,4,-144⟩,⟨5,0,69⟩,⟨5,1,21⟩,⟨5,2,-21⟩,⟨5,3,-69⟩,⟨6,0,-36⟩,⟨6,1,-87⟩,⟨6,2,-144⟩]⟩,
⟨8,-684,3564,1,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,3⟩,⟨3,1,33⟩,⟨3,2,57⟩,⟨3,3,-15⟩,⟨4,0,0⟩,⟨4,1,39⟩,⟨4,2,72⟩,⟨4,3,33⟩,⟨4,4,-72⟩,⟨5,0,-69⟩,⟨5,1,-21⟩,⟨5,2,51⟩,⟨5,3,3⟩,⟨6,0,-72⟩,⟨6,1,-15⟩,⟨6,2,-72⟩]⟩,
⟨10,-1020,4290,0,1,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,-3⟩,⟨3,1,-33⟩,⟨3,2,15⟩,⟨3,3,15⟩,⟨4,0,-72⟩,⟨4,1,-33⟩,⟨4,2,0⟩,⟨4,3,39⟩,⟨4,4,72⟩,⟨5,0,-141⟩,⟨5,1,-93⟩,⟨5,2,-21⟩,⟨5,3,-69⟩,⟨5,4,33⟩,⟨5,5,-15⟩,⟨6,0,-144⟩,⟨6,1,-87⟩,⟨6,2,-108⟩,⟨6,3,-51⟩,⟨6,4,-108⟩]⟩,
⟨10,-1164,4146,0,1,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,3⟩,⟨3,1,33⟩,⟨3,2,57⟩,⟨3,3,-87⟩,⟨4,0,0⟩,⟨4,1,39⟩,⟨4,2,72⟩,⟨4,3,33⟩,⟨4,4,0⟩,⟨5,0,-69⟩,⟨5,1,-21⟩,⟨5,2,51⟩,⟨5,3,3⟩,⟨5,4,-39⟩,⟨5,5,-87⟩,⟨6,0,-72⟩,⟨6,1,-15⟩,⟨6,2,-72⟩,⟨6,3,-123⟩,⟨6,4,-180⟩]⟩,
⟨8,0,4248,0,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,3⟩,⟨3,1,33⟩,⟨3,2,57⟩,⟨3,3,-87⟩,⟨4,0,72⟩,⟨4,1,105⟩,⟨4,2,36⟩,⟨4,3,-39⟩,⟨4,4,-144⟩,⟨5,0,147⟩,⟨5,1,93⟩,⟨5,2,21⟩,⟨5,3,-69⟩,⟨6,0,144⟩,⟨6,1,87⟩,⟨6,2,0⟩,⟨7,0,141⟩,⟨7,1,75⟩,⟨8,0,0⟩]⟩,
⟨6,-360,2826,0,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,-3⟩,⟨3,1,-33⟩,⟨3,2,15⟩,⟨3,3,-15⟩,⟨4,0,-72⟩,⟨4,1,-33⟩,⟨4,2,-72⟩,⟨5,0,-75⟩,⟨5,1,-123⟩,⟨6,0,-180⟩]⟩,
⟨6,-216,2970,0,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,87⟩,⟨2,0,72⟩,⟨2,1,93⟩,⟨2,2,108⟩,⟨3,0,69⟩,⟨3,1,39⟩,⟨3,2,87⟩,⟨3,3,57⟩,⟨4,0,0⟩,⟨4,1,39⟩,⟨4,2,0⟩,⟨5,0,-3⟩,⟨5,1,-51⟩,⟨6,0,-108⟩]⟩,
⟨6,-360,2826,0,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,-3⟩,⟨3,1,-33⟩,⟨3,2,15⟩,⟨3,3,-15⟩,⟨4,0,-72⟩,⟨4,1,-33⟩,⟨4,2,-72⟩,⟨5,0,-75⟩,⟨5,1,-123⟩,⟨6,0,-180⟩]⟩,
⟨8,-684,3564,1,0,#[⟨0,0,0⟩,⟨1,0,3⟩,⟨1,1,15⟩,⟨2,0,0⟩,⟨2,1,21⟩,⟨2,2,36⟩,⟨3,0,3⟩,⟨3,1,33⟩,⟨3,2,57⟩,⟨3,3,-15⟩,⟨4,0,0⟩,⟨4,1,39⟩,⟨4,2,72⟩,⟨4,3,33⟩,⟨4,4,-72⟩,⟨5,0,-69⟩,⟨5,1,-21⟩,⟨5,2,51⟩,⟨5,3,3⟩,⟨6,0,-72⟩,⟨6,1,-15⟩,⟨6,2,-72⟩]⟩]
abbrev I := Fin 22
def row (i : I) := rows[i.val]!
abbrev Select := (i : I) → Fin (row i).choices.size
def pick (s : Select) (i : I) : Arc := (row i).choices[s i]
def total {k : Nat} (g : Fin k → Int) : Int := ∑ i, g i
theorem totals :
    total (fun i => (row i).m) = 178 ∧ total (fun i => (row i).q) = -12096 ∧
    total (fun i => (row i).cap) = 82422 ∧ total (fun i => (row i).variableCount) = 9 ∧
    total (fun i => (row i).diagonalCount) = 3 := by decide
abbrev Facts (r : Row) (p : Arc) :=
  0 ≤ len p ∧ len p ≤ r.m ∧ 531*len p + wt p ≤ r.cap ∧ 0 ≤ b p ∧
  (len p = r.m → 0 ≤ r.q - wt p) ∧
  (len p = r.m → r.q-wt p ≤ 111 →
    Allowed p ∧ a p + b p = r.variableCount ∧ c p = r.diagonalCount ∧
    p.y = 2*a p + 3*b p + 5*c p ∧ p.y^2 = 4*a p + 9*b p + 25*c p ∧
    12*b p ≤ r.q-wt p)
theorem checkedRows : ∀ (i : I) (j : Fin (row i).choices.size),
    Facts (row i) ((row i).choices[j]) := by decide
structure Bin where
  nA : Fin 10
  nB : Fin 5
  nC : Fin 4
def tri (n : Nat) : Nat := n*(n-1)/2
def cost (s : Bin) : Int :=
  let a := s.nA.val
  let b := s.nB.val
  let c := s.nC.val
  Int.ofNat (4*tri a + 4*(tri (a/2)+tri (a-a/2)) + 6*a*b + 10*a*c +
    9*tri b + 15*b*c + 25*tri c)
theorem prices : ∀ (a : Fin 10) (b : Fin 5) (c : Fin 4),
    10*(a.val:Int)+12*(b.val:Int)+16*(c.val:Int)-16 ≤ cost ⟨a,b,c⟩ ∧
    10*(a.val:Int)+13*(b.val:Int)+17*(c.val:Int)-17 ≤ cost ⟨a,b,c⟩ := by decide
abbrev T (s : Select) (g : Arc → Int) := total (fun i => g (pick s i))
structure Projection (n : Nat) where
  s : Select
  coarse : 144*(n:Int) ≤ 3*(T s len)^2 - 3*(T s Arc.y)^2 + T s f
  mixed : (∀ i, Allowed (pick s i)) → T s b ≤ 4 →
    ∃ bins : Fin 6 → Bin,
      total (fun k => ((bins k).nA.val:Int)) = T s a ∧
      total (fun k => ((bins k).nB.val:Int)) = T s b ∧
      total (fun k => ((bins k).nC.val:Int)) = T s c ∧
      144*(n:Int) ≤ 3*(T s len)^2 + T s f -
        18*(T s (fun p => p.y^2)) - 36*total (fun k => cost (bins k))

theorem tot_add {k} (g h : Fin k → Int) :
    total (fun i => g i+h i) = total g + total h := Finset.sum_add_distrib
theorem tot_sub {k} (g h : Fin k → Int) :
    total (fun i => g i-h i) = total g - total h := Finset.sum_sub_distrib
theorem tot_mul {k} (m : Int) (g : Fin k → Int) :
    total (fun i => m*g i) = m*total g := (Finset.mul_sum _ _ _).symm
theorem tot_const {k} (m : Int) : total (fun _ : Fin k => m) = (k:Int)*m := by simp [total]
theorem tot_mono {k} {g h : Fin k → Int} (H : ∀ i, g i ≤ h i) : total g ≤ total h :=
  Finset.sum_le_sum (fun i _ => H i)
theorem tot_eq {k} {g h : Fin k → Int} (H : ∀ i, g i = h i) : total g = total h :=
  Finset.sum_congr rfl (fun i _ => H i)
theorem entry_le_total {k} {g : Fin k → Int} (H : ∀ i, 0 ≤ g i) (i : Fin k) :
    g i ≤ total g := Finset.single_le_sum (fun j _ => H j) (Finset.mem_univ i)

theorem binBounds (bs : Fin 6 → Bin) :
    let A := total (fun k => ((bs k).nA.val:Int))
    let B := total (fun k => ((bs k).nB.val:Int))
    let C := total (fun k => ((bs k).nC.val:Int))
    let P := total (fun k => cost (bs k))
    10*A+12*B+16*C-96 ≤ P ∧ 10*A+13*B+17*C-102 ≤ P := by
  have h (k : Fin 6) := prices (bs k).nA (bs k).nB (bs k).nC
  have h1 := tot_mono (fun k => (h k).1)
  have h2 := tot_mono (fun k => (h k).2)
  simp only [tot_add,tot_sub,tot_mul,tot_const] at h1 h2
  exact ⟨h1,h2⟩

theorem count_le_four (j d : Int) (hj : 0≤j) (hd : 12*j≤d)
    (h : d+3*((33+j)-33)^2≤111) : j≤4 := by
  by_cases small : j ≤ 4
  · exact small
  · have step : 0 ≤ j-5 := by omega
    nlinarith only [h,hd,mul_nonneg hj step,step]

theorem arithmetic {n : Nat} (g : Projection n) : n ≤ 597 := by
  let s := g.s
  have h (i : I) : Facts (row i) (pick s i) := checkedRows i (s i)
  obtain ⟨tm,tq,tc,tv,td⟩ := totals
  have Lpos : 0 ≤ T s len := Finset.sum_nonneg (fun i _ => (h i).1)
  have Lmax := tot_mono (fun i => (h i).2.1)
  rw [tm] at Lmax
  change T s len ≤ 178 at Lmax
  have cap := tot_mono (fun i => (h i).2.2.1)
  simp only [wt,tot_add,tot_sub,tot_mul,tc] at cap
  change 531*T s len+(T s f-198*T s Arc.y) ≤ 82422 at cap
  have coarse := g.coarse
  change 144*(n:Int) ≤ 3*(T s len)^2 - 3*(T s Arc.y)^2 + T s f at coarse
  by_contra hn
  have hn' : (598:Int) ≤ (n:Int) := by omega
  have L : T s len = 178 := by
    by_contra ne
    have hl : 0 ≤ 177-T s len := by omega
    nlinarith only [Lpos, mul_nonneg Lpos hl, sq_nonneg (T s Arc.y - 33), cap, coarse, hn']
  rw [L] at coarse
  have eachLen (i : I) : len (pick s i) = (row i).m := by
    have h0 (k : I) : 0 ≤ (row k).m-len (pick s k) := sub_nonneg.mpr (h k).2.1
    have hi := entry_le_total h0 i
    rw [tot_sub,tm] at hi
    change (row i).m - len (pick s i) ≤ 178 - T s len at hi
    rw [L] at hi
    linarith [(h i).2.1]
  let d (i : I) := (row i).q - wt (pick s i)
  have dpos (i : I) : 0 ≤ d i := (h i).2.2.2.2.1 (eachLen i)
  have dval : total d = -12096 - (T s f-198*T s Arc.y) := by
    dsimp only [d,wt,T]
    rw [tot_sub,tq,tot_sub,tot_mul]
  have budget : total d + 3*(T s Arc.y-33)^2 ≤ 111 := by
    nlinarith only [coarse,dval,hn']
  have near (i : I) :=
    (h i).2.2.2.2.2 (eachLen i) (show d i ≤ 111 by
      nlinarith only [budget,entry_le_total dpos i,sq_nonneg (T s Arc.y-33)])
  have ab := tot_eq (fun i => (near i).2.1)
  have cntC := tot_eq (fun i => (near i).2.2.1)
  have yy := tot_eq (fun i => (near i).2.2.2.1)
  have squares := tot_eq (fun i => (near i).2.2.2.2.1)
  have loss := tot_mono (fun i => (near i).2.2.2.2.2)
  simp only [tot_add,tot_mul,tv,td] at ab cntC yy squares loss
  change T s a+T s b=9 at ab
  change T s c=3 at cntC
  change T s Arc.y=2*T s a+3*T s b+5*T s c at yy
  change T s (fun p => p.y^2)=4*T s a+9*T s b+25*T s c at squares
  change 12*T s b ≤ total d at loss
  have Y : T s Arc.y = 33+T s b := by omega
  have bp : 0 ≤ T s b := Finset.sum_nonneg (fun i _ => (h i).2.2.2.1)
  rw [Y] at budget
  have j4 := count_le_four (T s b) (total d) bp loss budget
  have fl : T s f ≤ -5562 + 186*T s b := by omega
  obtain ⟨bs,ba,bb,bc,bound⟩ := g.mixed (fun i => (near i).1) j4
  obtain ⟨h1,h2⟩ := binBounds bs
  rw [ba,bb,bc] at h1 h2
  change 10*T s a + 12*T s b + 16*T s c - 96 ≤ total (fun k => cost (bs k)) at h1
  change 10*T s a + 13*T s b + 17*T s c - 102 ≤ total (fun k => cost (bs k)) at h2
  change 144*(n:Int) ≤ 3*(T s len)^2+T s f-18*T s (fun p => p.y^2)-
    36*total (fun k => cost (bs k)) at bound
  rw [L,squares] at bound
  norm_num1 at bound
  omega

def sectorWitness : Fin 5 → Fin 6 → Bin :=
  let data : Array (Array (Nat × Nat × Nat)) := #[#[ (1,0,1),(1,0,1),(1,0,1),(2,0,0),(2,0,0),(2,0,0) ],
#[ (1,0,1),(1,0,1),(1,0,1),(2,0,0),(2,0,0),(1,1,0) ],
#[ (1,0,1),(1,0,1),(1,0,1),(2,0,0),(1,1,0),(1,1,0) ],
#[ (1,0,1),(1,0,1),(1,0,1),(1,1,0),(1,1,0),(1,1,0) ],
#[ (1,0,1),(1,0,1),(1,0,1),(1,1,0),(1,1,0),(0,2,0) ]]
  fun j k =>
    let t := (data[j.val]!)[k.val]!
    ⟨⟨t.1%10,Nat.mod_lt _ (by decide)⟩,⟨t.2.1%5,Nat.mod_lt _ (by decide)⟩,
      ⟨t.2.2%4,Nat.mod_lt _ (by decide)⟩⟩
def leastCost (j : Fin 5) : Int := (#[42,44,46,48,51] : Array Int)[j.val]!
def binCosts (j : Fin 5) : Set Int := {v | ∃ bs : Fin 6 → Bin,
    total (fun k => ((bs k).nA.val:Int)) = 9-j.val ∧
    total (fun k => ((bs k).nB.val:Int)) = j.val ∧
    total (fun k => ((bs k).nC.val:Int)) = 3 ∧ total (fun k => cost (bs k)) = v}
theorem exactFive (j : Fin 5) : IsLeast (binCosts j) (leastCost j) := by
  constructor
  · refine ⟨sectorWitness j,?_⟩
    have h : ∀ v : Fin 5,
      total (fun k => (((sectorWitness v k).nA.val):Int)) = 9-(v.val:Int) ∧
      total (fun k => (((sectorWitness v k).nB.val):Int)) = (v.val:Int) ∧
      total (fun k => (((sectorWitness v k).nC.val):Int)) = 3 ∧
      total (fun k => cost (sectorWitness v k)) = leastCost v := by decide
    exact h j
  · rintro p ⟨bs,ha,hb,hc,rfl⟩
    obtain ⟨h1,h2⟩ := binBounds bs
    rw [ha,hb,hc] at h1 h2
    have form : ∀ v : Fin 5, leastCost v = max (42+2*(v.val:Int)) (39+3*(v.val:Int)) := by decide
    rw [form]
    apply max_le <;> omega

theorem axes {o r : Finset Cell} (H : Hole o r) {p : Cell} (hp : p ∈ r) :
    (∃ q ∈ o, q.1 = p.1) ∧ (∃ q ∈ o, q.2 = p.2) := by
  constructor
  · let s := r.filter (fun z => z.1 = p.1)
    have hn : s.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
    obtain ⟨z,hz,maximal⟩ := s.exists_max_image Prod.snd hn
    obtain ⟨hr,eq⟩ := Finset.mem_filter.mp hz
    have away : add z (0,1) ∉ r := by
      intro hh
      have high := maximal (add z (0,1)) (Finset.mem_filter.mpr ⟨hh,by simpa [add] using eq⟩)
      simp [add] at high
    exact ⟨_, (H.2.2 z hr (0,1) (by decide)).resolve_left away,by simpa [add] using eq⟩
  · let s := r.filter (fun z => z.2 = p.2)
    have hn : s.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
    obtain ⟨z,hz,maximal⟩ := s.exists_max_image Prod.fst hn
    obtain ⟨hr,eq⟩ := Finset.mem_filter.mp hz
    have away : add z (1,0) ∉ r := by
      intro hh
      have high := maximal (add z (1,0)) (Finset.mem_filter.mpr ⟨hh,by simpa [add] using eq⟩)
      simp [add] at high
    exact ⟨_, (H.2.2 z hr (1,0) (by decide)).resolve_left away,by simpa [add] using eq⟩
abbrev Box (p : Cell) := -6 < p.1 ∧ p.1 < 28 ∧ -32 < p.2 ∧ p.2 < 2
theorem boxForHole {r : Finset Cell} (h : Hole (listed pointO 110) r) {p : Cell} (hp : p∈r) :
    Box p := by
  have cert : ∀ i : Fin 110, Box (pointO i.val) := by decide
  obtain ⟨⟨q,hq,eq⟩,⟨v,hv,ev⟩⟩ := axes h hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  have ca : Box (pointO i) := cert ⟨i,Finset.mem_range.mp hi⟩
  have cb : Box (pointO j) := cert ⟨j,Finset.mem_range.mp hj⟩
  exact ⟨eq ▸ ca.1,eq ▸ ca.2.1,ev ▸ cb.2.2.1,ev ▸ cb.2.2.2⟩
def pointE (n : Nat) := decode (unpack 0x2644c794929651cc69012064147f9453162e45d8bd17e2dc7e9433121c4398750ee1e4378b51f6504c38290560b41783106609c368b31f24fcc27e0fc5f93f37e8fd5fb3ef8250d62c47b93d305e63cd79cf3de83d17a4f4de5bee8230d22bc7a93b301d43a9754eadd63ad75cebdd83ca7db04219c568f32725fb8670ee21c4b8a716e31c6bc97d903e194558f126e5f3416c8d95b33676d0da5b53eb81d0c62a4779352f5a1343688d15a334781b0c229c769332f190321644c8d9242f8a51d64c4bb5fcbfd8030185d1463a497974b6d6e2dd5bd14239c96972ae15caba5771ca4acb852ca5d4c49496e9d13ac9396c9452949296a8be48cb4416832484b33d07a647cb238d23a589a23472365817f3012325795d95c4ea5691622f2b0798f495722468caa9102ba54c8719e2b445ca890d1905608a0d129e42c638822243384594d212314400cc110114838c30fe0e8650860863043e8381081043d8361040fc1a7f0f582001e7eef55d981d7a8ec81f01c7620f40db8e6d8d281e01a6d6d240cb4864cc101d01864ac0d7083902ec09702be0700596fabd5360dc0aabc5349e12b2344241e82c0145329dd2aa334227bce69ab31259ca28df17a26c3c85706a04d3b254464840f71cc354620b31442444006f0bc1341e02b03402494d18a0f3da72cd49872ca50c908ff1ba2ec4c8770aa0cc08a3041c7b0e51a830c590a11201fc3705d0980ec1501901041a7ace49a730a58ca091f1fa36c5c8970ea14c1880f3d4720d31842c45008f0fc1b42e04b0740a40c0071c734a60cb093f23a3ec6c8b712a1cc2882f01a690c116027c4707d0d816c2503905005c030c095f27a46c7c8d716a24c3884f05a02caf13c2343e06b0b41241c02702c0144ec8c8f71aa2cc4886f09a0ac049181ec350590900dc130150081ea34c5888f0da12c148071a42c04706c0940a0030af11a1ac2482700a2303504804c0103484704a00c2302400408c00800 11 n)
def parentE (n : Nat) := unpack 0x80a007f5fd7e9fa7ddf67d9f37c9f27bdee7b5ed7a9e97a1e8795e478de2789df779dd771dc765d875dd6755d5749d1741cf739ce72dca725c871dc6719c3709c1701bf6f9be6edba6e5b86ddb66d5b56cdb26c5b06bdae6b5ad6b1ab6a9a96a1a7699a5695a3689a16819f6799d6759b6699966197659956559464d926459063d8e6398d6358c62d8a6258862187619856118360982605805fd7e5f57d5f17b5e9795e1785dd765d5745d1725c5705bd6f5b56c5ad6b5a9695a16759d655916358d62585605815f5795d5755c56d5b569595655755d555555354d52549505414e5314c5294a5214851d475154550d415053f4fd3d4f53c4f13b4ed3a4e5374d9344d1324c5314bd2f4b92c4b12949d264952448d214811f4791d4711a465184611745915451134491143d0e4390d4310b42d0a425094210741d054150440d00400ff3f8fd3f0fc3ecfa3e8f83dcf73d4f53d0f03c0ef3b8ee3b4ed3b0eb3a0e7398e538ce3388e1380de378dd370db364d9360d7358d0340cf338cd330cb328c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb02bcae2b4ac2acab2a8a92a0a7298a5290a3288a12809f2789d2709b268992649825c962549424c922449023c8e2348c22c8a22488220872188521083208812007f1f87d1f07b1e8791e0781dc761d4741cc721c4701bc6e1b46c1ac6a1a4691a0671986519063188611805f1785d1705b16c5a1645815c561545414c521445013c4e1384d1304b1284912047118451104310842104400fc3e0f43c0ec3a0e4380dc370d8350d0330c8310c02f0b82d0b42c0ac2a0a42809c260942409023088210801f0781d0701c06c1a0641805c160541505013048110400f03c0e0340c02c0a0280902007018060140400c03008010040000000 10 n
def rankE (p : Cell) := unpack 0x205812007e9f27a1dc739be6b59d639825e16f59d6056d5754d5053148515414f53b4e5364cd304b5284891b80a03805fb7cde9775cf6fdae6798f60d795c1685855c561545454d525465093e81a064c92f4b1274851a451fd7f9ff7f1f47a9de741c06bd9f641845e9715a56281a0681a0681a0681a0681a0681a06819264811944d0d7d9f77e1f97d5eb77dd1705b0681916157b5c96a81a0681a0681a0681a0681a0681a0681a0647d184490c421ed7b9ef7c1f17b1e0749c26c5a1649865f17381a0681a0681a0681a0681a0681a0681a0681a064450b41d04789e3791e5799e7785d370db26899361e0681a0681a0681a0681a0681a0681a0681a0681a0681a06819033fdd5759d7761d9769db751c46cda36520681a0681a0681a0681a0681a0681a0681a0681a0681a06819023f8fb719c7721c9729cb731cd715b46920681a0681a0681a0681a0681a0681a0681a0681a0681a0681a063f4fa3ddb56d9b76e1b96e9bb6f1bd81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818f4695a669da86a5aa6adac81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818f33bd9565997661996699b81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818f23b8ec621896298b6318d6720681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818eb39d7d5f97f6018181a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818ea398e25d1755d97781a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06394e13756b5b16d5ba0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818e0370d858d645956681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0636cd733d5d5795f81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818d6338bd5655a81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818d5334bc2a95555a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818d4330bb2a49854a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818d332cba2a09721d4e53e0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06328b929c96218775294b81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06324b829895214761a14781a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06320b7294942107519c5a50d4481a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0631cb62909320c74198591353f5020681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06318b528c922087319458130414f20681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06314b428891204721905712c400d93a81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818b3284902007118c561283f0d42c4dd3881a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818b22808f1fc70188551243e0d02b08d344d60681a0681a0681a0681a0681a0681a0681a0681a0681a06310b127c8e1f86f184541203d0cc2a0881b4c6064ae0681a0681a0681a0681a0681a0681a0681a0681a0630cb02788d1f46e1805311c3c0c8290841a0512e4a92581a0681a0681a0681a0681a0681a0681a0681a06308af2748c1f06d17c521183b0c4280801904c0e4a52447a0681a0681a0681a0681a0681a0681a06818d2304ae2708b1ec6c178511143a0c02707c180480d02523475174420681a0681a0681a0681a0681a06818d1300ad26c8a1e86b17450110390bc26078170440c020054711643d0a41901818f93d8f1818e9390df36a062fcac268891e46a1704f10c380b825074160400b01c040091543909415003f0f83d4f03b4e838cde364d02f8ab264881e06916c4e108370b4240701503c0a0180300400 10 (key p)
theorem noExterior {r : Finset Cell} (h : Hole (listed pointO 110) r) :
    ∀ n, n<518 → pointE n ∉ r := by
  have inv : ∀ i : Fin 110, rankO (pointO i.val) = i.val := by decide
  have free : ∀ i : Fin 518, rankO (pointE i.val) = 110 := by decide
  have esc : ∀ i : Fin 518, i.val ≠ 0 → parentE i.val < i.val ∧
      adj (pointE (parentE i.val)) (pointE i.val) = true := by decide
  have outside (i : Nat) (hi : i<518) : pointE i ∉ listed pointO 110 := by
    intro hin
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hin
    have ee : j=110 := (inv ⟨j,Finset.mem_range.mp hj⟩).symm.trans
      ((congrArg rankO he).trans (free ⟨i,hi⟩))
    exact (Nat.ne_of_lt (Finset.mem_range.mp hj)) ee
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hr
    by_cases zero : n=0
    · subst n
      have bb := (boxForHole h hr).1
      have pos : (pointE 0).1 = -6 := by decide
      rw [pos] at bb
      omega
    · obtain ⟨less,neighbor⟩ := esc ⟨n,hn⟩ zero
      obtain ⟨d,hd,ed⟩ := List.any_eq_true.mp neighbor
      have eq : add (pointE n) d = pointE (parentE n) := beq_iff_eq.mp ed
      have small : parentE n < 518 := Nat.lt_trans less hn
      have step := h.2.2 (pointE n) hr d hd
      rw [eq] at step
      exact ih (parentE n) less small (step.resolve_right (outside _ small))
def cellOK (n : Nat) : Bool := decide (n≥1225 ∨
  let p := decode n
  (rankR p<597 ∧ pointR (rankR p)=p) ∨ (rankO p<110 ∧ pointO (rankO p)=p) ∨
    (rankE p<518 ∧ pointE (rankE p)=p))
private theorem cellBlock0 : seg cellOK 0 32 = true := by decide
private theorem cellBlock1 : seg cellOK 32 32 = true := by decide
private theorem cellBlock2 : seg cellOK 64 32 = true := by decide
private theorem cellBlock3 : seg cellOK 96 32 = true := by decide
private theorem cellBlock4 : seg cellOK 128 32 = true := by decide
private theorem cellBlock5 : seg cellOK 160 32 = true := by decide
private theorem cellBlock6 : seg cellOK 192 32 = true := by decide
private theorem cellBlock7 : seg cellOK 224 32 = true := by decide
private theorem cellBlock8 : seg cellOK 256 32 = true := by decide
private theorem cellBlock9 : seg cellOK 288 32 = true := by decide
private theorem cellBlock10 : seg cellOK 320 32 = true := by decide
private theorem cellBlock11 : seg cellOK 352 32 = true := by decide
private theorem cellBlock12 : seg cellOK 384 32 = true := by decide
private theorem cellBlock13 : seg cellOK 416 32 = true := by decide
private theorem cellBlock14 : seg cellOK 448 32 = true := by decide
private theorem cellBlock15 : seg cellOK 480 32 = true := by decide
private theorem cellBlock16 : seg cellOK 512 32 = true := by decide
private theorem cellBlock17 : seg cellOK 544 32 = true := by decide
private theorem cellBlock18 : seg cellOK 576 32 = true := by decide
private theorem cellBlock19 : seg cellOK 608 32 = true := by decide
private theorem cellBlock20 : seg cellOK 640 32 = true := by decide
private theorem cellBlock21 : seg cellOK 672 32 = true := by decide
private theorem cellBlock22 : seg cellOK 704 32 = true := by decide
private theorem cellBlock23 : seg cellOK 736 32 = true := by decide
private theorem cellBlock24 : seg cellOK 768 32 = true := by decide
private theorem cellBlock25 : seg cellOK 800 32 = true := by decide
private theorem cellBlock26 : seg cellOK 832 32 = true := by decide
private theorem cellBlock27 : seg cellOK 864 32 = true := by decide
private theorem cellBlock28 : seg cellOK 896 32 = true := by decide
private theorem cellBlock29 : seg cellOK 928 32 = true := by decide
private theorem cellBlock30 : seg cellOK 960 32 = true := by decide
private theorem cellBlock31 : seg cellOK 992 32 = true := by decide
private theorem cellBlock32 : seg cellOK 1024 32 = true := by decide
private theorem cellBlock33 : seg cellOK 1056 32 = true := by decide
private theorem cellBlock34 : seg cellOK 1088 32 = true := by decide
private theorem cellBlock35 : seg cellOK 1120 32 = true := by decide
private theorem cellBlock36 : seg cellOK 1152 32 = true := by decide
private theorem cellBlock37 : seg cellOK 1184 32 = true := by decide
private theorem cellBlock38 : seg cellOK 1216 32 = true := by decide
theorem classifyCell (i : Fin 1225) : cellOK i.val = true := by
  have hs : ∀ k : Fin 39, seg cellOK (32*k.val) 32 = true := by
    intro k
    have hk := k.isLt
    interval_cases hx : k.val
    · exact cellBlock0
    · exact cellBlock1
    · exact cellBlock2
    · exact cellBlock3
    · exact cellBlock4
    · exact cellBlock5
    · exact cellBlock6
    · exact cellBlock7
    · exact cellBlock8
    · exact cellBlock9
    · exact cellBlock10
    · exact cellBlock11
    · exact cellBlock12
    · exact cellBlock13
    · exact cellBlock14
    · exact cellBlock15
    · exact cellBlock16
    · exact cellBlock17
    · exact cellBlock18
    · exact cellBlock19
    · exact cellBlock20
    · exact cellBlock21
    · exact cellBlock22
    · exact cellBlock23
    · exact cellBlock24
    · exact cellBlock25
    · exact cellBlock26
    · exact cellBlock27
    · exact cellBlock28
    · exact cellBlock29
    · exact cellBlock30
    · exact cellBlock31
    · exact cellBlock32
    · exact cellBlock33
    · exact cellBlock34
    · exact cellBlock35
    · exact cellBlock36
    · exact cellBlock37
    · exact cellBlock38
  have hi := i.isLt
  let k : Fin 39 := ⟨i.val/32,by omega⟩
  exact seg_spec cellOK (32*k.val) 32 i.val (hs k) (by dsimp [k]; omega) (by dsimp [k]; omega)
theorem boxKey {p : Cell} (h : Box p) : key p < 1225 ∧ decode (key p) = p := by
  rcases h with ⟨h1,h2,h3,h4⟩
  constructor
  · dsimp [key]; omega
  · apply Prod.ext <;> dsimp [decode,key] <;> omega
theorem onlyWitnessHole {r : Finset Cell} (h : Hole (occupied witnessParts) r) : r ⊆ region := by
  rw [equalsOccupied] at h
  intro p hp
  obtain ⟨lh,he⟩ := boxKey (boxForHole h hp)
  have term := of_decide_eq_true (classifyCell ⟨key p,lh⟩)
  change key p ≥ 1225 ∨ _ at term
  have hc := term.resolve_left (by omega)
  change (_ ∧ pointR (rankR (decode (key p)))=_) ∨ (_ ∧ pointO (rankO (decode (key p)))=_) ∨
    (_ ∧ pointE (rankE (decode (key p)))=_) at hc
  rw [he] at hc
  rcases hc with ⟨hb,ee⟩ | ⟨hb,ee⟩ | ⟨hb,ee⟩
  · exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr hb,ee⟩
  · exact (Finset.disjoint_left.mp h.2.1 hp (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr hb,ee⟩)).elim
  · exact (noExterior h (rankE p) hb (ee.symm ▸ hp)).elim
def actualFence : Fence := ⟨witnessParts,individualShapes,certifiedInventory,nonoverlap,witnessConnected⟩
theorem witnessScore : score actualFence = 597 := by
  have ub : ∀ n ∈ sizes actualFence, n ≤ 597 := by
    rintro n (rfl | ⟨r,hr,rfl⟩)
    · decide
    · exact le_trans (Finset.card_le_card (onlyWitnessHole hr)) (le_of_eq regionCard)
  exact le_antisymm (csSup_le ⟨0,Or.inl rfl⟩ ub)
    (le_csSup ⟨597,ub⟩ (show 597 ∈ sizes actualFence from Or.inr ⟨region,actualHole,regionCard⟩))

theorem symmetricAdj {p q : Cell} (h : adj p q = true) : adj q p = true := by
  obtain ⟨d,hd,eq⟩ := List.any_eq_true.mp h
  have e : add q d = p := beq_iff_eq.mp eq
  have inv : ∀ v ∈ dirs, (-v.1,-v.2) ∈ dirs := by decide
  refine List.any_eq_true.mpr ⟨(-d.1,-d.2),inv _ hd,beq_iff_eq.mpr ?_⟩
  rw [← e]
  ext <;> simp [add]
theorem neighborIn {o r : Finset Cell} (H : Hole o r) {a b : Cell}
    (hc : adj a b = true) (hb : b∈r) (ha : a∉o) : a∈r := by
  obtain ⟨d,hd,eq⟩ := List.any_eq_true.mp hc
  have e : add b d = a := beq_iff_eq.mp eq
  have t := H.2.2 b hb d hd
  rw [e] at t
  exact t.resolve_right ha
theorem componentSeparation {o r s : Finset Cell} (H : Hole o r) (C : Connected s) :
    Disjoint s o → (s ⊆ r ∨ Disjoint s r) := by
  induction C with
  | one p =>
    intro _
    by_cases h : p∈r
    · exact Or.inl (Finset.singleton_subset_iff.mpr h)
    · exact Or.inr (by simpa using h)
  | @addCell s p q cs hq ha ih =>
    intro hf
    have hs : Disjoint s o := Finset.disjoint_left.mpr
      (fun a has => Finset.disjoint_left.mp hf (Finset.mem_insert_of_mem has))
    rcases ih hs with inc | dis
    · have hp := neighborIn H ha (inc hq) (Finset.disjoint_left.mp hf (Finset.mem_insert_self p s))
      exact Or.inl (Finset.insert_subset hp inc)
    · apply Or.inr
      apply Finset.disjoint_left.mpr
      intro a ha' hr
      rcases Finset.mem_insert.mp ha' with rfl | hh
      · exact Finset.disjoint_left.mp dis hq (neighborIn H (symmetricAdj ha) hr (Finset.disjoint_left.mp hs hq))
      · exact Finset.disjoint_left.mp dis hh hr
theorem nonemptyConnected {s : Finset Cell} (c : Connected s) : s.Nonempty := by
  induction c with
  | one p => exact ⟨p,by simp⟩
  | @addCell t p q _ _ _ _ => exact ⟨p,Finset.mem_insert_self p t⟩
theorem uniqueWitnessHole {r : Finset Cell} (h : Hole (occupied witnessParts) r) : r=region := by
  have inc := onlyWitnessHole h
  rcases componentSeparation h actualHole.1 actualHole.2.1 with inside | dis
  · exact le_antisymm inc inside
  · obtain ⟨p,hp⟩ := nonemptyConnected h.1
    exact (Finset.disjoint_left.mp dis (inc hp) hp).elim

#print axioms uniqueWitnessHole
#print axioms witnessScore
theorem certifiedPlacement : ∃ F : Fence, ∃ r, Hole (occupied F.parts) r ∧ r.card=597 :=
  lowerWitness certifiedInventory
def GeometricInput : Prop := ∀ (F : Fence) (r : Finset Cell),
  Hole (occupied F.parts) r → Nonempty (Projection r.card)
theorem pentahexMaximum (geometry : GeometricInput) : ExactMaximum := by
  apply greatest_from_holes _ certifiedPlacement
  intro F r hr
  obtain ⟨g⟩ := geometry F r hr
  exact arithmetic g
#print axioms certifiedInventory
#print axioms actualHole
#print axioms certifiedPlacement
#print axioms checkedRows
#print axioms arithmetic
#print axioms exactFive
#print axioms sectorPair
#print axioms hexBound
#print axioms pentahexMaximum
end Pentahex597
