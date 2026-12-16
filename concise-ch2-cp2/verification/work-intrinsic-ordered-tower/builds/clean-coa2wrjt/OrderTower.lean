import OrderStep
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]

/- A reader assigns every natural code a value at the current level.
   Only codes born at the next level need new readings. -/
structure Reader where
  A : Floor
  get : Nat → A.L.F

def next (S : Reader) (n : Nat) (d : Double S.A (S.get n)) : Reader :=
  ⟨d.B,fun k => if index k = n+1 then d.B.L.listing.decode (split k).2
    else d.map.send (S.get k)⟩

def levels : Nat → Reader :=
  Nat.rec (motive := fun _ => Reader) ⟨start,fun k => start.L.listing.decode (split k).2⟩
    (fun n S => next S n (both S.A (S.get n)))

theorem at_home (S : Reader) (n : Nat) (d : Double S.A (S.get n))
    (x : d.B.L.F) : (next S n d).get (code d.B.L (n+1) x) = x := by
  change (if index (pair (n+1) (d.B.L.listing.encode x)) = n+1 then
      d.B.L.listing.decode (split (pair (n+1) (d.B.L.listing.encode x))).2
      else d.map.send (S.get (pair (n+1) (d.B.L.listing.encode x)))) = x
  have eq : index (pair (n+1) (d.B.L.listing.encode x)) = n+1 := index_code _ _ x
  rw [if_pos eq,split_pair]
  exact d.B.L.listing.back x

theorem at_past (S : Reader) (n : Nat) (d : Double S.A (S.get n))
    (k : Nat) (h : index k ≤ n) :
    (next S n d).get k = d.map.send (S.get k) :=
  if_neg (show index k ≠ n+1 from fun eq =>
    Nat.not_succ_le_self n (Nat.le_trans (Nat.le_of_eq eq.symm) h))

def stageStep (n : Nat) := both (levels n).A ((levels n).get n)

def series : Tower where
  level n := ⟨(levels n).A.L,(levels n).get⟩
  emb n := (stageStep n).map
  home n := by
    cases n with
    | zero =>
      intro x
      change start.L.listing.decode (split (pair 0 (start.L.listing.encode x))).2 = x
      rw [split_pair]
      exact start.L.listing.back x
    | succ n => exact at_home (levels n) n (stageStep n)
  past n := at_past (levels n) n (stageStep n)
  adjoin n := (stageStep n).pyth

theorem reflects (n : Nat) (a : series.At n) :
    pos ((series.emb n).send a) ↔ pos a := (stageStep n).reflects a

theorem positive_root (n : Nat) (h : pos (series.read n n)) :
    ∃ y, y*y = (series.emb n).send (series.read n n) :=
  (stageStep n).root h

def ordering (n : Nat) : Total (series.At n) := (levels n).A.order

theorem finite_bound (n : Nat) : Bounded (series.At n) := (levels n).A.bound

#print axioms series
#print axioms ordering
#print axioms positive_root
#print axioms reflects
#print axioms finite_bound
end Concise.FieldModel.Ordered
