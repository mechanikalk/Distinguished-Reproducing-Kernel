import NativeCodeCounterGrid
import NativeCodeWhole
import NativeCodeOrbitGroup

/-! Orthogonal copies of the two phase orbits, glued only at the origin.
The block index assigned to the origin has no effect on kernel values. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Many
open Orbit (Phase Val rotate zeroVal)

inductive Pt where
  | origin
  | A (n : Nat) (r : Phase)
  | B (n : Nat) (r : Phase)

open Pt

def block : Pt → Nat
  | origin => 0
  | A n _ | B n _ => n

def tag : Pt → Orbit.Pt
  | origin => .origin
  | A _ r => .A r
  | B _ r => .B r

def put (n : Nat) : Orbit.Pt → Pt
  | .origin => origin
  | .A r => A n r
  | .B r => B n r

theorem tag_put (n : Nat) (x : Orbit.Pt) : tag (put n x)=x := by cases x <;> rfl

theorem put_tag (x : Pt) : put (block x) (tag x)=x := by cases x <;> rfl

theorem point_eq {x y : Pt} (h : block x=block y) (g : tag x=tag y) : x=y := by
  exact (put_tag x).symm.trans (by rw [h,g]; exact put_tag y)

def K (x y : Pt) := if block x=block y then Orbit.K (tag x) (tag y) else Val.unit

def Q (x y : Pt) := K x y=zeroVal

def turn (x : Pt) := put (block x) (Orbit.turn (tag x))

theorem tag_turn (x : Pt) : tag (turn x)=Orbit.turn (tag x) := tag_put _ _

theorem block_turn (x : Pt) : block (turn x)=block x := by cases x <;> rfl

theorem turn_preserves (x y : Pt) : K (turn x) (turn y)=K x y := by
  unfold K
  rw [block_turn,block_turn,tag_turn,tag_turn,Orbit.turn_preserves]

theorem turn_four (x : Pt) : turn (turn (turn (turn x)))=x := by
  apply point_eq
  · rw [block_turn,block_turn,block_turn,block_turn]
  · rw [tag_turn,tag_turn,tag_turn,tag_turn,Orbit.turn_four]

theorem turn_square_ne (n : Nat) : turn (turn (A n .p0))≠A n .p0 :=
  fun eq => Orbit.turn_square_ne (congrArg tag eq)

theorem turn_symmetry : Whole.Symmetry K turn := by
  refine ⟨turn_preserves,?_,fun y => ⟨_,turn_four y⟩⟩
  intro x y h
  exact (turn_four x).symm.trans (by rw [h,turn_four])

theorem diag (x : Pt) : K x x=Orbit.K (tag x) (tag x) := if_pos rfl

private theorem unit_diag (x : Pt) (h : Val.unit=rotate (K x x)) : x=origin := by
  rw [diag] at h
  cases x with
  | origin => rfl
  | A _ _ | B _ _ => exact Val.noConfusion h

theorem turn_iff (x y : Pt) :
    (K x x=K y y ∧ K x y=rotate (K x x)) ↔ y=turn x := by
  constructor
  · rintro ⟨d,t⟩
    have same : block x=block y := by
      by_cases eq : block x=block y
      · exact eq
      have u := (if_neg eq : K x y=Val.unit).symm.trans t
      exact congrArg block ((unit_diag _ u).trans
        (unit_diag _ (u.trans (congrArg rotate d))).symm)
    apply point_eq (same.symm.trans (block_turn x).symm)
    rw [tag_turn]
    apply (Orbit.turn_iff _ _).mp
    exact ⟨(diag x).symm.trans (d.trans (diag y)),
      (if_pos same : K x y=_).symm.trans (t.trans (congrArg rotate (diag x)))⟩
  · rintro rfl
    refine ⟨(turn_preserves x x).symm,?_⟩
    unfold K
    rw [if_pos (block_turn x).symm,if_pos rfl,tag_turn]
    exact ((Orbit.turn_iff _ _).mpr rfl).2

theorem central (g : Pt → Pt) (hg : Whole.Symmetry K g) (x : Pt) :
    turn (g x)=g (turn x) :=
  Whole.rule_exact (K:=K) (r:=fun a b c => a=c ∧ b=rotate a) turn_iff g hg x

#print axioms Pt
#print axioms K
#print axioms Q
#print axioms turn
#print axioms turn_preserves
#print axioms turn_four
#print axioms turn_square_ne
#print axioms turn_symmetry
#print axioms turn_iff
#print axioms central
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Many
