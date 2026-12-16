import Init

/-!
A finite incidence table with three indices. A label (i,v) consists of an
index A,B,C and an even-parity bit vector, coded by 0,1,2,3 for 000,110,101,011
respectively in A,B,C order. The contact rule is v[j] ≠ w[i]. Cycling the
coordinates and adding 110 on indices A,B preserve contacts. Adding 110
on *all* indices flips precisely the A and B columns.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

namespace Concise.ThirdLab

inductive Spot where
  | A0 | A1 | A2 | A3 | B0 | B1 | B2 | B3 | C0 | C1 | C2 | C3

open Spot

def edge : Spot → Spot → Bool
  | A0 => fun
    | A0 => false
    | A1 => true
    | A2 => true
    | A3 => false
    | B0 => false
    | B1 => true
    | B2 => true
    | B3 => false
    | C0 => false
    | C1 => true
    | C2 => true
    | C3 => false
  | A1 => fun
    | A0 => true
    | A1 => false
    | A2 => false
    | A3 => true
    | B0 => true
    | B1 => false
    | B2 => false
    | B3 => true
    | C0 => false
    | C1 => true
    | C2 => true
    | C3 => false
  | A2 => fun
    | A0 => true
    | A1 => false
    | A2 => false
    | A3 => true
    | B0 => false
    | B1 => true
    | B2 => true
    | B3 => false
    | C0 => true
    | C1 => false
    | C2 => false
    | C3 => true
  | A3 => fun
    | A0 => false
    | A1 => true
    | A2 => true
    | A3 => false
    | B0 => true
    | B1 => false
    | B2 => false
    | B3 => true
    | C0 => true
    | C1 => false
    | C2 => false
    | C3 => true
  | B0 => fun
    | A0 => false
    | A1 => true
    | A2 => false
    | A3 => true
    | B0 => false
    | B1 => true
    | B2 => false
    | B3 => true
    | C0 => false
    | C1 => true
    | C2 => false
    | C3 => true
  | B1 => fun
    | A0 => true
    | A1 => false
    | A2 => true
    | A3 => false
    | B0 => true
    | B1 => false
    | B2 => true
    | B3 => false
    | C0 => false
    | C1 => true
    | C2 => false
    | C3 => true
  | B2 => fun
    | A0 => true
    | A1 => false
    | A2 => true
    | A3 => false
    | B0 => false
    | B1 => true
    | B2 => false
    | B3 => true
    | C0 => true
    | C1 => false
    | C2 => true
    | C3 => false
  | B3 => fun
    | A0 => false
    | A1 => true
    | A2 => false
    | A3 => true
    | B0 => true
    | B1 => false
    | B2 => true
    | B3 => false
    | C0 => true
    | C1 => false
    | C2 => true
    | C3 => false
  | C0 => fun
    | A0 => false
    | A1 => false
    | A2 => true
    | A3 => true
    | B0 => false
    | B1 => false
    | B2 => true
    | B3 => true
    | C0 => false
    | C1 => false
    | C2 => true
    | C3 => true
  | C1 => fun
    | A0 => true
    | A1 => true
    | A2 => false
    | A3 => false
    | B0 => true
    | B1 => true
    | B2 => false
    | B3 => false
    | C0 => false
    | C1 => false
    | C2 => true
    | C3 => true
  | C2 => fun
    | A0 => true
    | A1 => true
    | A2 => false
    | A3 => false
    | B0 => false
    | B1 => false
    | B2 => true
    | B3 => true
    | C0 => true
    | C1 => true
    | C2 => false
    | C3 => false
  | C3 => fun
    | A0 => false
    | A1 => false
    | A2 => true
    | A3 => true
    | B0 => true
    | B1 => true
    | B2 => false
    | B3 => false
    | C0 => true
    | C1 => true
    | C2 => false
    | C3 => false

def hit (x y : Spot) := edge x y = true

def rotate : Spot → Spot
  | A0 => B0
  | A1 => B3
  | A2 => B1
  | A3 => B2
  | B0 => C0
  | B1 => C3
  | B2 => C1
  | B3 => C2
  | C0 => A0
  | C1 => A3
  | C2 => A1
  | C3 => A2

def tilt : Spot → Spot
  | A0 => A1
  | A1 => A0
  | A2 => A3
  | A3 => A2
  | B0 => B1
  | B1 => B0
  | B2 => B3
  | B3 => B2
  | C0 => C0
  | C1 => C1
  | C2 => C2
  | C3 => C3

def slide : Spot → Spot
  | A0 => A1
  | A1 => A0
  | A2 => A3
  | A3 => A2
  | B0 => B1
  | B1 => B0
  | B2 => B3
  | B3 => B2
  | C0 => C1
  | C1 => C0
  | C2 => C3
  | C3 => C2

def toggle : Spot → Bool → Bool
  | A0 => Bool.not
  | A1 => Bool.not
  | A2 => Bool.not
  | A3 => Bool.not
  | B0 => Bool.not
  | B1 => Bool.not
  | B2 => Bool.not
  | B3 => Bool.not
  | C0 => id
  | C1 => id
  | C2 => id
  | C3 => id

theorem edge_symm (x y : Spot) : edge x y = edge y x := by
  cases x <;> cases y <;> rfl

theorem edge_irrefl (x : Spot) : edge x x = false := by cases x <;> rfl

theorem edge_turn (x y : Spot) : edge (rotate x) (rotate y) = edge x y := by
  cases x <;> cases y <;> rfl

theorem edge_tilt (x y : Spot) : edge (tilt x) (tilt y) = edge x y := by
  cases x <;> cases y <;> rfl

theorem edge_slide (x y : Spot) : edge (slide x) y = toggle y (edge x y) := by
  cases x <;> cases y <;> rfl

theorem toggle_twice (x : Spot) (b : Bool) : toggle x (toggle x b) = b := by
  cases x <;> cases b <;> rfl

theorem tilt_twice (x : Spot) : tilt (tilt x) = x := by cases x <;> rfl

theorem slide_twice (x : Spot) : slide (slide x) = x := by cases x <;> rfl

theorem rotate_thrice (x : Spot) : rotate (rotate (rotate x)) = x := by cases x <;> rfl

theorem slide_flip (x : Spot) : hit x A0 ∨ hit (slide x) A0 := by
  cases x <;> first | exact .inl rfl | exact .inr rfl

theorem slide_not_fix (x : Spot) : slide x ≠ x := by
  cases x <;> intro h <;> exact Bool.noConfusion (congrArg (fun i => edge i A0) h)

theorem miss {x y : Spot} (h : edge x y = false) : ¬hit x y :=
  fun c => Bool.noConfusion (h.symm.trans c)

theorem common0 (y : Spot) : ∃ z, hit A0 z ∧ hit y z := by
  cases y
  · exact ⟨A1, rfl, rfl⟩
  · exact ⟨C1, rfl, rfl⟩
  · exact ⟨B1, rfl, rfl⟩
  · exact ⟨A1, rfl, rfl⟩
  · exact ⟨A1, rfl, rfl⟩
  · exact ⟨A2, rfl, rfl⟩
  · exact ⟨A2, rfl, rfl⟩
  · exact ⟨A1, rfl, rfl⟩
  · exact ⟨A2, rfl, rfl⟩
  · exact ⟨A1, rfl, rfl⟩
  · exact ⟨A1, rfl, rfl⟩
  · exact ⟨A2, rfl, rfl⟩

theorem miss0 (y : Spot) : ∃ z, ¬hit z A0 ∧ ¬hit z y := by
  cases y
  · exact ⟨A0, miss rfl, miss rfl⟩
  · exact ⟨C0, miss rfl, miss rfl⟩
  · exact ⟨B0, miss rfl, miss rfl⟩
  · exact ⟨A0, miss rfl, miss rfl⟩
  · exact ⟨A0, miss rfl, miss rfl⟩
  · exact ⟨A3, miss rfl, miss rfl⟩
  · exact ⟨A3, miss rfl, miss rfl⟩
  · exact ⟨A0, miss rfl, miss rfl⟩
  · exact ⟨A0, miss rfl, miss rfl⟩
  · exact ⟨A3, miss rfl, miss rfl⟩
  · exact ⟨A3, miss rfl, miss rfl⟩
  · exact ⟨A0, miss rfl, miss rfl⟩

theorem dominates0 (y : Spot) (inc : ∀ t, hit A0 t → hit y t) : y = A0 := by
  cases y
  · rfl
  · exact False.elim (Bool.noConfusion (inc A1 rfl))
  · exact False.elim (Bool.noConfusion (inc A1 rfl))
  · exact False.elim (Bool.noConfusion (inc B1 rfl))
  · exact False.elim (Bool.noConfusion (inc A2 rfl))
  · exact False.elim (Bool.noConfusion (inc A1 rfl))
  · exact False.elim (Bool.noConfusion (inc A1 rfl))
  · exact False.elim (Bool.noConfusion (inc A2 rfl))
  · exact False.elim (Bool.noConfusion (inc A1 rfl))
  · exact False.elim (Bool.noConfusion (inc A2 rfl))
  · exact False.elim (Bool.noConfusion (inc A2 rfl))
  · exact False.elim (Bool.noConfusion (inc A1 rfl))

#print axioms Spot
#print axioms edge
#print axioms hit
#print axioms rotate
#print axioms tilt
#print axioms slide
#print axioms toggle
#print axioms edge_symm
#print axioms edge_irrefl
#print axioms edge_turn
#print axioms edge_tilt
#print axioms edge_slide
#print axioms toggle_twice
#print axioms tilt_twice
#print axioms slide_twice
#print axioms rotate_thrice
#print axioms slide_flip
#print axioms slide_not_fix
#print axioms miss
#print axioms common0
#print axioms miss0
#print axioms dominates0
end Concise.ThirdLab

