import FieldBase

/- A triangular enumeration visits a pair (stage, code) after the stage is available. -/
set_option autoImplicit false
set_option genInjectivity false
namespace Concise.FieldModel
open Base

def diag : Nat → Nat
  | 0 => 0
  | n+1 => diag n + n + 1

def pair (i j : Nat) := diag (j+i) + i

def advance : Nat × Nat → Nat × Nat
  | (a,0) => (0,a+1)
  | (a,b+1) => (a+1,b)

def split : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => advance (split n)

theorem walk (n i j : Nat) (h : split n = (0,j+i)) :
    split (n+i) = (i,j) := by
  induction i generalizing j with
  | zero => exact h
  | succ i ih =>
    have t : split n = (0,j+1+i) := h.trans (congrArg (fun a => (0,a)) (Nat.succ_add j i).symm)
    exact congrArg advance (ih (j+1) t)

theorem split_diag (n : Nat) : split (diag n) = (0,n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t := walk (diag n) n 0 (ih.trans (congrArg (fun a => (0,a)) (Nat.zero_add n).symm))
    exact congrArg advance t

theorem split_pair (i j : Nat) : split (pair i j) = (i,j) :=
  walk _ i j (split_diag (j+i))

theorem pair_ge (i j : Nat) : i ≤ pair i j := Nat.le_add_left i _

def Listing.nat : Listing Nat := ⟨id,id,fun _ => rfl⟩

def Listing.prod {X Y : Type} (a : Listing X) (b : Listing Y) : Listing (X × Y) where
  encode p := pair (a.encode p.1) (b.encode p.2)
  decode n := (a.decode (split n).1,b.decode (split n).2)
  back := by
    rintro ⟨x,y⟩
    dsimp only
    rw [split_pair]
    dsimp only
    rw [a.back, b.back]

structure Step (F : Type) [Base F] (x : F) where
  target : Type
  base : Base target
  roots : @Roots target base
  listing : Listing target
  emb : @Emb F target _ base
  witness : target
  square : letI := base
           witness * witness = emb.send (𝟙 + x*x)

#print axioms split_pair
#print axioms pair_ge
#print axioms Listing.prod
#print axioms Step
end Concise.FieldModel
