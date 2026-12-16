import TowerField
import QuadraticStep
import SquareBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]

/- The cone of a Base is only required to contain squares, be
   additive and pointed. We additionally carry a decidable total order. -/
structure Total (F : Type) [Base F] where
  dec : ∀ x : F, Decidable (pos x)
  total : ∀ x : F, pos x ∨ pos (-x)
  mul : ∀ {x y : F}, pos x → pos y → pos (x*y)

def numeral (F : Type) [Base F] (n : Nat) : F :=
  Nat.rec (motive := fun _ => F) 𝟘 (fun _ a => a + 𝟙) n

def Bounded (F : Type) [Base F] := ∀ x : F, ∃ n, pos (numeral F n + -x)

structure Rad (F : Type) [Base F] where
  d : F
  nd : pos d
  nonsquare : ∀ a : F, a*a ≠ d

def Cone (D : Rad F) (a b : F) :=
  (pos a ∧ pos (Quadratic.norm D.d a b)) ∨ (pos b ∧ pos (-Quadratic.norm D.d a b))

end Concise.FieldModel.Ordered
