import Coding
import QuadraticRoots

/-! A strict quadratic step with a specified inclusion, square root and enumeration. -/
set_option autoImplicit false
namespace Concise.FieldModel.Quadratic
open Base
variable {F : Type} [Base F]

def listing (x : F) (h : ∀ r : F, r*r ≠ 𝟙 + x*x) (l : Listing F) :
    Listing (Ext x h) where
  encode p := (l.prod l).encode (p.re, p.im)
  decode n := let p := (l.prod l).decode n
              ⟨p.1,p.2⟩
  back p := congrArg (fun q : F × F => (Ext.mk q.1 q.2 : Ext x h))
    ((l.prod l).back (p.re,p.im))

def extension [Roots F] (x : F) (h : ∀ r : F, r*r ≠ 𝟙 + x*x) (l : Listing F) :
    Step F x where
  target := Ext x h
  base := field
  roots := roots
  listing := listing x h l
  emb := emb x h
  witness := ⟨𝟘, 𝟙⟩
  square := adjoined x h

#print axioms listing
#print axioms extension
end Concise.FieldModel.Quadratic
