import TowerField
import SquareBase
import QuadraticStep
import Complexify

/- The initial field is rational. Each strict extension supplies one
   missing root. The union and its complexification meet the plane interface. -/
set_option autoImplicit false
namespace Concise.FieldModel
open ClaudeModel

def rationalLevel : Level := ⟨Rational.Q,Rational.base,Rational.roots,Rational.listing⟩

def grow : Grow := fun L x h => Quadratic.extension x h L.listing

def closure : Tower := build grow rationalLevel

@[implicit_reducible] def Tower.model (T : Tower) : Fld T.Limit where
  zero := T.zero
  one := T.one
  add := T.add
  mul := T.mul
  neg := T.neg
  inv := T.inv
  conj := id
  add_assoc := T.add_assoc
  add_comm := T.add_comm
  add_zero := T.add_zero
  add_neg := T.add_neg
  mul_assoc := T.mul_assoc
  mul_comm := T.mul_comm
  mul_one := T.mul_one
  mul_add := T.mul_add
  mul_inv := T.mul_inv
  conj_add := fun _ _ => rfl
  conj_mul := fun _ _ => rfl
  conj_conj := fun _ => rfl
  one_ne_zero := T.one_ne_zero
  dec := fun x y => match T.dec x y with
    | .isTrue h => .inl h
    | .isFalse h => .inr h
  aniso := T.aniso
  pyth := T.pyth

def Ground := closure.Limit

instance ground : Fld Ground := closure.model

theorem fixed (x : Ground) : Fld.conj x = x := rfl

abbrev Extension := Cplx Ground

instance extensionField : Fld Extension := Cplx.field fixed

def groundListing : Listing Ground := ⟨closure.key,closure.put,closure.put_key⟩

def extensionListing : Listing Extension where
  encode p := (groundListing.prod groundListing).encode (p.re,p.im)
  decode n := let p := (groundListing.prod groundListing).decode n
              ⟨p.1,p.2⟩
  back p := congrArg (fun q : Ground × Ground => (Cplx.mk q.1 q.2 : Extension))
    ((groundListing.prod groundListing).back (p.re,p.im))

theorem countable_witnesses : Nonempty (Listing Ground) ∧ Nonempty (Listing Extension) :=
  ⟨⟨groundListing⟩,⟨extensionListing⟩⟩

theorem field_exists : ∃ F : Type, Nonempty (Fld F) :=
  ⟨Extension,⟨extensionField⟩⟩

theorem no_imaginary (x : Ground) : x*x ≠ -𝟙 := Cplx.real_no_i fixed x

theorem imaginary :
    ∃ i : Extension, i*i = -𝟙 ∧ Fld.conj i = -i ∧ Fld.conj i ≠ i :=
  ⟨Cplx.i Ground,Cplx.i_sq fixed,Cplx.i_conj fixed,Cplx.i_conj_ne fixed⟩

theorem incompatible :
    ∀ f : Extension → Ground, f 𝟙 = 𝟙 → (∀ z, f (-z) = -f z) →
      (∀ z w, f (z*w) = f z * f w) → False :=
  Cplx.no_map fixed fixed

#print axioms rationalLevel
#print axioms grow
#print axioms closure
#print axioms ground
#print axioms extensionField
#print axioms countable_witnesses
#print axioms field_exists
#print axioms no_imaginary
#print axioms imaginary
#print axioms incompatible
end Concise.FieldModel
