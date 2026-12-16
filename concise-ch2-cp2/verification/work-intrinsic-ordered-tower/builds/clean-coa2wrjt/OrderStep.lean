import OrderRational
import OrderRoots
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]

def ext_total (s : Total F) (D : Rad F) : Total (Ext s D) where
  dec x := cone_dec s D x.re x.im
  total x := cone_total s D x.re x.im
  mul := fun h k => cone_mul s D h k

structure Floor where
  L : Level
  order : Total L.F
  bound : Bounded L.F

def start : Floor :=
  ⟨⟨Rational.Q,Rational.base,Rational.roots,Rational.listing⟩,rationalTotal,rationalBounded⟩

structure Insertion (A : Floor) (x : A.L.F) where
  B : Floor
  map : Emb A.L.F B.L.F
  reflects : ∀ a, pos (map.send a) ↔ pos a
  root : pos x → ∃ y, y*y = map.send x

/- Only nonnegative nonsquares trigger an enlargement. A former
   element cannot acquire a new sign under this inclusion. -/
def insertRoot (A : Floor) (x : A.L.F) : Insertion A x :=
  letI := A.order.dec x
  if h : pos x then
    match Roots.find x with
    | .inl y => ⟨A,Emb.ident,fun _ => Iff.rfl,fun _ => ⟨y.val,y.property⟩⟩
    | .inr m =>
      let D : Rad A.L.F := ⟨x,h,m.down⟩
      let B : Floor := ⟨⟨Ext A.order D,field,roots,listing A.order D A.L.listing⟩,
        ext_total A.order D,ext_bounded A.order D A.bound⟩
      ⟨B,emb A.order D,cone_emb D,fun _ => ⟨_,adjoined A.order D⟩⟩
  else ⟨A,Emb.ident,fun _ => Iff.rfl,fun p => (h p).elim⟩

def combineEmb {G H : Type} [Base G] [Base H] (i : Emb F G) (j : Emb G H) :
    Emb F H where
  send a := j.send (i.send a)
  inj := fun h => i.inj (j.inj h)
  zero := (congrArg j.send i.zero).trans j.zero
  one := (congrArg j.send i.one).trans j.one
  add x y := (congrArg j.send (i.add x y)).trans (j.add _ _)
  mul x y := (congrArg j.send (i.mul x y)).trans (j.mul _ _)
  neg x := (congrArg j.send (i.neg x)).trans (j.neg _)
  inv x := (congrArg j.send (i.inv x)).trans (j.inv _)

structure Double (A : Floor) (x : A.L.F) extends Insertion A x where
  pyth : ∃ y, y*y = map.send (𝟙+x*x)

/- Keep the old tower interface. At the same code we also process x
   itself, so that every positive element eventually has a root. -/
def both (A : Floor) (x : A.L.F) : Double A x :=
  let u := insertRoot A x
  let v := insertRoot u.B (u.map.send (𝟙+x*x))
  { B := v.B
    map := combineEmb u.map v.map
    reflects a := (v.reflects _).trans (u.reflects a)
    root := by
      intro hx
      obtain ⟨y,eq⟩ := u.root hx
      exact ⟨v.map.send y,(v.map.mul _ _).symm.trans (congrArg v.map.send eq)⟩
    pyth := v.root ((u.reflects _).mpr (pos_add _ _ nn_one (pos_square x))) }

#print axioms insertRoot
#print axioms both
end Concise.FieldModel.Ordered
