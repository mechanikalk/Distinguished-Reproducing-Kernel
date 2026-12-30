import RHShearProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


theorem shear_embed (probe : ProbeSum Q U) (sum : U x y z) : IntrinsicSum Q x y z :=
  ⟨U,probe,sum⟩

theorem shear_still (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ef : Same Q f e o) (probe : ProbeSum Q U) (xf : Same Q f x o) :
    ContactColumn Q e f x x :=
  ⟨o,x,o,shear_miss sym zero xf _,shear_embed probe (probe.zero zero x).2,
    shear_miss sym zero ef _,shear_embed probe (probe.zero zero x).2⟩

theorem shear_off (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (fo : Same Q e f o) (ff : Q f f) : ¬ ∀ t, Contact.A Q e t := by
  intro all
  exact zero f (((frame_directional sym).mpr fo f (all f)).mp ff)

theorem shear_column (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (probe : ProbeSum Q U) (fr : U f e r) :
    ContactColumn Q e f f r ∧ Q r e ∧ Q r f := by
  have ne : ¬ Origin Q e := fun h => h e loop
  have nf : ¬ Origin Q f := fun h => h f ff
  have re := probe.compatible ne fo (fun _ _ => Iff.rfl) fr (probe.zero zero e).1
  have rf := probe.compatible nf (fun _ _ => Iff.rfl) ef fr (probe.zero zero f).2
  have off := shear_off sym zero fo ff
  exact ⟨⟨e,r,o,shear_hit sym loop whole zero off ff e,shear_embed probe fr,
    shear_miss sym zero ef r,shear_embed probe (probe.zero zero r).2⟩,
    (re e (.inl rfl)).mpr loop,(rf f (.inl rfl)).mpr ff⟩

theorem shear_same (a : ContactProduct Q x y p z) (b : ContactProduct Q x y p t) :
    Contact.Row Q z t := fun k => (a k).trans (b k).symm

theorem shear_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (xy : Q x y) (a : ContactProduct Q x y p z) : Contact.Row Q z p :=
  shear_same a (shear_hit sym loop whole zero off xy _)

theorem shear_zero (sym : ∀ x y, Q x y → Q y x)
    (neutral : Origin Q a) (s : IntrinsicSum Q a z b) : Contact.Row Q z b := by
  obtain ⟨_,probe,h⟩ := s
  have read (k : X) (nk : ¬ Origin Q k) : Q z k ↔ Q b k :=
    probe.compatible nk (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (probe.zero neutral z).1 h k (.inl rfl)
  exact fun k => ⟨fun p => (read k (fun q => q z (sym _ _ p))).mp p,
    fun p => (read k (fun q => q b (sym _ _ p))).mpr p⟩

#print axioms shear_embed
#print axioms shear_still
#print axioms shear_off
#print axioms shear_column
#print axioms shear_same
#print axioms shear_unit
#print axioms shear_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
