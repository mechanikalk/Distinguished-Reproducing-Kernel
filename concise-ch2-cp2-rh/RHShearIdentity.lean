import RHShearTest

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


/-- Read a minor having two contact entries and one missed entry.
    The fourth entry can be arbitrary. -/
theorem shear_positive (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (uk : Q u k) (vl : Q v l) (ul : Same Q l u o)
    (h : ContactMinor Q u v k l p z) : Contact.Row Q z p := by
  obtain ⟨r,s,t,b,pr,rs,_,tb,sum⟩ := h
  have bo := shear_same tb (shear_miss sym zero ul _)
  exact am_trans (shear_zero sym (fun i bi => zero i ((bo i).mp bi)) sum)
    (am_trans (shear_unit sym loop whole zero off uk rs) (shear_unit sym loop whole zero off vl pr))

theorem shear_identity (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (probe : ProbeSum Q U) (fr : U f e r) (p : X) : ContactArea Q e f p p := by
  have off := shear_off sym zero fo ff
  obtain ⟨col,re,rf⟩ := shear_column sym loop whole zero ef fo ff probe fr
  have start (a : X) : ContactMinor Q e f e f a a :=
    ⟨a,a,o,o,shear_hit sym loop whole zero off ff a,shear_hit sym loop whole zero off loop a,
      shear_miss sym zero fo a,shear_blank zero e f,shear_embed probe (probe.zero zero a).1⟩
  have stop : ContactMinor Q e r e f p p :=
    ⟨p,p,p,o,shear_hit sym loop whole zero off rf p,shear_hit sym loop whole zero off loop p,
      shear_hit sym loop whole zero off re p,shear_miss sym zero ef p,
      shear_embed probe (probe.zero zero p).1⟩
  exact ⟨e,f,e,f,e,r,e,e,shear_still sym zero ef probe ef,col,start e,⟨e,loop⟩,p,start p,stop⟩

/-- The universal implication can use the probe in its own
    arbitrary column. The reverse implication then gives a witnessed
    comparison, including an actual probe even without an initial sum. -/
theorem shear_available (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) :
    ContactArea Q e f e e ∧ ∃ U, ProbeSum Q U := by
  have id : ContactArea Q e f e e := by
    apply (law e).mpr
    intro u v k l i j ui vj
    have src := ui
    obtain ⟨_,_,_,_,⟨U,probe,_⟩,_⟩ := src
    obtain ⟨r,fr⟩ := probe.total f e
    exact (law e).mp (shear_identity sym loop whole zero ef fo ff probe fr e)
      u v k l i j ui vj
  refine ⟨id,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,⟨U,probe,_⟩,_⟩,_⟩ := id
  exact ⟨U,probe⟩

theorem shear_only (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (hit : ContactArea Q e f e z) : Contact.Row Q z e := by
  obtain ⟨_,U,probe⟩ := shear_available sym loop whole zero ef fo ff law
  obtain ⟨r,fr⟩ := probe.total f e
  obtain ⟨col,_,rf⟩ := shear_column sym loop whole zero ef fo ff probe fr
  obtain ⟨_,zt,et⟩ := (law z).mp hit e f e f e r (shear_still sym zero ef probe ef) col
  have off := shear_off sym zero fo ff
  exact am_trans (am_rev (shear_positive sym loop whole zero off loop ff ef zt))
    (shear_positive sym loop whole zero off loop rf ef et)

#print axioms shear_positive
#print axioms shear_identity
#print axioms shear_available
#print axioms shear_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
