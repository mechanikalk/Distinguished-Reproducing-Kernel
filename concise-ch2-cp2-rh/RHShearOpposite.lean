import RHShearIdentity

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


/-- Interchanging the two probes in the same comparison gives
    the opposite of e. The initial minor alone yields the sum. -/
theorem shear_opposite (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) :
    ∃ n, IntrinsicSum Q e n o ∧ ∃ k, Q n k := by
  obtain ⟨hit,U,probe⟩ := shear_available sym loop whole zero ef fo ff law
  obtain ⟨r,fr⟩ := probe.total f e
  obtain ⟨col,_,_⟩ := shear_column sym loop whole zero ef fo ff probe fr
  obtain ⟨n,⟨a,b,c,d,_,ab,ec,cd,sum⟩,_⟩ := (law e).mp hit e f f e e r
    (shear_still sym zero ef probe ef) col
  have off := shear_off sym zero fo ff
  have de := am_trans (shear_unit sym loop whole zero off loop cd)
    (shear_unit sym loop whole zero off ff ec)
  have bo := shear_same ab (shear_miss sym zero ef a)
  have en := (ir_carry_sum (dc_rows sym) de am_refl bo).mp sum
  refine ⟨n,en,?_⟩
  rcases reading_available sym loop ((raw_whole sym loop).mp whole).1
    (raw_projection sym loop whole n) with ⟨t,_,nt⟩|miss
  · exact ⟨t,nt⟩
  have no : Same Q e n o := fun t et =>
    ⟨fun nt => (miss ⟨t,frame_direction.mpr (rw_align et),nt⟩).elim,fun ot => (zero t ot).elim⟩
  obtain ⟨_,g,h⟩ := en
  have oe := g.compatible (fun z => z e loop) (fun _ _ => Iff.rfl) no h (g.zero zero e).2
  exact (zero e ((oe e (.inl rfl)).mpr loop)).elim

/-- A silent row with a contact would give a zero initial minor
    and an identity final minor at the same input e. -/
theorem shear_kernel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (ue : Same Q e u o) (uf : Same Q f u o) : Origin Q u := by
  intro k uk
  obtain ⟨hit,U,probe⟩ := shear_available sym loop whole zero ef fo ff law
  obtain ⟨r,fr⟩ := probe.total f e
  obtain ⟨col,re,_⟩ := shear_column sym loop whole zero ef fo ff probe fr
  obtain ⟨t,start,stop⟩ := (law e).mp hit f u e k r u col (shear_still sym zero ef probe uf)
  have off := shear_off sym zero fo ff
  have read {x : X} (h : ContactMinor Q x u e k e t) :
      ∃ a b, ContactProduct Q x e a b ∧ Contact.Row Q a e ∧ Contact.Row Q t b := by
    obtain ⟨a,b,c,d,ea,ab,ec,cd,sum⟩ := h
    have co := shear_same ec (shear_miss sym zero ue e)
    have blank : Origin Q c := fun i ci => zero i ((co i).mp ci)
    have dc := shear_same cd (shear_blank blank x k)
    exact ⟨a,b,ab,shear_unit sym loop whole zero off uk ea,
      shear_zero sym (fun i di => blank i ((dc i).mp di)) sum⟩
  obtain ⟨a,b,ab,_,tb⟩ := read start
  obtain ⟨_,_,ij,ie,tj⟩ := read stop
  have toBlank := am_trans tb (shear_same ab (shear_miss sym zero fo a))
  have toUnit := am_trans tj (am_trans (shear_unit sym loop whole zero off re ij) ie)
  exact zero e ((toBlank e).mp ((toUnit e).mpr loop))

#print axioms shear_opposite
#print axioms shear_kernel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
