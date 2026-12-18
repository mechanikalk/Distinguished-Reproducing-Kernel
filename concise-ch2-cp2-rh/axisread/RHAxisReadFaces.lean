import RHAxisReadSelection


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Diagonal normalization retains these same ternary graphs,
    even when more than one point names the same row. -/
theorem axisread_normalize (s : rax_solution Q e K L) :
    PathLevel Q e e e ∧ rax_solution (PathLevel Q e) e K L := by
  obtain ⟨o,f,M,D,P,w,left,right⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨loop,side,_⟩ := incidence_level w
  refine ⟨loop,rax_solution_iff.mpr (au_criterion.mpr ?_)⟩
  rcases side with d|d
  · exact au_transfer d ⟨o,f,M,D,P,w,left,right⟩
  exact au_transfer d (hs_flip_fixed w left right)

/-- A change of unit may change scalar names. Its two contact
    tables still give the same choices of starting relation. -/
theorem axisread_change (s : rax_solution Q e K L)
    (side : Equivalent R (Links K) ∨ Equivalent R (Links L)) :
    ∀ i U V, rax_solution Q i U V ↔ rax_solution R i U V := by
  have r := (hs_input_faces s).mpr side
  have go {A B : X → X → Prop} {i : X} {U V : X → X → X → Prop}
      (a : rax_solution A e K L) (b : rax_solution B e K L) (t : rax_solution A i U V) :
      rax_solution B i U V := by
    obtain ⟨l,p⟩ := act_same_links a t
    apply (hs_input_faces t).mpr
    rcases (hs_input_faces a).mp b with h|h
    · exact .inl (fun x y => (h x y).trans (l x y))
    exact .inr (fun x y => (h x y).trans (p x y))
  exact fun _ _ _ => ⟨go s r,go r s⟩

/-- Every admissible unit in either presentation recovers the
    given contact relation. The ordered graphs also agree, always
    comparing them at that same unit. -/
theorem axisread_compare (s : rax_solution Q e K L) (ee : Q e e)
    (side : Equivalent R (Links K) ∨ Equivalent R (Links L)) (ii : Q i i) :
    let T := PathLevel R i
    Equivalent Q T ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact R i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner R i x y b) ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact T i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner T i x y b) := by
  obtain ⟨U,V,a⟩ := (act_loop s ee).mpr ii
  have b := (axisread_change s side i U V).mp a
  obtain ⟨loop,c⟩ := axisread_normalize b
  obtain ⟨u,v⟩ := (incidence_equation a).2.2
  obtain ⟨p,q⟩ := (incidence_equation b).2.2
  obtain ⟨r,t⟩ := (incidence_equation c).2.2
  exact ⟨fun x y => (unitrow_readback a ii x y).trans (unitrow_readback c loop x y).symm,
    fun x y z => (u x y z).symm.trans (p x y z),fun x y z => (v x y z).symm.trans (q x y z),
    fun x y z => (u x y z).symm.trans (r x y z),fun x y z => (v x y z).symm.trans (t x y z)⟩

#print axioms axisread_normalize
#print axioms axisread_change
#print axioms axisread_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
