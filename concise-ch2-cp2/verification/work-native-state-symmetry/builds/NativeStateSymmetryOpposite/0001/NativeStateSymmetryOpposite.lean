import NativeStateSymmetryAxial
import NativeStateSymmetryRemark

/-! An actual second pointed solution on the unchanged incidence relation. The two reconstructed constant values differ. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem radial_iff (d : Presents Q e f o) (ra : Radial Q e a) :
    Pointed Q a ↔ Anchor Q a := by
  constructor
  · rintro ⟨_,_,s⟩
    exact s.realizes.anchor
  · intro h
    have p := d.realizes.spine
    have na : ¬ Origin Q a := by
      obtain ⟨_,v,_,_,_,t⟩ := id h
      exact fun z => z _ (p.symmetric t)
    obtain ⟨b,s⟩ := remark_spine p ra na
    exact ⟨b,o,presentation_iff.mpr ⟨s,h,axial_central p (presentation_iff.mp d).2.2 ra⟩⟩

theorem opposite_unit (d : Presents Q e f o) :
    ∃ a b, Presents Q a b o ∧ a≠e ∧ Q a e ∧ Projective.opposite Q e e a := by
  have p := d.realizes.spine
  obtain ⟨a,r,n,z,h,t,u⟩ := axis_anchor p d.realizes.anchor
  obtain ⟨b,s⟩ := remark_spine p r z
  exact ⟨a,b,presentation_iff.mpr ⟨s,h,axial_central p (presentation_iff.mp d).2.2 r⟩,n,t,u⟩

theorem two_solutions (h : Pointed Q e) :
    ∃ a f b o, a≠e ∧ Q a e ∧ Projective.opposite Q e e a ∧
      RealizesTable Q e f o (RestoreTable Q e) ∧ RealizesTable Q a b o (RestoreTable Q a) ∧
      ¬ Agree (RestoreTable Q e) (RestoreTable Q a) := by
  obtain ⟨f,o,d⟩ := h
  obtain ⟨a,b,v,n,t,u⟩ := opposite_unit d
  have m := d.realizes.reread
  have l := v.realizes.reread
  exact ⟨a,f,b,o,n,t,u,m,l,fun k => n ((m.unit l).mp k).symm⟩

theorem two_fixed (d : Datum K e f o) :
    ∃ L a b, a≠e ∧ Datum L a b o ∧ Equivalent (KernelEdges K) (KernelEdges L) ∧
      Generates K e f o ∧ Generates L a b o ∧ ¬ Agree K L := by
  have k := datum_table d
  obtain ⟨a,b,v,n,_⟩ := opposite_unit k.presents
  have t := v.realizes
  exact ⟨_,a,b,n,t.1,t.2,generates_iff.mpr d,generates_iff.mpr t.1,
    fun h => n ((k.unit t).mp h).symm⟩

#print axioms radial_iff
#print axioms opposite_unit
#print axioms two_solutions
#print axioms two_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
