import NativeStateSymmetryTurn
import NativeStateSymmetryCommute

/-! Locate all possible units by a contact with the intrinsic half-turn and separation of the candidate axis. The original direction need not be normalized. -/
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

theorem contact_direction (p : Spine Q e f o) (h : ContactUnit Q a) :
    ∃ b c, Spine Q b c o ∧ Anchor Q b ∧ Radial Q e b := by
  obtain ⟨_,b,d,v,r⟩ := p.orbits.transitive a
  have t := axial_normal p r (normal_image d v ((contact_iff p).mp h))
  have n : ¬ Origin Q b := by
    obtain ⟨_,_,_,_,_,u⟩ := id t
    exact fun z => z _ (p.symmetric u)
  obtain ⟨c,s⟩ := remark_spine p r n
  exact ⟨b,c,s,t,r⟩

theorem all_contacts (p : Spine Q e f o) (h : ContactUnit Q a) :
    Reaches Q a b ↔ ContactUnit Q b := by
  have u := (contact_iff p).mp h
  constructor
  · rintro ⟨_,d,m⟩
    exact (contact_iff p).mpr (normal_image d m u)
  intro v
  obtain ⟨w,_,s,h₁,_⟩ := contact_direction p h
  have move {x : X} (k : ContactUnit Q x) : Reaches Q w x := by
    obtain ⟨_,_,d,t,y⟩ := p.orbits.transitive x
    have g := axial_normal p y (normal_image d t ((contact_iff p).mp k))
    obtain ⟨_,l,m⟩ := contact_bridge s h₁ g
    exact ⟨_,compose_bridge l d.flip,_,m,t⟩
  obtain ⟨_,l,m⟩ := move h
  obtain ⟨_,j,k⟩ := move v
  exact ⟨_,compose_bridge l.flip j,_,m,k⟩

theorem contact_exists (p : Spine Q e f o) :
    (∃ a, Pointed Q a) ↔ Commute Q ∧ ∃ b, ContactUnit Q b := by
  constructor
  · rintro ⟨a,f',o',t⟩
    obtain ⟨u,c⟩ := (commute_presents t.realizes.spine).mp t
    obtain ⟨_,_,z,_,l,s⟩ := u
    exact ⟨c,a,(contact_iff p).mpr ⟨_,_,z,l,s⟩⟩
  · rintro ⟨c,_,h⟩
    obtain ⟨_,_,s,k,_⟩ := contact_direction p h
    exact ⟨_,_,_,(commute_presents s).mpr ⟨k,c⟩⟩

theorem mark_iff (p : Spine Q e f o) :
    Pointed Q a ↔ Commute Q ∧ ContactUnit Q a ∧ DistinctAxis Q a := by
  constructor
  · intro h
    obtain ⟨c,_⟩ := (contact_exists p).mp ⟨_,h⟩
    obtain ⟨n,r⟩ := (unit_classification h).mp h
    exact ⟨c,(contact_iff p).mpr n,r⟩
  · rintro ⟨c,t,r⟩
    obtain ⟨_,h⟩ := (contact_exists p).mpr ⟨c,_,t⟩
    exact (unit_classification h).mpr ⟨(contact_iff p).mp t,r⟩

#print axioms contact_direction
#print axioms all_contacts
#print axioms contact_exists
#print axioms mark_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
