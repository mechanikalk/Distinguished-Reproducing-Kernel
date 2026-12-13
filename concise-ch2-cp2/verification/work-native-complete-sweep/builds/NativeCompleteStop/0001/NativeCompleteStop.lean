import NativeCompleteCompare
import NativeCompleteSpan

/-! The previous two transfers follow from one rule applied to an exhaustive walk. The rule projects to a chosen row and back. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}

def Exhaustion (Q : X → X → Prop) (e f o t : X) :=
  FullWalk Q (Normal Q) (BackProjection Q e f o) o t e

theorem chosen_pair (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (nx : Normal Q x) (ny : Normal Q y) (perp : Same Q x o y) (t : X) :
    (∃ v, BackProjection Q e f o o x t v ∧ BackProjection Q e f o x y v e) ↔
      TransferStop Q e f o t := by
  have back := back_projection p a c
  constructor
  · rintro ⟨v,b,d⟩
    obtain ⟨s,l,m⟩ := (back _ _ _ _).mp b
    obtain ⟨r,k,n⟩ := (back _ _ _ _).mp d
    exact ⟨s,r,v,(normal_start p a c nx s).mp l,(normal_step p a c nx ny perp r).mp k,m,n⟩
  rintro ⟨s,r,v,l,k,m,n⟩
  exact ⟨v,(back _ _ _ _).mpr ⟨s,(normal_start p a c nx s).mpr l,m⟩,
    (back _ _ _ _).mpr ⟨r,(normal_step p a c nx ny perp r).mpr k,n⟩⟩

theorem exhaustion_iff (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) (t : X) :
    Exhaustion Q e f o t ↔ TransferStop Q e f o t := by
  refine (full_walk_iff p (fun _ b => normal_live p b)).trans ?_
  constructor
  · rintro ⟨_,_,_,nx,ny,r,s,v⟩
    exact (chosen_pair p a c nx ny r t).mp ⟨_,s,v⟩
  intro stop
  obtain ⟨ne,nf,r⟩ := normal_axes p a
  obtain ⟨v,l,k⟩ := (chosen_pair p a c ne nf r t).mpr stop
  exact ⟨_,_,v,ne,nf,r,l,k⟩

theorem exhaustion_unique (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) :
    ∃ t, Exhaustion Q e f o t ∧ ∀ z, Exhaustion Q e f o z → z=t := by
  obtain ⟨t,r,s⟩ := transferStop_exists p a c
  exact ⟨t,(exhaustion_iff p a c t).mpr r,fun z v => s z ((exhaustion_iff p a c z).mp v)⟩

theorem exhaustion_width (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (r : Exhaustion Q e f o t) (j : X) :
    StripPower Q e f h j t ↔ StripSum Q e f h e j := by
  obtain ⟨_,sq⟩ := p.product two.1 two.1
  obtain ⟨_,cu⟩ := p.product (product_axis sq) two.1
  have stop := (end_iff p a c two sq cu).mpr
    ((transferStop_iff p a c two sq cu).mp ((exhaustion_iff p a c _).mp r))
  have ar := shear_arithmetic p a c
  exact (ar.powers _ _ _).trans ((end_width p a c two stop).trans (ar.plus _ _ _).symm)

#print axioms Exhaustion
#print axioms chosen_pair
#print axioms exhaustion_iff
#print axioms exhaustion_unique
#print axioms exhaustion_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
