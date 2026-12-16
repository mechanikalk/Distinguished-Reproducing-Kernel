import TransportChain

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- Reversing the point and the translation at once preserves every
    returned displacement. The comparison includes singular inputs. -/
theorem tr_reverse (w : rw_marked Q e o f M D P) (ba : IntrinsicSum Q b a o)
    (xt : IntrinsicSum Q x t o) : tf_return Q b x v d ↔ tf_return Q a t v d := by
  have signs : ∃ y z, td_sign Q e o y b ∧ td_sign Q e o z a ∧ IntrinsicSum Q y z o := by
    rcases rt_decide w with h|h
    · exact ⟨b,a,.inl ⟨h,am_refl⟩,.inl ⟨h,am_refl⟩,ba⟩
    exact ⟨a,b,.inr ⟨h,an_swap w ba⟩,.inr ⟨h,ba⟩,an_swap w ba⟩
  obtain ⟨y,z,yb,za,yz⟩ := signs
  have g := an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  have ny := (an_left w en).mpr yz
  have nn := an_self w en
  obtain ⟨s,xy,_⟩ := ap_total w x y
  obtain ⟨r,sr,rs⟩ := g.inverse s
  have xz := ah_right w xy nn ny ((an_right w en xy.1).mpr sr)
  have tz := ap_linear w xz ((an_left w en).mpr xt) ((an_left w en).mpr rs)
  obtain ⟨q,es⟩ := g.reversible.total e s
  obtain ⟨u,i,p,vy,ix,vp⟩ := rmv_total w x y v
  obtain ⟨j,ij,_⟩ := g.inverse i
  have lin := (an_right w en vy.1).mpr ij
  have vz := ah_right w vy nn ny lin
  have jt := am_compose w lin ((an_left w en).mpr (an_swap w xt)) ix
  have m : rmv Q e o x y v u := ⟨i,p,vy,ix,vp⟩
  have l : rmv Q e o t z v u := ⟨j,p,vz,jt,vp⟩
  exact (tf_normal w yb xy es m).trans (tf_normal w za tz es l).symm

/-- The scalar half of the unit acts on arbitrary points. -/
theorem tr_half (w : rw_marked Q e o f M D P) (x : X) :
    ∃ y, IntrinsicSum Q y y x := by
  obtain ⟨a,ra,aa⟩ := ri_half w am_unit
  obtain ⟨y,ax,_⟩ := am_total w ra x
  exact ⟨y,ad_right w (an_group w) aa ax ax am_one_left⟩

#print axioms tr_reverse
#print axioms tr_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
