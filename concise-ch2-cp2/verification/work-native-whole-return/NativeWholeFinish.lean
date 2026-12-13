import NativeWholeScan
import NativeWholeReturn

/-! A complete set of observations using all label motions has the same unique return, even before commutativity. -/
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
variable {G F H : (X → X → Prop) → Prop}

theorem surveyed_pair (p : Spine Q e f o) (a : Anchor Q e) (eq : Equivalent Q (KernelEdges K))
    (k : PreservesProbes Q K) (w : Surveyed Q K A e o t u) :
    ∃ x y v, Normal Q x ∧ Normal Q y ∧ Same Q x o y ∧ A o x t v ∧ A x y v u := by
  obtain ⟨_,_,run,still⟩ := w
  rcases run.classify p a eq with ⟨_,_,rfl⟩ | ⟨n,_,rfl⟩ | ⟨_,_,l,n,r,b,c,_⟩
  · obtain ⟨_,_,_,d,_,m,h⟩ := quiet_motion p k p.unit
    exact (h (still _ d _ _ m)).elim
  · obtain ⟨_,_,_,d,s,m,h⟩ := quiet_motion p k (normal_live p n)
    exact (h (still _ ⟨d,s⟩ _ _ m)).elim
  exact ⟨_,_,_,l,n,r,b,c⟩

theorem survey_pair (p : Spine Q e f o) (k : PreservesProbes Q K)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (rx : LabelOrbit K e x) (ry : LabelOrbit K e y)
    (r : Same Q x o y) (l : A o x t v) (b : A x y v u) : Surveyed Q K A e o t u := by
  obtain ⟨D,_,d,m,n⟩ := full_reversal p x
  have g : Transport K D := ⟨d.1,d.2.1,fun a b => k _ _ _ _ (d.2.2 a b)⟩
  have first : Scan Q K A e o t (Remain Q (Transport K) x) x v :=
    Scan.start.take rx ⟨_,_,g,m,n⟩ l
  obtain ⟨_,_,s,h,j,w⟩ := quiet_reversal p k nx ny r
  exact ⟨_,_,first.take ry ⟨_,_,⟨s,h⟩,j,w⟩ b,
    fun _ ⟨⟨_,c⟩,f⟩ _ _ q => quiet_pair p nx ny r c f q⟩

def TableReturnTo (Q : X → X → Prop) (K : X → X → X → Prop) (e f o t : X) :=
  ∃ u, Surveyed Q K (BackProjection Q e f o) e o t u ∧ SameRow Q u e

theorem table_return_iff (p : Spine Q e f o) (a : Anchor Q e) (eq : Equivalent Q (KernelEdges K))
    (k : PreservesProbes Q K) : TableReturnTo Q K e f o t ↔ Exhaustion Q e f o t := by
  constructor
  · rintro ⟨u,w,l⟩
    obtain ⟨x,y,v,nx,ny,r,b,c⟩ := surveyed_pair p a eq k w
    obtain ⟨_,_,_,_,_,_,_,_,ru,_⟩ := id c
    have same : u=e := p.axis_unique ru (.inl rfl) (fun z _ => l z)
    exact (full_walk_iff p (fun _ b => normal_live p b)).mpr ⟨x,y,v,nx,ny,r,b,same ▸ c⟩
  intro g
  obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨v,w,l,m,b⟩ := (exhaustion_factors p a two).mp g
  obtain ⟨ne,nf,r⟩ := normal_axes p a
  obtain ⟨D,d,ef,_⟩ := probe_exchange p
  obtain ⟨M,j,ee⟩ := probe_reflexive Q e
  have lift {L} (s : ProbeSymmetry Q L) : Transport K L :=
    ⟨s.1,s.2.1,fun x y => k _ _ _ _ (s.2.2 x y)⟩
  exact ⟨e,survey_pair p k p.unit (normal_live p nf) ⟨_,lift j,ee⟩ ⟨_,lift d,ef⟩ r
    ((start_projection p a two ne).mpr l)
    ((normal_projection p a two ne nf r).mpr ⟨w,m,b⟩),fun _ => Iff.rfl⟩

#print axioms surveyed_pair
#print axioms survey_pair
#print axioms TableReturnTo
#print axioms table_return_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
