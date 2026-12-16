import NativeRechartLaw

/-! Row charts compose by addition of their offsets. The argument uses
only comparison of rows, so it applies before contact calibration. -/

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
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


variable (p : Spine Q e f o)
include p

theorem chart_compose (r : RowChart Q e f o x y u) (s : IntrinsicSum Q y v w) (t : X) :
    RowChart Q e f o u v t ↔ RowChart Q e f o x w t := by
  have g := sum_laws p
  have step {a b c : X} (l : IntrinsicSum Q v a b) (m : IntrinsicSum Q w a c) :
      Q x c ↔ Q u b := by
    obtain ⟨d,n⟩ := g.reversible.total y b
    have eq := g.assoc s l m n x
    have hit : Q x c ↔ Q x d :=
      ⟨fun h => p.symmetric (eq.mp (p.symmetric h)),fun h => p.symmetric (eq.mpr (p.symmetric h))⟩
    exact hit.trans ((row_test p).mp r _ _ n)
  constructor
  · intro h
    apply (row_test p).mpr
    intro a c m
    obtain ⟨_,l⟩ := g.reversible.total v a
    exact (step l m).trans ((row_test p).mp h _ _ l)
  intro h
  apply (row_test p).mpr
  intro a b l
  obtain ⟨_,m⟩ := g.reversible.total w a
  exact (step l m).symm.trans ((row_test p).mp h _ _ m)

theorem chart_identity (x u : X) : RowChart Q e f o x o u ↔ SameRow Q x u := by
  have g := sum_laws p
  constructor
  · exact fun r a => (row_test p).mp r a a (g.reversible.zero p.origin a).1
  intro r
  apply (row_test p).mpr
  intro a b h
  have eq := g.single h (g.reversible.zero p.origin a).1 x
  exact Iff.trans
    ⟨fun k => p.symmetric (eq.mp (p.symmetric k)),fun k => p.symmetric (eq.mpr (p.symmetric k))⟩
    (r a)

theorem chart_undo (r : RowChart Q e f o x y u) (s : IntrinsicSum Q y v o) :
    RowChart Q e f o u v x :=
  (chart_compose p r s x).mpr ((chart_identity p x x).mpr (fun _ => Iff.rfl))

#print axioms chart_compose
#print axioms chart_identity
#print axioms chart_undo
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
