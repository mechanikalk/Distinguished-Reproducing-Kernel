import NativePencilRead

/-! Compare the graphs read from an unmarked measurement with the shear constructions on the original incidence. -/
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

def DrawMark (L : X → X → X → Prop) (x : X) :=
  ∀ R : X → Prop, (∀ b, TableCentre L b → R b) →
    (∀ j a k, R j → TableOne L a → DrawRead L DrawAdd j a k → R k) → R x

structure MatchesDrawings (Q : X → X → Prop) (e f o : X) (L : X → X → X → Prop) : Prop where
  axis : ∀ x, DrawValues L x ↔ Radial Q e x
  mark : ∀ x, DrawMark L x ↔ Mark Q e x
  add : Agree (DrawRead L DrawAdd) (StripSum Q e f)
  sub : Agree (DrawRead L DrawSubtract) (StripDifference Q e f)
  mul : Agree (DrawRead L DrawMultiply) (StripProduct Q e f)
  power : Agree (DrawRead L DrawIterate) (StripPower Q e f)
  both : Agree (DrawRead L DrawBoth) (StripBoth Q e f)
  either : Agree (DrawRead L DrawEither) (StripEither Q e f)
  inverse : ∀ x y, DrawReciprocal L x y ↔ StripInverse Q e f x y

theorem draw_axis (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) (x : X) :
    DrawValues L x ↔ Radial Q e x := by
  have g := pencil_detect d v
  have eq : Radial (Detected L) e x ↔ Radial Q e x :=
    or_congr Iff.rfl (not_congr (exists_congr fun z => and_congr (g.contact e z) (g.contact x z)))
  constructor
  · rintro ⟨a,h,k⟩
    obtain rfl := (g.unit a).mp h
    exact eq.mp k
  exact fun r => ⟨e,(g.unit e).mpr rfl,eq.mpr r⟩

theorem draw_mark (d : DualTests Q e f o) (v : PencilMeasure Q e f o L)
    (add : Agree (DrawRead L DrawAdd) (StripSum Q e f)) (x : X) :
    DrawMark L x ↔ Mark Q e x := by
  have p := d.1.geometry.spine
  have g := pencil_detect d v
  have ar := (measured_iff.mpr d).arithmetic
  have eq (j k : X) := (add j e k).trans ((ar.plus j e k).trans
    (p.incidence.projective_plus p.moves j e k).symm)
  constructor
  · intro h R init step
    refine h R (fun b k => init b (((g.zero b).mp k).symm ▸ p.origin)) ?_
    intro j a k prev m t
    exact step j k prev ((eq j k).mp (((g.unit a).mp m) ▸ t))
  intro h R init step
  exact h R (fun b k => init b ((g.zero b).mpr (p.pin k)))
    (fun j k prev s => step j e k prev ((g.unit e).mpr rfl) ((eq j k).mpr s))

theorem matches_drawings (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) :
    MatchesDrawings Q e f o L := by
  have p := pencil_reading d v
  have g := (projection_decoder d ((pencil_measure d.1.geometry.spine).mp v)).1
  have add : Agree (DrawRead L DrawAdd) (StripSum Q e f) :=
    fun x y z => (draw_read d v (drawn_add p) x y z).trans (g.plus x y z)
  exact ⟨draw_axis d v,draw_mark d v add,add,
    fun x y z => (draw_read d v (drawn_subtract p) x y z).trans (g.minus x y z),
    fun x y z => (draw_read d v (drawn_multiply p) x y z).trans (g.times x y z),
    fun x y z => (draw_read d v (drawn_iterate p) x y z).trans (g.powers x y z),
    fun x y z => (draw_read d v (drawn_both p) x y z).trans (g.both x y z),
    fun x y z => (draw_read d v (drawn_either p) x y z).trans (g.either x y z),
    fun x y => (draw_reciprocal d v x y).trans (g.inverse x y)⟩

#print axioms DrawMark
#print axioms MatchesDrawings
#print axioms draw_axis
#print axioms draw_mark
#print axioms matches_drawings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
