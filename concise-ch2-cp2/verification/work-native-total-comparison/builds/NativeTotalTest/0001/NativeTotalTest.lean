import NativeTotalForward
import NativeTotalFix

/-! Every earlier solution supplies a trial and every transverse trial in it is admissible, even when its second mark differs. -/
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

theorem datum_axis_orbit (d : Datum K e f o) : AxisOrbit K e o := by
  have p := (links_tests d).1.geometry.spine
  refine ⟨fun _ a => (total_orbit d p.unit).mp a,?_⟩
  intro x y a b
  have r := (p.aligned_axis x).mp (Partner.aligned a)
  exact (p.pencil r (Partner.live a p.unit) y).mpr ((p.aligned_axis y).mp (Partner.aligned b))

theorem datum_trial (d : Datum K e f o) : Trial K e f o := by
  refine ⟨(datum_input d).near.unit_row,(links_tests d).1.geometry.spine.origin,datum_axis_orbit d,?_,?_⟩
  · intro x
    obtain ⟨_,y,t,_,xy,r,_⟩ := datum_moves d x
    exact ⟨y,⟨_,t,xy⟩,_,((datum_links d).radial e y).mpr r,fun _ => Iff.rfl⟩
  obtain ⟨D,t,a,b,h⟩ := total_exchange d
  exact ⟨D,t,a,b,fun i j x y n u v r => h i j x y n u v (Partner.aligned r)⟩

theorem datum_transverse (d : Datum K e f o) : Transverse K e f := by
  have p := (links_tests d).1.geometry.spine
  intro a v h
  exact p.origin a ((p.high a ((p.aligned_axis a).mp (Partner.aligned v))).mpr h)

theorem Trial.marks (w : Trial K a b c) (d : Datum K e f o) : c=o ∧ a=e := by
  have p := (links_tests d).1.geometry.spine
  obtain rfl := p.pin w.2.1
  exact ⟨rfl,datum_functional d _ e a e (w.1 e) ((datum_input d).near.unit_row e)⟩

theorem Trial.reframe (w : Trial K e f o) (s : Transverse K e f) (d : Datum K e i o) :
    Spine (Links K) e f o := by
  have p := (links_tests d).1.geometry.spine
  obtain ⟨D,t,ef,fe,_⟩ := w.2.2.2.2
  have b := Transport.links t
  have n : ¬ Origin (Links K) f := fun h => p.unit ((b.origin ef).mpr h)
  have high : Same (Links K) e o f := by
    intro a ra
    refine ⟨fun h => (p.origin _ h).elim,fun h => ?_⟩
    rcases w.2.2.1.1 a ⟨_,ra,fun _ => Iff.rfl⟩ with eq|m
    · exact (p.origin _ (eq ▸ p.symmetric h)).elim
    exact (s _ m h).elim
  have lo := b.same ef (p.bridge_pin b) fe high
  have cross : ¬ Aligned (Links K) f e :=
    fun k => p.own_probe p.unit ((p.aligned_probe n p.unit k _ _).mp lo)
  have joint (x y : X) (l : Same (Links K) e x y) (r : Same (Links K) f x y) :=
    p.separates n p.unit cross r l
  have sums := sum_laws p
  have m := natural_shift sums n lo
  have me := (sums.reversible.zero p.origin e).2
  exact (w.site p.unit p.thin joint m me (joint_address p (datum_trial d))).spine m me p.unit

theorem Trial.datum (w : Trial K e f o) (s : Transverse K e f) (d : Datum K a b c) :
    Datum K e f o := by
  obtain ⟨rfl,rfl⟩ := w.marks d
  have g := links_tests d
  have t : DualTests (Links K) e f o :=
    ⟨plane_tests (spine_geometry (w.reframe s d) g.1.geometry.anchor),g.2⟩
  have v := (renew_unique t d (datum_links d)).2
  have j := survey_change (renew_output t).1 (L:=K) (fun x y z => (v x y z).symm)
  exact j.near.datum ((renew_fixed j).mp v)

#print axioms datum_axis_orbit
#print axioms datum_trial
#print axioms datum_transverse
#print axioms Trial.marks
#print axioms Trial.reframe
#print axioms Trial.datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
