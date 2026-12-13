import NativeCompleteEdges
import NativeCompleteFrame
import NativeCompleteStop

/-! The input relates an orbit diagonal to the constant row by one exhaustive walk. Its length and the output label are free. -/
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

def OrbitReturn (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  ∃ x t u, LabelOrbit K e x ∧ K x x t ∧
    FullWalk Q (LabelOrbit K e) (BackProjection Q e f o) o t u ∧ ConstantRow K o u

theorem NearTest.on_orbit (g : NearTest Q K e f o) (m : LabelOrbit K e x) :
    Normal Q x := by
  obtain ⟨_,d,l⟩ := m
  have b : Bridge Q Q _ := ⟨d.1,d.2.1,fun {j k v w} r s =>
    (g.edges j k).trans ((d.bridge.edge r s).trans (g.edges v w).symm)⟩
  exact normal_image b l (normal_axes g.spine g.anchor).1

theorem NearRun.orbit_value (g : NearTest Q K e f o) (r : NearRun Q K e f o M h t)
    (m : LabelOrbit K e x) (z : X) : K x x z ↔ z=t := by
  obtain ⟨_,d,l⟩ := m
  exact (d.2.2 l l z).symm.trans (r.diagonal g z)

theorem NearRun.exhausts (g : NearTest Q K e f o) (r : NearRun Q K e f o M h t)
    (w : OrbitReturn Q K e f o) : Exhaustion Q e f o t := by
  obtain ⟨x,b,u,dx,xx,path,row⟩ := w
  obtain rfl := (r.orbit_value g dx b).mp xx
  obtain rfl := (r.origin g u).mp row
  exact path.restrict (fun _ l => g.on_orbit l)

theorem NearRun.step_count (g : NearTest Q K e f o) (r : NearRun Q K e f o M h t)
    (w : OrbitReturn Q K e f o) (j : X) :
    StripPower Q e f h j t ↔ StripSum Q e f h e j :=
  exhaustion_width g.spine g.anchor g.abelian
    (shifted_increment g.spine (slide_relation r.1) r.2.1 (.inl rfl) r.2.2.1)
    (r.exhausts g w) j

theorem NearRun.admissible (g : NearTest Q K e f o) (r : NearRun Q K e f o M h t)
    (w : OrbitReturn Q K e f o) : AdmissibleEnd Q e f o h t :=
  ⟨(exhaustion_iff g.spine g.anchor g.abelian t).mp (r.exhausts g w),r.positive g⟩

theorem NearTest.labels (g : NearTest Q K e f o) (w : OrbitReturn Q K e f o) :
    Agree K (Dual Q e true) := by
  obtain ⟨_,_,_,r⟩ := g.2.2.2
  have stop := r.admissible g w
  have row := r.origin g
  obtain ⟨m,me,mh,_,rule⟩ := r
  refine (column_exact g.spine).mp ⟨g.2.2.1,fun x rx z => ?_⟩
  obtain ⟨_,mx⟩ := m.total x
  exact (observed_at row x z).symm.trans ((rule x _ rx mx z).trans
    ((track_value g.tests m me mh stop rx mx z).trans (column_value g.spine rx z)))

theorem NearTest.datum (g : NearTest Q K e f o) (w : OrbitReturn Q K e f o) :
    Datum K e f o :=
  dual_tests_datum.mpr ⟨move_tests g.tests g.edges,fun x y z =>
    (g.labels w x y z).trans (g.edges.dual e true x y z)⟩

#print axioms OrbitReturn
#print axioms NearTest.on_orbit
#print axioms NearRun.orbit_value
#print axioms NearRun.exhausts
#print axioms NearRun.step_count
#print axioms NearRun.admissible
#print axioms NearTest.labels
#print axioms NearTest.datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
