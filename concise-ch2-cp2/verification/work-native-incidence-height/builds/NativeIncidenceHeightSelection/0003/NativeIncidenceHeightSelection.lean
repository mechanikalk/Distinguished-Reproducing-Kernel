import NativeIncidenceHeightBounds
import NativeIncidenceHeightRecover

/-! Under the orbit conditions the two height restrictions together are equivalent to the original full return. The projected table satisfies them both. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

open NativeIncidenceDiagram (Box)

theorem OrbitSource.height_dual (s : OrbitSource K e f o) :
    Agree (HeightTable K) (Dual (Links K) e true) := by
  have p := s.site.2.2
  have factor := joint_form p s.site.1
  have mul := p.incidence.projective_times p.moves
  intro x y z
  apply (s.height_at _ _ _).trans
  constructor
  · rintro ⟨b,v,m⟩
    have form := (factor x y b).mp v
    obtain ⟨_,_,rb,_⟩ := (s.height_factor _ _ _).mpr v
    obtain ⟨_,i,j⟩ := (s.product_at_height rb).mp m
    exact ⟨_,form,_,(mul _ _ _).mpr i,(mul _ _ _).mpr j⟩
  rintro ⟨b,h,c⟩
  obtain ⟨_,i,j⟩ := (show Cube (Links K) e b z from c)
  exact ⟨_,(factor _ _ _).mpr h,(s.product_at_height i.1).mpr ⟨_,(mul _ _ _).mp i,(mul _ _ _).mp j⟩⟩

theorem OrbitSource.height_orbit (s : OrbitSource K e f o) :
    Agree (HeightTable K) (OrbitTable K) :=
  fun x y z => (s.height_dual x y z).trans (s.table x y z).symm

theorem OrbitSource.height_iff (s : OrbitSource K e f o) :
    Agree K (HeightTable K) ↔ ReturnsAt K e f o :=
  Iff.trans ⟨fun h x y z => (h x y z).trans (s.height_orbit x y z),
    fun h x y z => (h x y z).trans (s.height_orbit x y z).symm⟩ s.fixed_iff

theorem OrbitSource.bounds_iff (s : OrbitSource K e f o) :
    WithinHeight K ∧ FillsHeight K ↔ ReturnsAt K e f o :=
  s.joint_height.symm.trans s.height_iff

theorem OrbitSource.height_output (s : OrbitSource K e f o) :
    ReturnsAt (HeightTable K) e f o := by
  have g := move_tests s.diagonal.tests s.height_edges
  exact datum_returns_at (dual_tests_datum.mpr ⟨g,fun x y z =>
    (s.height_dual x y z).trans (s.height_edges.dual e true x y z)⟩)

theorem OrbitSource.height_repeat (s : OrbitSource K e f o) :
    Agree (HeightTable (HeightTable K)) (HeightTable K) :=
  fun x y z => ((s.height_output.source.height_iff.mpr s.height_output) x y z).symm

theorem OrbitSource.height_unique (s : OrbitSource K e f o) (t : OrbitSource L e i k)
    (a : Equivalent (Links K) (Links L)) (r : WithinHeight L) (l : FillsHeight L) :
    Agree L (HeightTable K) :=
  fun x y z => (exact_graph (t.bounds_iff.mp ⟨r,l⟩) a x y z).trans (s.height_dual x y z).symm

theorem joint_height_iff :
    (ProbeFrame K e f o ∧ DistinctAxis (Links K) e ∧ ¬ Box (Links K) ∧
      PathEquation K e f o (K e e) ∧ WithinHeight K ∧ FillsHeight K) ↔ ReturnsAt K e f o := by
  constructor
  · rintro ⟨p,d,n,g,l,r⟩
    exact (p.source_of_no_box g d n).bounds_iff.mp ⟨l,r⟩
  intro w
  have s := w.source
  have p := s.site.2.2
  exact ⟨s.1,fun a b => p.axis a b,incidence_rectangle p,s.self_read,s.bounds_iff.mpr w⟩

theorem height_equation_iff : ReturnsAt K e f o ↔
    ProbeFrame K e f o ∧ DistinctAxis (Links K) e ∧ ¬ Box (Links K) ∧ PathEquation K e f o (HeightTable K e e) := by
  constructor
  · intro w
    obtain ⟨p,d,n,_⟩ := joint_height_iff.mpr w
    exact ⟨p,d,n,w.source.height_feedback.mpr (w.source.height_iff.mpr w)⟩
  rintro ⟨p,d,n,g⟩
  have s := p.source_of_no_box g d n
  exact s.height_iff.mp (s.height_feedback.mp g)

theorem whole_joint_height :
    WholeComparison K ↔ (∃ e f o, OrbitSource K e f o) ∧ WithinHeight K ∧ FillsHeight K := by
  constructor
  · intro w
    obtain ⟨e,f,o,r⟩ := comparison_one.mp w
    exact ⟨⟨e,f,o,r.source⟩,r.source.bounds_iff.mpr r⟩
  rintro ⟨⟨e,f,o,s⟩,bounds⟩
  exact comparison_one.mpr ⟨e,f,o,s.bounds_iff.mp bounds⟩

#print axioms OrbitSource.height_dual
#print axioms OrbitSource.height_orbit
#print axioms OrbitSource.height_iff
#print axioms OrbitSource.bounds_iff
#print axioms OrbitSource.height_output
#print axioms OrbitSource.height_repeat
#print axioms OrbitSource.height_unique
#print axioms joint_height_iff
#print axioms height_equation_iff
#print axioms whole_joint_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
