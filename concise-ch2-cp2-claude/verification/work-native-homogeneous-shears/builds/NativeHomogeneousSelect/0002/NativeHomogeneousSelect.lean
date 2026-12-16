import NativeHomogeneousWidth
import NativeHomogeneousReturn

/-! The unrestricted construction and the homogeneous frame agree. In particular the stopping condition has a witness and no alternative width. -/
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

variable {M N D : X → X → Prop}

variable {h : X}

def MeasuredPlane (Q : X → X → Prop) (e f o : X) :=
  LoosePlane Q e f o ∧ GeometricReturn Q e f o

def MeasuresBack (K : X → X → X → Prop) (e f o : X) :=
  ∀ x, Radial (KernelEdges K) e x → ∀ z,
    OriginReading K o x z ↔ GeometricOutput (KernelEdges K) e f o x z

def MeasuredTable (K : X → X → X → Prop) (e f o : X) :=
  LoosePlane (KernelEdges K) e f o ∧ Local K ∧ MeasuresBack K e f o

theorem shifted_increment (p : Spine Q e f o) (m : AlongPencil Q f M)
    (me : M o e) (rx : Radial Q e x) (mx : M x b) : Plus Q e f e x b := by
  have rb := (p.low b).mpr (link ((p.low x).mp rx) (m.stays mx))
  exact (p.incidence.projective_plus p.moves _ _ _).mp
    ⟨.inl rfl,rx,rb,along_adds p p.upright m me mx⟩

theorem geometric_frame (d : DualTests Q e f o) (rx : Radial Q e x) (z : X) :
    GeometricOutput Q e f o x z ↔ Displaced Q e f o x z := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp d.2
  have test {M b h} (m : AlongPencil Q f M) (me : M o e) (mx : M x b) (mh : M e h) :
      AllEnds Q e f o b h z ↔ FrameRead Q e f o b z := by
    have ex := shifted_increment p m me rx mx
    have two := shifted_increment p m me (.inl rfl) mh
    exact (ends_cube p a c two ex).trans ⟨frame_cube p,frame_sound p c ex.1⟩
  constructor
  · rintro ⟨_,_,_,m,me,mx,mh,r⟩
    exact ⟨_,_,m,me,mx,(test m me mx mh).mp r⟩
  rintro ⟨_,_,m,me,mx,r⟩
  obtain ⟨_,mh⟩ := m.total e
  exact ⟨_,_,_,m,me,mx,mh,(test m me mx mh).mpr r⟩

theorem measured_iff : MeasuredPlane Q e f o ↔ DualTests Q e f o := by
  refine ⟨fun g => geometric_tests g.1 g.2,fun d => ⟨loose_of_plane d.1,?_⟩⟩
  intro x z rx dx dz
  exact tests_raw d x z rx ((geometric_frame d rx o).mp dx)
    ((geometric_frame d (zero_axis d.1.geometry.spine.origin) z).mp dz)

theorem MeasuredTable.incidence (h : MeasuredTable K e f o) :
    MeasuredPlane (KernelEdges K) e f o := by
  refine ⟨h.1,?_⟩
  intro x z rx dx dz
  have row := (observed_origin h.2.1 h.1.1).mp ((h.2.2 o (zero_axis h.1.1) z).mpr dz)
  obtain ⟨⟨v,k⟩,t⟩ := (h.2.2 x rx o).mpr dx
  exact ⟨o,v,t z row,k⟩

theorem measured_frame : MeasuredTable K e f o ↔ HomogeneousTest K e f o := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,fun x rx z => (h.2.2 x rx z).trans
      (geometric_frame (measured_iff.mp h.incidence) rx z)⟩
  intro h
  exact ⟨h.1,h.2.1,fun x rx z => (h.2.2 x rx z).trans (geometric_frame h.tests rx z).symm⟩

theorem measured_datum : MeasuredTable K e f o ↔ Datum K e f o :=
  measured_frame.trans homogeneous_iff

theorem measured_exists : MeasuredPlane Q e f o ↔
    ∃ K, MeasuredTable K e f o ∧ Equivalent Q (KernelEdges K) :=
  measured_iff.trans (tests_exist.trans (exists_congr fun _ => and_congr measured_datum.symm Iff.rfl))

theorem measured_coordinates :
    MeasuredPlane Q e f o ∧ PhaseImage Q e i ↔ CoordinateRecovery Q e f o i := by
  have t := (measured_iff (Q:=Q) (e:=e) (f:=f) (o:=o)).trans invariant_datum.symm
  refine Iff.trans ?_ coordinate_iff
  exact ⟨fun g => ⟨(t.mp g.1).1,(rigid_frame_iff (t.mp g.1).1.geometry).mpr ⟨(t.mp g.1).2,g.2⟩⟩,
    fun ⟨g,r⟩ => ⟨t.mpr ⟨g,((rigid_frame_iff g.geometry).mp r).1⟩,r.1⟩⟩

#print axioms MeasuredPlane
#print axioms MeasuresBack
#print axioms MeasuredTable
#print axioms shifted_increment
#print axioms geometric_frame
#print axioms measured_iff
#print axioms MeasuredTable.incidence
#print axioms measured_frame
#print axioms measured_datum
#print axioms measured_exists
#print axioms measured_coordinates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
