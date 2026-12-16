import NativeHomogeneousSingle

/-! One common run determines the observed column and hence all labels. The proof of the forward implication uses the unrestricted track without the fixed three-slot construction. -/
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

theorem track_value (d : DualTests Q e f o) (m : Slide Q f M) (me : M o e)
    (mh : M e h) (endPt : AdmissibleEnd Q e f o h t) (rx : Radial Q e x) (mx : M x b) (z : X) :
    PanelTrack Q e f o b h z t ↔ Dual Q e true x e z := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp d.2
  have two := shifted_increment p (slide_relation m) me (.inl rfl) mh
  have ex := shifted_increment p (slide_relation m) me rx mx
  obtain ⟨_,sq⟩ := p.product two.1 two.1
  obtain ⟨_,cu⟩ := p.product (product_axis sq) two.1
  have cu' := ((end_iff p a c two sq cu).mp endPt).symm ▸ cu
  have add := p.incidence.projective_plus p.moves
  refine (panel_track_iff p a c two sq cu' ex).trans (Iff.trans ?_ (column_value p rx z).symm)
  exact ⟨fun g => ⟨_,(add _ _ _).mpr ex,g⟩,
    fun ⟨_,s,w⟩ => p.incidence.single p.moves ((add _ _ _).mp s) ex ▸ w⟩

theorem JointTest.column (g : JointTest K e f o) (x : X) (rx : Radial (KernelEdges K) e x) (z : X) :
    OriginReading K o x z ↔ Dual (KernelEdges K) e true x e z := by
  have d := g.tests
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,me,mh,stop,rule⟩ := g
  obtain ⟨_,mx⟩ := m.total x
  exact (rule x _ rx mx z).trans (track_value d m me mh stop rx mx z)

theorem JointTest.origin (g : JointTest K e f o) (v : X) :
    ConstantRow K o v ↔ v=e := by
  have p := g.tests.1.geometry.spine
  have l := g.2.2.2.2.2.2.1
  refine (observed_origin l p.origin).symm.trans ((g.column o (zero_axis p.origin) v).trans ?_)
  constructor
  · intro val
    obtain ⟨_,_,_,single⟩ := form_value p true o e
    obtain ⟨b,h,_,u,w⟩ := val
    have hb : b=e := (single _ h).trans (single _ (p.origin_form e)).symm
    subst b
    have one := p.unit_left (show Radial (KernelEdges K) e e from .inl rfl)
    have mul := p.incidence.projective_times p.moves
    obtain rfl := p.incidence.rays.single ((mul _ _ _).mp u) one
    exact p.incidence.rays.single ((mul _ _ _).mp w) one
  exact fun eq => eq.symm ▸ origin_const p e

theorem JointTest.labels (g : JointTest K e f o) :
    Agree K (Dual (KernelEdges K) e true) := by
  have p := g.tests.1.geometry.spine
  have probe := (ProjectiveBalance.local_iff p).mp g.2.2.2.2.2.2.1
  refine (column_exact p).mp ⟨probe,fun x rx z => ?_⟩
  exact (observed_at g.origin x z).symm.trans ((g.column _ rx z).trans (column_value p rx z))

theorem joint_datum : JointTest K e f o ↔ Datum K e f o := by
  refine ⟨fun g => dual_tests_datum.mpr ⟨g.tests,g.labels⟩,fun k => ?_⟩
  have h := homogeneous_iff.mpr k
  have d := h.tests
  obtain ⟨p,anc,c,r⟩ := datum_iff.mp k
  obtain ⟨ho,sy,thin,sec,ax,sweep,_⟩ := h.1
  obtain ⟨M,m,me⟩ := p.axis_slide (.inl rfl)
  obtain ⟨u,mh⟩ := m.total e
  have two := shifted_increment p (slide_relation m) me (.inl rfl) mh
  obtain ⟨t,stop,_⟩ := end_exists p anc c two
  refine ⟨ho,sy,thin,sec,ax,sweep,h.2.1,M,u,t,m,me,mh,stop,?_⟩
  intro x b rx mx z
  exact (observed_at h.unit _ _).trans ((r _ _ _).trans (track_value d m me mh stop rx mx z).symm)

theorem joint_measured : JointTest K e f o ↔ MeasuredTable K e f o :=
  joint_datum.trans measured_datum.symm

#print axioms track_value
#print axioms JointTest.column
#print axioms JointTest.origin
#print axioms JointTest.labels
#print axioms joint_datum
#print axioms joint_measured
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
