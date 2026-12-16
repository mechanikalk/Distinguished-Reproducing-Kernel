import ReturnIntersectionRead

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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

open NativeIncidencePlane (AddPoint)
variable {α β : Subtype (idc_core Q e f o)}

theorem ix_exchange (h : rf_law Q e o) (s : Start Q e f o) :
    ExchangeAxes (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ := by
  have p := s.1.spine
  obtain ⟨M,g,ef,fe,fix⟩ := p.exchange
  have cl := idc_closed Q e f o
  have closed {x y} (m : M x y) : idc_core Q e f o x ↔ idc_core Q e f o y := by
    obtain ⟨_,_,a⟩ := p.cover x
    have b := p.exchange_grid g ef fe fix a m
    constructor
    · intro u
      obtain ⟨l,r⟩ := ix_coords s u a
      exact cl.2.2.2.2.2.2 r l b
    intro u
    obtain ⟨l,r⟩ := ix_coords s u b
    exact cl.2.2.2.2.2.2 r l a
  refine ⟨_,ix_bridge g closed,ef,fe,?_⟩
  intro d x k r
  exact fix ⟨(ix_same h s (α:=⟨e,cl.1⟩) p.unit).mp k.1,
    (ix_same h s (α:=⟨f,ix_upright s⟩) p.upright).mp k.2⟩ ((ix_radial h s).mp r)

theorem ix_parallel (h : rf_law Q e o) (s : Start Q e f o) (m : Generation.Parallel Q M)
    (closed : ∀ {x y}, M x y → (idc_core Q e f o x ↔ idc_core Q e f o y)) :
    Generation.Parallel (idc_rel Q (idc_core Q e f o)) (ix_acts (idc_core Q e f o) M) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,l⟩ := m.total x.val
    exact ⟨⟨y,(closed l).mp x.property⟩,l⟩
  · intro y
    obtain ⟨x,l⟩ := m.onto y.val
    exact ⟨⟨x,(closed l).mpr y.property⟩,l⟩
  intro k x y u v nk i j
  have n : ¬ Origin Q k.val := fun z => nk ((ix_zero_test s).mpr z)
  exact (ix_same h s n).trans ((m.compare n i j).trans (ix_same h s n).symm)

theorem ix_translation (s : Start Q e f o) (v : idc_core Q e f o a)
    (m : SaturateRows Q (AddPoint Q e f a) x y) :
    idc_core Q e f o x ↔ idc_core Q e f o y := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨_,⟨_,_,_,_,_,_,i,g,l,r,j⟩,w⟩ := m
  obtain ⟨_,_,b⟩ := p.cover y
  obtain ⟨eq,eq'⟩ := p.incidence.coords p.moves j b w
  subst_vars
  obtain ⟨a₁,a₂⟩ := ix_coords s v i
  constructor
  · intro u
    obtain ⟨x₁,x₂⟩ := ix_coords s u g
    exact cl.2.2.2.2.2.2 (cl.2.1 a₁ x₁ l) (cl.2.1 a₂ x₂ r) b
  intro u
  obtain ⟨y₁,y₂⟩ := ix_coords s u b
  exact cl.2.2.2.2.2.2 (ix_difference s cl a₁ y₁ l) (ix_difference s cl a₂ y₂ r) g

theorem ix_slide (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ M, Slide (idc_rel Q (idc_core Q e f o)) ⟨f,ix_upright s⟩ M ∧
      M ⟨o,ix_origin s⟩ ⟨e,idc_unit Q e f o⟩ := by
  have p := s.1.spine
  have a : Gap Q f o := ⟨e,p.unit,(p.low e).mp (.inl rfl)⟩
  have l := p.incidence.point_sum p.moves
  obtain ⟨_,neg⟩ := l.onto e o
  have m := inverse_slide (motion_converse p).toMotionCore a l.toProbeSum neg
  refine ⟨_,⟨ix_parallel h s m.toParallel (fun t => ix_translation s (idc_unit Q e f o) t),?_⟩,
    e,(l.zero p.origin e).2,fun _ => Iff.rfl⟩
  exact fun t => (ix_same h s (α:=⟨f,ix_upright s⟩) p.upright).mpr (m.along t)

theorem ix_dilation (s : Start Q e f o) (m : Generation.Parallel Q M)
    (mo : M o o) (ma : M e a) (ua : idc_core Q e f o a) (na : ¬ Origin Q a) (t : M x y) :
    idc_core Q e f o x ↔ idc_core Q e f o y := by
  have p := s.1.spine
  have sc := move_scale p m mo ma t
  refine ⟨fun u => ix_scale s ua u sc,?_⟩
  intro u
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨_,_,i,j,k⟩ := scaled_axes p g sc
  obtain ⟨l,r⟩ := ix_coords s u k
  exact (idc_closed Q e f o).2.2.2.2.2.2 (ix_division s ua l i na) (ix_division s ua r j na) g

theorem ix_no_common (h : rf_law Q e o) (s : Start Q e f o) :
    (¬ CommonNeighbor (idc_rel Q (idc_core Q e f o)) α β) ↔ ¬ CommonNeighbor Q α.val β.val := by
  refine ⟨?_,fun m ⟨w,a,b⟩ => m ⟨w.val,a,b⟩⟩
  intro m
  rcases (ix_radial h s).mp (show Radial _ α β from .inr m) with eq|w
  · have z : Origin (idc_rel Q (idc_core Q e f o)) α :=
      fun t k => m ⟨t,k,(Subtype.ext eq : α=β) ▸ k⟩
    exact fun ⟨_,i,_⟩ => (ix_zero_test s).mp z _ i
  exact w

/-- The restricted geometry now supplies every clause of the spine. -/
theorem ix_spine (h : rf_law Q e o) (s : Start Q e f o) :
    Spine (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ ⟨o,ix_origin s⟩ := by
  have p := s.1.spine
  apply weak_sketch_iff.mp
  refine ⟨(ix_zero_test s).mpr p.origin,fun w => p.unit ((ix_zero_test s).mp w),
    fun _ k => p.symmetric k,fun r w => Subtype.ext (s.1.axis ((ix_radial h s).mp r)
      ((ix_rows h s).mp w)),?_,ix_exchange h s,ix_homogeneous h s,ix_slide h s,?_,?_⟩
  · intro x quiet
    apply (ix_zero_test s).mpr
    apply s.1.detect
    rintro t (r|r) k
    · exact quiet ⟨t,ix_test s x.property (idc_unit Q e f o) p.unit r k⟩ (.inl (ix_down r)) k
    exact quiet ⟨t,ix_test s x.property (ix_upright s) p.upright r k⟩ (.inr (ix_down r)) k
  · intro x
    obtain ⟨a,_,g⟩ := p.cover x.val
    exact ⟨⟨a,(ix_coords s x.property g).1⟩,ix_down g.1,
      (ix_same h s (α:=⟨e,idc_unit Q e f o⟩) p.unit).mpr g.2.2.1⟩
  intro a r n
  have na : ¬ Origin Q a.val := fun w => n ((ix_zero_test s).mpr w)
  obtain ⟨_,m,mo,ma,read⟩ := s.1.move _ ((ix_radial h s).mp r) na
  refine ⟨_,ix_parallel h s m (fun t => ix_dilation s m mo ma a.property na t),mo,ma,?_⟩
  intro x y k
  exact (ix_no_common h s).trans ((read _ _ k).trans (ix_no_common h s).symm)

#print axioms ix_exchange
#print axioms ix_parallel
#print axioms ix_translation
#print axioms ix_slide
#print axioms ix_dilation
#print axioms ix_no_common
#print axioms ix_spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
