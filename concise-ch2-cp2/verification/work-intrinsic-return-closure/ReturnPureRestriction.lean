import ReturnPureMotion
import ReturnIntersectionSpine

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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
open NativeIncidencePlane (AddPoint)
variable {α β γ : Subtype (idc_core Q e f o)}

/-- Transitivity on directions survives on the literal intersection. -/
theorem pure_homogeneous (h : rf_law Q e o) (s : Start Q e f o) :
    Homogeneous (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ := by
  intro x
  obtain ⟨D,y,g,k,r,closed⟩ := pure_move h s x.property
  refine ⟨_,⟨y,(closed k).mp x.property⟩,ix_bridge g closed,k,ix_down r,?_⟩
  intro z l ne
  exact s.1.spine.thin (g.flip.same_row k (show D z.val y from l))
    (fun eq => ne (Subtype.ext eq))

/-- The literal restriction introduces no new radial incidences. -/
theorem pure_radial (h : rf_law Q e o) (s : Start Q e f o) :
    Radial (idc_rel Q (idc_core Q e f o)) α β ↔ Radial Q α.val β.val := by
  refine ⟨?_,ix_down⟩
  rintro (eq|miss)
  · exact .inl (congrArg Subtype.val eq)
  right
  rintro ⟨z,k,l⟩
  obtain ⟨_,_,m,i,r,closed⟩ := pure_move h s α.property
  obtain ⟨_,j⟩ := m.left β.val
  obtain ⟨_,q⟩ := m.left z
  obtain ⟨z₁,u,w,v⟩ := ix_common_axis s ((closed i).mp α.property) ((closed j).mp β.property)
    r ((m.edge i q).mp k) ((m.edge j q).mp l)
  obtain ⟨a,b⟩ := m.right z₁
  exact miss ⟨⟨a,(closed b).mpr u⟩,(m.edge i b).mpr w,(m.edge j b).mpr v⟩

theorem pure_same (h : rf_law Q e o) (s : Start Q e f o) (na : ¬ Origin Q α.val) :
    Same (idc_rel Q (idc_core Q e f o)) α β γ ↔ Same Q α.val β.val γ.val := by
  refine ⟨?_,fun w _ r => w _ ((pure_radial h s).mp r)⟩
  intro m t r
  exact ⟨fun l => (m ⟨t,ix_test s β.property α.property na r l⟩ (ix_down r)).mp l,
    fun l => (m ⟨t,ix_test s γ.property α.property na r l⟩ (ix_down r)).mpr l⟩

theorem pure_rows (h : rf_law Q e o) (s : Start Q e f o) :
    SameRow (idc_rel Q (idc_core Q e f o)) α β ↔ SameRow Q α.val β.val := by
  refine ⟨?_,fun w x => w x.val⟩
  intro m
  exact s.1.spine.separate ((pure_same h s (α:=⟨e,idc_unit Q e f o⟩) s.1.spine.unit).mp
    (fun i _ => m i)) ((pure_same h s (α:=⟨f,ix_upright s⟩) s.1.spine.upright).mp (fun i _ => m i))

theorem pure_core_exchange (h : rf_law Q e o) (s : Start Q e f o) :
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
  exact fix ⟨(pure_same h s (α:=⟨e,cl.1⟩) p.unit).mp k.1,
    (pure_same h s (α:=⟨f,ix_upright s⟩) p.upright).mp k.2⟩ ((pure_radial h s).mp r)

theorem pure_parallel (h : rf_law Q e o) (s : Start Q e f o) (m : Generation.Parallel Q M)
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
  exact (pure_same h s n).trans ((m.compare n i j).trans (pure_same h s n).symm)

theorem pure_slide (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ M, Slide (idc_rel Q (idc_core Q e f o)) ⟨f,ix_upright s⟩ M ∧
      M ⟨o,ix_origin s⟩ ⟨e,idc_unit Q e f o⟩ := by
  have p := s.1.spine
  have a : Gap Q f o := ⟨e,p.unit,(p.low e).mp (.inl rfl)⟩
  have l := p.incidence.point_sum p.moves
  obtain ⟨_,neg⟩ := l.onto e o
  have m := inverse_slide (motion_converse p).toMotionCore a l.toProbeSum neg
  refine ⟨_,⟨pure_parallel h s m.toParallel (fun t => ix_translation s (idc_unit Q e f o) t),?_⟩,
    e,(l.zero p.origin e).2,fun _ => Iff.rfl⟩
  exact fun t => (pure_same h s (α:=⟨f,ix_upright s⟩) p.upright).mpr (m.along t)

theorem pure_no_common (h : rf_law Q e o) (s : Start Q e f o) :
    (¬ CommonNeighbor (idc_rel Q (idc_core Q e f o)) α β) ↔ ¬ CommonNeighbor Q α.val β.val := by
  refine ⟨?_,fun m ⟨w,a,b⟩ => m ⟨w.val,a,b⟩⟩
  intro m
  rcases (pure_radial h s).mp (show Radial _ α β from .inr m) with eq|w
  · have z : Origin (idc_rel Q (idc_core Q e f o)) α :=
      fun t k => m ⟨t,k,(Subtype.ext eq : α=β) ▸ k⟩
    exact fun ⟨_,i,_⟩ => (ix_zero_test s).mp z _ i
  exact w

/-- The restricted geometry now supplies every clause of the spine. -/
theorem pure_spine (h : rf_law Q e o) (s : Start Q e f o) :
    Spine (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ ⟨o,ix_origin s⟩ := by
  have p := s.1.spine
  apply weak_sketch_iff.mp
  refine ⟨(ix_zero_test s).mpr p.origin,fun w => p.unit ((ix_zero_test s).mp w),
    fun _ k => p.symmetric k,fun r w => Subtype.ext (s.1.axis ((pure_radial h s).mp r)
      ((pure_rows h s).mp w)),?_,pure_core_exchange h s,pure_homogeneous h s,pure_slide h s,?_,?_⟩
  · intro x quiet
    apply (ix_zero_test s).mpr
    apply s.1.detect
    rintro t (r|r) k
    · exact quiet ⟨t,ix_test s x.property (idc_unit Q e f o) p.unit r k⟩ (.inl (ix_down r)) k
    exact quiet ⟨t,ix_test s x.property (ix_upright s) p.upright r k⟩ (.inr (ix_down r)) k
  · intro x
    obtain ⟨a,_,g⟩ := p.cover x.val
    exact ⟨⟨a,(ix_coords s x.property g).1⟩,ix_down g.1,
      (pure_same h s (α:=⟨e,idc_unit Q e f o⟩) p.unit).mpr g.2.2.1⟩
  intro a r n
  have na : ¬ Origin Q a.val := fun w => n ((ix_zero_test s).mpr w)
  obtain ⟨_,m,mo,ma,read⟩ := s.1.move _ ((pure_radial h s).mp r) na
  refine ⟨_,pure_parallel h s m (fun t => ix_dilation s m mo ma a.property na t),mo,ma,?_⟩
  intro x y k
  exact (pure_no_common h s).trans ((read _ _ k).trans (pure_no_common h s).symm)

#print axioms pure_homogeneous
#print axioms pure_radial
#print axioms pure_same
#print axioms pure_rows
#print axioms pure_core_exchange
#print axioms pure_parallel
#print axioms pure_slide
#print axioms pure_no_common
#print axioms pure_spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
