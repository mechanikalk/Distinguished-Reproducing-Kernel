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

open NativeIncidencePlane (Corner)
variable {α β γ : Subtype (idc_core Q e f o)}

theorem ix_corner (h : rf_law Q e o) (s : Start Q e f o)
    (r : Corner (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α) :
    Corner Q e f α.val := by
  have p := s.1.spine
  exact ⟨(ix_same h s (α:=⟨e,idc_unit Q e f o⟩) p.unit).mp r.1,
    (ix_same h s (α:=⟨f,ix_upright s⟩) p.upright).mp r.2⟩

theorem ix_grid (h : rf_law Q e o) (s : Start Q e f o)
    (g : Grid (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α β γ) :
    Grid Q e f α.val β.val γ.val := by
  have p := s.1.spine
  obtain ⟨a,b,l,d,w,k,r,m,n⟩ := g
  exact ⟨(ix_radial h s).mp a,(ix_radial h s).mp b,
    (ix_same h s (α:=⟨e,idc_unit Q e f o⟩) p.unit).mp l,d.val,w.val,
    ix_corner h s k,(ix_radial h s).mp r,
    (ix_same h s (α:=⟨e,idc_unit Q e f o⟩) p.unit).mp m,
    (ix_same h s (α:=⟨f,ix_upright s⟩) p.upright).mp n⟩

theorem ix_plus (h : rf_law Q e o) (s : Start Q e f o) :
    Plus (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α β γ ↔
      Plus Q e f α.val β.val γ.val := by
  have p := s.1.spine
  have q := ix_spine h s
  have push {z} (t : Plus (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩
      ⟨f,ix_upright s⟩ α β z) : Plus Q e f α.val β.val z.val := by
    obtain ⟨r,x,d,g,k,l⟩ := t
    have c := ix_corner h s k
    exact ⟨(ix_radial h s).mp r,x.val,d.val,ix_grid h s g,c,
      (ix_same h s (α:=d) (p.diagonal c).1).mp l⟩
  refine ⟨push,?_⟩
  intro t
  have r := (p.incidence.projective_plus p.moves _ _ _).mpr t
  obtain ⟨z,w⟩ := (Seed.moves q.incidence q.moves).sum_exists q.origin
    (ix_down (x:=⟨e,idc_unit Q e f o⟩) (y:=α) r.1) (ix_down (y:=β) r.2.1)
  exact (Subtype.ext (p.incidence.single p.moves (push w) t) : z=γ) ▸ w

theorem ix_times (h : rf_law Q e o) (s : Start Q e f o) :
    Times (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α β γ ↔
      Times Q e f α.val β.val γ.val := by
  have p := s.1.spine
  have q := ix_spine h s
  have push {z} (t : Times (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩
      ⟨f,ix_upright s⟩ α β z) : Times Q e f α.val β.val z.val := by
    obtain ⟨x,y,g,j,r⟩ := t
    exact ⟨x.val,y.val,ix_grid h s g,ix_grid h s j,(ix_radial h s).mp r⟩
  refine ⟨push,?_⟩
  intro t
  have r := product_axes t
  obtain ⟨z,w⟩ := q.product (ix_down (y:=α) r.1) (ix_down (y:=β) r.2)
  exact (Subtype.ext (p.incidence.rays.single (push w) t) : z=γ) ▸ w

theorem ix_start (h : rf_law Q e o) (s : Start Q e f o) :
    Start (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ ⟨o,ix_origin s⟩ := by
  have p := s.1.spine
  have q := ix_spine h s
  refine ⟨weak_sketch_iff.mpr q,(commute_abelian q).mpr (fun t => (ix_times h s).mpr
    (cx_ab s ((ix_times h s).mp t))),(contact_iff q).mpr ?_⟩
  obtain ⟨_,a,_,ra,_,k⟩ := s.from_contact
  have neg := (gp_grid_contact s ra).mp (p.symmetric k)
  let b : Subtype (idc_core Q e f o) := ⟨a,(idc_closed Q e f o).2.2.1 (idc_unit Q e f o) neg⟩
  have ne := (ix_plus h s (α:=⟨e,idc_unit Q e f o⟩) (β:=b) (γ:=⟨o,ix_origin s⟩)).mpr neg
  exact ⟨_,b,q.origin,((q.incidence.projective_plus q.moves _ _ _).mpr
    ((Seed.moves q.incidence q.moves).commute q.origin ne)).2.2.2,k⟩

theorem ix_law (h : rf_law Q e o) (s : Start Q e f o) :
    rf_law (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨o,ix_origin s⟩ := by
  have t := ix_start h s
  have g := ev_start.mpr ⟨_,t⟩
  refine rf_law_iff.mpr ⟨(ev_single_iff.mpr g).1,g.2.2.2,ev_local_of ?_⟩
  apply (ev_square_iff t.1.spine (cx_ab t)).mpr
  intro x rx
  obtain ⟨b,m⟩ := (ev_square_iff s.1.spine (cx_ab s)).mp (rf_forward h).2 x.val ((ix_radial h s).mp rx)
  exact ⟨⟨b,(idc_closed Q e f o).2.2.2.2.2.1 x.property m⟩,(ix_times h s).mpr m⟩

theorem ix_datum (h : rf_law Q e o) (s : Start Q e f o) :
    Concise.ContactInput.datum (idc_rel Q (idc_core Q e f o)) :=
  idc_input (tn_direct (ix_law h s))

#print axioms ix_corner
#print axioms ix_grid
#print axioms ix_plus
#print axioms ix_times
#print axioms ix_start
#print axioms ix_law
#print axioms ix_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
