import ReturnIntersectionMotion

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

theorem ix_division (s : Start Q e f o) (u : idc_core Q e f o x)
    (v : idc_core Q e f o z) (m : Times Q e f x y z) (nx : ¬ Origin Q x) :
    idc_core Q e f o y := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨_,_,_,inv,rev,_⟩ := p.two_sided_inverse (product_axes m).1 nx
  exact cl.2.2.2.1 (cl.2.2.2.2.1 u inv) v (p.inverse_undo rev m)

theorem ix_touch (s : Start Q e f o) (ax : Radial Q e x) (ay : Radial Q e y)
    (u : idc_core Q e f o x) (k : Q x y) : idc_core Q e f o y := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨_,i⟩ := adjoint_exists p ay
  obtain ⟨_,m⟩ := p.product ax i.1
  have neg := (gp_grid_contact s (product_axis m)).mp ((pair_hit p (line_pair p ax i m)).mp k)
  exact ix_adjoint s (ix_division s u (cl.2.2.1 cl.1 neg) m (fun z => z y k)) (i.reverse p)

/-- A generated point only meets a generated pencil at generated tests. -/
theorem ix_test (s : Start Q e f o) (u : idc_core Q e f o x) (v : idc_core Q e f o k)
    (nk : ¬ Origin Q k) (r : Radial Q k t) (g : Q x t) : idc_core Q e f o t := by
  obtain ⟨_,a⟩ := radial_scale s.1.spine nk r
  obtain ⟨_,_,p,_⟩ := pair_value s.1.spine x k
  exact ix_scale s (ix_touch s p.1 a.1 (ix_pair s u v p) ((p.2 _ _ a).mpr g)) v a

theorem ix_common_axis (s : Start Q e f o) (u : idc_core Q e f o x)
    (v : idc_core Q e f o y) (r : Radial Q e x) (k : Q x z) (l : Q y z) :
    ∃ w, idc_core Q e f o w ∧ Q x w ∧ Q y w := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨a,b,g⟩ := p.cover y
  obtain ⟨c,d,j⟩ := p.cover z
  have xc := (form_hit p j r).mpr k
  have uc := ix_touch s r j.1 u xc
  rcases p.split g.2.1 with ob|nb
  · obtain rfl := p.pin ob
    have eq := s.1.axis g.1 (p.labels g (p.row_zero g.1))
    subst y
    exact ⟨_,uc,xc,(form_hit p j g.1).mpr l⟩
  obtain ⟨ua,ub⟩ := ix_coords s v g
  obtain ⟨_,ci⟩ := adjoint_exists p j.1
  obtain ⟨_,di⟩ := adjoint_exists p j.2.1
  obtain ⟨_,ac⟩ := p.product g.1 ci.1
  obtain ⟨_,bd⟩ := p.product g.2.1 di.1
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis ac) (product_axis bd)
  have neg := (gp_grid_contact s sum.1).mp ((pair_hit p (pair_grid p g j ci di ac bd sum)).mp l)
  have vb := ix_difference s cl (cl.2.2.2.1 ua (ix_adjoint s uc ci) ac) (cl.2.2.1 cl.1 neg) sum
  have ud := ix_adjoint s (ix_division s ub vb bd nb) (di.reverse p)
  exact ⟨z,cl.2.2.2.2.2.2 uc ud j,k,l⟩

variable {α β γ : Subtype (idc_core Q e f o)}

/-- The literal restriction introduces no new radial incidences. -/
theorem ix_radial (h : rf_law Q e o) (s : Start Q e f o) :
    Radial (idc_rel Q (idc_core Q e f o)) α β ↔ Radial Q α.val β.val := by
  refine ⟨?_,ix_down⟩
  rintro (eq|miss)
  · exact .inl (congrArg Subtype.val eq)
  right
  rintro ⟨z,k,l⟩
  obtain ⟨_,_,m,i,r,closed⟩ := ix_move h s α.property
  obtain ⟨_,j⟩ := m.left β.val
  obtain ⟨_,q⟩ := m.left z
  obtain ⟨z₁,u,w,v⟩ := ix_common_axis s ((closed i).mp α.property) ((closed j).mp β.property)
    r ((m.edge i q).mp k) ((m.edge j q).mp l)
  obtain ⟨a,b⟩ := m.right z₁
  exact miss ⟨⟨a,(closed b).mpr u⟩,(m.edge i b).mpr w,(m.edge j b).mpr v⟩

theorem ix_zero_test (s : Start Q e f o) :
    Origin (idc_rel Q (idc_core Q e f o)) α ↔ Origin Q α.val := by
  refine ⟨?_,fun z a => z a.val⟩
  intro z y k
  have n : ¬ Origin Q α.val := fun g => g y k
  apply s.1.spine.own_probe n
  intro t r
  exact ⟨fun w => (s.1.spine.origin _ w).elim,
    fun w => (z ⟨t,ix_test s α.property α.property n r w⟩ w).elim⟩

theorem ix_same (h : rf_law Q e o) (s : Start Q e f o) (na : ¬ Origin Q α.val) :
    Same (idc_rel Q (idc_core Q e f o)) α β γ ↔ Same Q α.val β.val γ.val := by
  refine ⟨?_,fun w _ r => w _ ((ix_radial h s).mp r)⟩
  intro m t r
  exact ⟨fun l => (m ⟨t,ix_test s β.property α.property na r l⟩ (ix_down r)).mp l,
    fun l => (m ⟨t,ix_test s γ.property α.property na r l⟩ (ix_down r)).mpr l⟩

theorem ix_rows (h : rf_law Q e o) (s : Start Q e f o) :
    SameRow (idc_rel Q (idc_core Q e f o)) α β ↔ SameRow Q α.val β.val := by
  refine ⟨?_,fun w x => w x.val⟩
  intro m
  exact s.1.spine.separate ((ix_same h s (α:=⟨e,idc_unit Q e f o⟩) s.1.spine.unit).mp
    (fun i _ => m i)) ((ix_same h s (α:=⟨f,ix_upright s⟩) s.1.spine.upright).mp (fun i _ => m i))

#print axioms ix_division
#print axioms ix_touch
#print axioms ix_test
#print axioms ix_common_axis
#print axioms ix_radial
#print axioms ix_zero_test
#print axioms ix_same
#print axioms ix_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
