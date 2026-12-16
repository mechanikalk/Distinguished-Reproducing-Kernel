import ReturnScalarBase
import ReturnScalarMaps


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

/-- Contact is exactly the vanishing of one plus the Hermitian pairing. -/
theorem cx_coordinate (s : Start Q e f o)
    (g : Grid Q e f a b x) (h : Grid Q e f c d y)
    (ci : Adjoint Q e f c i) (dj : Adjoint Q e f d j)
    (ak : Times Q e f a i k) (bl : Times Q e f b j l)
    (sum : Plus Q e f k l z) : Q x y ↔ Plus Q e f e z o := by
  have p := s.1.spine
  have pair := pair_grid p g h ci dj ak bl sum
  apply (pair_hit p pair).trans
  apply (anchor_edge p.incidence p.moves s.from_contact sum.1).trans
  constructor
  · rintro ⟨w,zero,op⟩
    exact p.pin zero ▸ op
  exact fun op => ⟨o,p.origin,op⟩

/-- Transport two independent grids through the same axial map. -/
theorem cx_grid_edge (s : Start Q e f o) (t : Start R E F O)
    (m : cx_field Q e f R E F T) (one : T e E) (zero : T o O)
    {a' b' c' d' : Y}
    (g : Grid Q e f a b x) (h : Grid Q e f c d y)
    (g' : Grid R E F a' b' I) (h' : Grid R E F c' d' J)
    (ta : T a a') (tb : T b b') (tc : T c c') (td : T d d') :
    Q x y ↔ R I J := by
  have p := s.1.spine
  obtain ⟨i,ci⟩ := adjoint_exists p h.1
  obtain ⟨j,dj⟩ := adjoint_exists p h.2.1
  obtain ⟨k,ak⟩ := p.product g.1 ci.1
  obtain ⟨l,bl⟩ := p.product g.2.1 dj.1
  obtain ⟨z,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis ak) (product_axis bl)
  obtain ⟨_,ti⟩ := m.1.2.1 i ci.1
  obtain ⟨_,tj⟩ := m.1.2.1 j dj.1
  obtain ⟨_,tk⟩ := m.1.2.1 k (product_axis ak)
  obtain ⟨_,tl⟩ := m.1.2.1 l (product_axis bl)
  obtain ⟨_,tz⟩ := m.1.2.1 z sum.1
  have add : ir_carry T (Plus Q e f) (Plus R E F) := m.1.2.2.2.1
  have mul : ir_carry T (Times Q e f) (Times R E F) := m.1.2.2.2.2
  have measured := cx_coordinate t g' h' ((m.2 tc ti).mp ci) ((m.2 td tj).mp dj)
    ((mul ta ti tk).mp ak) ((mul tb tj tl).mp bl) ((add tk tl tz).mp sum)
  exact (cx_coordinate s g h ci dj ak bl sum).trans
    ((add one tz zero).trans measured.symm)

/-- The same correspondence extends to all points, including repeated
    names, without choosing representatives for either plane. -/
theorem cx_plane_extend (s : Start Q e f o) (t : Start R E F O)
    (m : cx_field Q e f R E F T) (one : T e E) (zero : T o O) :
    ∃ G, Bridge Q R G ∧ ∀ {x y}, T x y → G x y := by
  have p := s.1.spine
  have q := t.1.spine
  let G := fun x y => ∃ a b c d,
    Grid Q e f a b x ∧ Grid R E F c d y ∧ T a c ∧ T b d
  refine ⟨G,⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨a,b,g⟩ := p.cover x
    obtain ⟨c,ac⟩ := m.1.2.1 a g.1
    obtain ⟨d,bd⟩ := m.1.2.1 b g.2.1
    obtain ⟨y,h⟩ := q.incidence.make q.moves (m.1.1 ac).2 (m.1.1 bd).2
    exact ⟨y,a,b,c,d,g,h,ac,bd⟩
  · intro y
    obtain ⟨c,d,h⟩ := q.cover y
    obtain ⟨a,ac⟩ := m.1.2.2.1 c h.1
    obtain ⟨b,bd⟩ := m.1.2.2.1 d h.2.1
    obtain ⟨x,g⟩ := p.incidence.make p.moves (m.1.1 ac).1 (m.1.1 bd).1
    exact ⟨x,a,b,c,d,g,h,ac,bd⟩
  · rintro _ _ _ _ ⟨_,_,_,_,g,g',a,b⟩ ⟨_,_,_,_,h,h',c,d⟩
    exact cx_grid_edge s t m one zero g h g' h' a b c d
  intro x y xy
  exact ⟨x,o,y,O,p.incidence.axis p.origin (m.1.1 xy).1,
    q.incidence.axis q.origin (m.1.1 xy).2,xy,zero⟩

/-- Restricting the constructed incidence correspondence to the first
    axis recovers the original scalar correspondence entry by entry. -/
theorem cx_plane_realize (s : Start Q e f o) (t : Start R E F O)
    (m : cx_field Q e f R E F T) :
    ∃ G, Bridge Q R G ∧ G e E ∧ ∀ x y, T x y ↔ Radial Q e x ∧ G x y := by
  obtain ⟨one,zero⟩ := cx_field_unit s.1.spine t.1.spine m
  obtain ⟨G,d,carry⟩ := cx_plane_extend s t m one zero
  refine ⟨G,d,carry one,?_⟩
  intro x y
  refine ⟨fun h => ⟨(m.1.1 h).1,carry h⟩,?_⟩
  rintro ⟨r,xy⟩
  obtain ⟨z,xz⟩ := m.1.2.1 x r
  have eq : y=z := t.1.axis (m.1.1 xz).2 (d.same_row xy (carry xz))
  exact eq.symm ▸ xz

theorem cx_plane (s : Start Q e f o) (t : Start R E F O)
    (m : cx_field Q e f R E F T) : ∃ G, Bridge Q R G ∧ G e E := by
  obtain ⟨G,d,ea,_⟩ := cx_plane_realize s t m
  exact ⟨G,d,ea⟩

#print axioms cx_coordinate
#print axioms cx_grid_edge
#print axioms cx_plane_extend
#print axioms cx_plane_realize
#print axioms cx_plane
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
