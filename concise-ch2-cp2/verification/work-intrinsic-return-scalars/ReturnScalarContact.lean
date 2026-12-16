import ReturnScalarPhase
import ReturnScalarHua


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

/-- Only the graph of addition and the original binary incidence are
    compared on the self-adjoint points. There is no marked pair in T. -/
def cx_line (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) :=
  (∀ {x y}, T x y → Adjoint Q e f x x ∧ Adjoint R E F y y) ∧
  (∀ x, Adjoint Q e f x x → ∃ y, T x y) ∧
  (∀ y, Adjoint R E F y y → ∃ x, T x y) ∧
  ir_carry T (Plus Q e f) (Plus R E F) ∧
  ∀ {x y a b}, T x a → T y b → (Q x y ↔ R a b)

theorem cx_mirror (p : Spine Q e f o) (ax : Adjoint Q e f x x) :
    ∃ r, Adjoint Q e f r r ∧ Plus Q e f x r o := by
  have g := Seed.moves p.incidence p.moves
  obtain ⟨r,xr⟩ := g.solve p.origin ax.1 (zero_axis p.origin)
  obtain ⟨v,rv⟩ := adjoint_exists p ((p.incidence.projective_plus p.moves _ _ _).mpr xr).2.1
  obtain ⟨w,xv⟩ := g.sum_exists p.origin ax.1 rv.1
  have we := adjoint_unique p (ax.add p rv xr xv) (adjoint_zero p)
  have vr := g.cancel p.origin (we ▸ xv : Plus Q e f x v o) xr
  exact ⟨r,vr ▸ rv,xr⟩

theorem cx_line_zero (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_line Q e f R E F T) : T o O := by
  obtain ⟨v,ov⟩ := m.2.1 o (adjoint_zero p)
  have a := Seed.moves p.incidence p.moves
  have b := Seed.moves q.incidence q.moves
  have vv := (m.2.2.2.1 ov ov ov).mp (a.plus_zero (zero_axis p.origin) p.origin)
  exact b.cancel q.origin vv (b.plus_zero (m.1 ov).2.1 q.origin) ▸ ov

/-- Reflection in zero converts a raw contact into an inverse pair. -/
theorem cx_reciprocal (s : Start Q e f o) (rx : Radial Q e x) (ay : Adjoint Q e f y y)
    (neg : Plus Q e f y z o) : Q x y ↔ Times Q e f x z e := by
  have p := s.1.spine
  obtain ⟨u,xu⟩ := p.product rx ay.1
  obtain ⟨v,xv⟩ := p.product rx ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  have uv := p.left_dist neg xu xv (p.times_zero_right rx)
  have g := Seed.moves p.incidence p.moves
  apply (pair_hit p (line_pair p rx ay xu)).trans
  apply (anchor_edge p.incidence p.moves s.from_contact (product_axis xu)).trans
  constructor
  · rintro ⟨w,zero,op⟩
    have eu : Plus Q e f e u o := p.pin zero ▸ op
    exact g.cancel p.origin uv (g.commute p.origin eu) ▸ xv
  intro h
  exact ⟨o,p.origin,p.incidence.rays.single xv h ▸ g.commute p.origin uv⟩

theorem cx_line_of (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) : cx_line Q e f R E F T := by
  refine ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1,?_⟩
  intro x y a b xa yb
  obtain ⟨eE,oO⟩ := cx_fixed_unit s.1.spine t.1.spine m
  obtain ⟨z,az,neg⟩ := cx_mirror s.1.spine (m.1 yb).1
  obtain ⟨w,zw⟩ := m.2.1 z az
  have opposite := (m.2.2.2.1 yb zw oO).mp neg
  exact (cx_reciprocal s (m.1 xa).1.1 (m.1 yb).1 neg).trans
    ((m.2.2.2.2 xa zw eE).trans (cx_reciprocal t (m.1 xa).2.1 (m.1 yb).2 opposite).symm)

#print axioms cx_line
#print axioms cx_mirror
#print axioms cx_line_zero
#print axioms cx_reciprocal
#print axioms cx_line_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
