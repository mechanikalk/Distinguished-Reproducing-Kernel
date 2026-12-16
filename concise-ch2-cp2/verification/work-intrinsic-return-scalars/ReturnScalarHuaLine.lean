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

/-- Only the additive graph, the unit and the inverse pairs on the
    self-adjoint line are compared. -/
def cx_inverse (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) :=
  (∀ {x y}, T x y → Adjoint Q e f x x ∧ Adjoint R E F y y) ∧
  (∀ x, Adjoint Q e f x x → ∃ y, T x y) ∧
  (∀ y, Adjoint R E F y y → ∃ x, T x y) ∧
  T e E ∧ ir_carry T (Plus Q e f) (Plus R E F) ∧
  ∀ {x y a b}, T x a → T y b → (Times Q e f x y e ↔ Times R E F a b E)

theorem cx_inverse_of (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) : cx_inverse Q e f R E F T :=
  have z := (cx_fixed_unit s.1.spine t.1.spine m).1
  ⟨m.1,m.2.1,m.2.2.1,z,m.2.2.2.1,fun x y => m.2.2.2.2 x y z⟩

theorem cx_inverse_flip (m : cx_inverse Q e f R E F T) :
    cx_inverse R E F Q e f (Reverse T) :=
  ⟨fun h => (m.1 h).symm,m.2.2.1,m.2.1,m.2.2.2.1,
    fun a b c => (m.2.2.2.2.1 a b c).symm,fun a b => (m.2.2.2.2.2 a b).symm⟩

theorem cx_inverse_zero (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_inverse Q e f R E F T) : T o O := by
  obtain ⟨z,oz⟩ := m.2.1 o (adjoint_zero p)
  have ee := m.2.2.2.1
  have g := Seed.moves q.incidence q.moves
  have h := (m.2.2.2.2.1 ee oz ee).mp
    ((Seed.moves p.incidence p.moves).plus_zero (.inl rfl) p.origin)
  exact (g.cancel q.origin h (g.plus_zero (.inl rfl) q.origin)) ▸ oz

theorem cx_inverse_single (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_inverse Q e f R E F T) (xu : T x I) (xv : T x J) : I=J := by
  have a := m.1 xu
  have h := (m.2.2.2.2.1 xu (cx_inverse_zero p q m) xv).mp
    ((Seed.moves p.incidence p.moves).plus_zero a.1.1 p.origin)
  exact q.incidence.single q.moves
    ((Seed.moves q.incidence q.moves).plus_zero a.2.1 q.origin) h

theorem cx_hua_complement (p : Spine Q e f o) (ax : Adjoint Q e f x x) :
    ∃ r, Adjoint Q e f r r ∧ Plus Q e f x r e := by
  have g := Seed.moves p.incidence p.moves
  obtain ⟨r,xr⟩ := g.solve p.origin ax.1 (show Radial Q e e from .inl rfl)
  obtain ⟨v,rv⟩ := adjoint_exists p ((p.incidence.projective_plus p.moves _ _ _).mpr xr).2.1
  obtain ⟨w,xv⟩ := g.sum_exists p.origin ax.1 rv.1
  have we := adjoint_unique p (ax.add p rv xr xv) (adjoint_unit p)
  have vr := g.cancel p.origin (we ▸ xv : Plus Q e f x v e) xr
  exact ⟨r,vr ▸ rv,xr⟩

theorem cx_hua_reciprocal (p : Spine Q e f o) (ax : Adjoint Q e f x x)
    (nx : ¬ Origin Q x) : ∃ u, Adjoint Q e f u u ∧ Times Q e f x u e := by
  obtain ⟨u,ru,_,inv,_,uniq⟩ := p.two_sided_inverse ax.1 nx
  obtain ⟨v,uv⟩ := adjoint_exists p ru
  have he := ax.inverse p uv inv
  exact ⟨u,(uniq _ (.inr he)) ▸ uv,inv⟩

/-- (x r) (1/r + 1/x) = 1 when x+r=1. -/
theorem cx_hua_identity (p : Spine Q e f o) (ab : Abelian Q e f)
    (xr : Plus Q e f x r e) (ru : Times Q e f r u e) (xv : Times Q e f x v e)
    (uv : Plus Q e f u v t) (mul : Times Q e f x r w) : Times Q e f w t e := by
  obtain ⟨rx,rr,_⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr xr
  obtain ⟨z,wz⟩ := p.product (product_axis mul) uv.1
  have s := p.left_dist uv (p.associate mul ru (p.unit_right rx))
    (p.associate (ab mul) xv (p.unit_right rr)) wz
  exact (p.incidence.single p.moves s xr) ▸ wz

theorem cx_hua_resolve (p : Spine Q e f o) (ab : Abelian Q e f)
    (xr : Plus Q e f x r e) (ru : Times Q e f r u e) (xv : Times Q e f x v e)
    (uv : Plus Q e f u v t) (wt : Times Q e f w t e)
    (zw : Plus Q e f z w x) : Times Q e f x x z := by
  obtain ⟨rx,rr,_⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr xr
  obtain ⟨a,xa⟩ := p.product rx rr
  have at' := cx_hua_identity p ab xr ru xv uv xa
  have nt := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr wt) p.unit).2
  obtain rfl := p.cancel_right nt at' wt
  obtain ⟨b,xb⟩ := p.product rx rx
  have g := Seed.moves p.incidence p.moves
  have h := p.left_dist xr xb xa (p.unit_right rx)
  exact (g.cancel p.origin (g.commute p.origin h) (g.commute p.origin zw)) ▸ xb

#print axioms cx_inverse
#print axioms cx_inverse_of
#print axioms cx_inverse_flip
#print axioms cx_inverse_zero
#print axioms cx_inverse_single
#print axioms cx_hua_complement
#print axioms cx_hua_reciprocal
#print axioms cx_hua_identity
#print axioms cx_hua_resolve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
