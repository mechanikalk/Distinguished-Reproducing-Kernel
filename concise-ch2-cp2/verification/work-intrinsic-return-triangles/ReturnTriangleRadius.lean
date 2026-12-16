import ReturnTriangleBase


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

/-- The same complementary spread is attained at two pairs. -/
def tg_side (Q : X → X → Prop) (e : X) (b : Bool) (x y u v : X) :=
  ∃ t, Projective.spread Q e b x y t ∧ Projective.spread Q e b u v t

theorem tg_same_form (p : Spine Q e f o) (b : Bool)
    (m : Projective.pairing Q e x y a) (n : Projective.pairing Q e u v a) :
    ∀ z, Projective.form Q e b x y z ↔ Projective.form Q e b u v z := by
  intro z
  constructor
  · rintro ⟨d,c,l⟩
    obtain rfl := pair_unique p c m
    exact ⟨_,n,l⟩
  rintro ⟨d,c,l⟩
  obtain rfl := pair_unique p c n
  exact ⟨_,m,l⟩

/-- A compact spread from the origin calibrates both signed diagonals. -/
theorem tg_radius (s : Start Q e f o) (h : tg_side Q e true o x o u) :
    ∀ b z, Projective.form Q e b x x z ↔ Projective.form Q e b u u z := by
  have p := s.1.spine
  obtain ⟨t,tx,tu⟩ := h
  obtain ⟨_,_,fx,_⟩ := form_value p true x x
  obtain ⟨_,_,fu,_⟩ := form_value p true u u
  have l := (base_spread p s.from_contact fx).mp tx
  have r := (base_spread p s.from_contact fu).mp tu
  have nz := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr l) p.unit).2
  obtain rfl := p.cancel_right nz l r
  obtain ⟨_,_,x1,_⟩ := pair_value p x x
  obtain ⟨_,_,u1,_⟩ := pair_value p u u
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin (nx_plus p x1 fx) (nx_plus p u1 fu)
  exact fun b => tg_same_form p b (eq ▸ x1) u1

theorem tg_same_denom (s : Start Q e f o) (b : Bool)
    (l : tg_side Q e true o x o u) (r : tg_side Q e true o y o v) :
    ∀ z, Projective.denom Q e b x y z ↔ Projective.denom Q e b u v z := by
  intro z
  constructor
  · rintro ⟨_,a,_,c,k⟩
    exact ⟨_,(tg_radius s l b _).mp a,_,(tg_radius s r b _).mp c,k⟩
  rintro ⟨_,a,_,c,k⟩
  exact ⟨_,(tg_radius s l b _).mpr a,_,(tg_radius s r b _).mpr c,k⟩

#print axioms tg_side
#print axioms tg_same_form
#print axioms tg_radius
#print axioms tg_same_denom
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
