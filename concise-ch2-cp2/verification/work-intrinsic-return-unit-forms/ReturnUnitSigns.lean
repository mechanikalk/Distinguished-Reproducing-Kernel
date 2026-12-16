import ReturnPureBack
import ReturnHomogeneousSlots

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

/-- The signs are the square roots of the recovered multiplicative unit. -/
abbrev mg_side (Q : X → X → Prop) (e f : X) := Subtype (fun z => Times Q e f z z e)

def mg_sign (Q : X → X → Prop) (e f : X) (s : mg_side Q e f) (a b u : X) :=
  ∃ t, Times Q e f s.val b t ∧ Plus Q e f a t u

theorem mg_cases (p : Spine Q e f o) (s : mg_side Q e f) :
    s.val = e ∨ Plus Q e f e s.val o :=
  (uc_sign p s.property).imp id ((Seed.moves p.incidence p.moves).commute p.origin)

/-- The two signs are distinct by anisotropy. The root equation alone
    exhausts the possibilities, even before imposing commutativity. -/
theorem mg_sides_spine (p : Spine Q e f o) :
    ∃ l r : mg_side Q e f, l.val=e ∧ Plus Q e f e r.val o ∧ l ≠ r ∧
      ∀ z : mg_side Q e f, z=l ∨ z=r := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨m,neg⟩ := ops.solve p.origin (a := e) (.inl rfl) (zero_axis p.origin)
  obtain ⟨sq,ne⟩ := joint_degree_minus p neg
  refine ⟨⟨e,p.unit_left (.inl rfl)⟩,⟨m,sq⟩,rfl,neg,?_,?_⟩
  · exact fun eq => ne (congrArg Subtype.val eq.symm)
  intro z
  exact (mg_cases p z).imp (fun h => Subtype.ext h)
    (fun h => Subtype.ext (ops.cancel p.origin h neg))

theorem mg_sides (s : Start Q e f o) :
    ∃ l r : mg_side Q e f, l.val=e ∧ Plus Q e f e r.val o ∧ l ≠ r ∧
      ∀ z : mg_side Q e f, z=l ∨ z=r := mg_sides_spine s.1.spine

variable {s : mg_side Q e f}

theorem mg_pos (p : Spine Q e f o) (h : s.val = e) :
    mg_sign Q e f s a b u ↔ Plus Q e f a b u := by
  constructor
  · rintro ⟨t,m,l⟩
    have rb := (product_axes m).2
    have mb := Eq.mp (congrArg (fun z => Times Q e f z b t) h) m
    have eq := p.incidence.rays.single mb (p.unit_left rb)
    exact eq ▸ l
  intro l
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr l).2.1
  exact ⟨b,Eq.mpr (congrArg (fun z => Times Q e f z b b) h) (p.unit_left rb),l⟩

theorem mg_neg (p : Spine Q e f o) (h : Plus Q e f e s.val o) :
    mg_sign Q e f s a b u ↔ Plus Q e f b u a := by
  have ops := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨t,m,l⟩
    have rb := (product_axes m).2
    have neg := p.right_dist h (p.unit_left rb) m (p.times_zero_left rb)
    exact ops.commute p.origin (undo_sum p l (ops.commute p.origin neg))
  intro l
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr l).1
  obtain ⟨t,m⟩ := p.product (product_axes s.property).1 rb
  have neg := p.right_dist h (p.unit_left rb) m (p.times_zero_left rb)
  exact ⟨t,m,undo_sum p (ops.commute p.origin l) neg⟩

theorem mg_sign_value (p : Spine Q e f o) (s : mg_side Q e f)
    (ra : Radial Q e a) (rb : Radial Q e b) :
    ∃ u, Radial Q e u ∧ mg_sign Q e f s a b u := by
  obtain ⟨t,m⟩ := p.product (product_axes s.property).1 rb
  obtain ⟨u,h⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ra (product_axis m)
  exact ⟨u,h.1,t,m,h⟩

theorem mg_sign_unique (p : Spine Q e f o) (l : mg_sign Q e f s a b u)
    (r : mg_sign Q e f s a b v) : u=v := by
  obtain ⟨_,m,h⟩ := l
  obtain ⟨_,n,k⟩ := r
  obtain rfl := p.incidence.rays.single m n
  exact (Seed.moves p.incidence p.moves).single p.origin h k

theorem mg_sign_adj (p : Spine Q e f o) (ac : Adjoint Q e f a c) (bd : Adjoint Q e f b d)
    (l : mg_sign Q e f s a b u) (r : mg_sign Q e f s c d v) : Adjoint Q e f u v := by
  rcases mg_cases p s with h|h
  · exact ac.add p bd ((mg_pos p h).mp l) ((mg_pos p h).mp r)
  have bu := (mg_neg p h).mp l
  have ru := ((p.incidence.projective_plus p.moves _ _ _).mpr bu).2.1
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨z,uz⟩ := adjoint_exists p ru
  obtain ⟨t,dt⟩ := ops.sum_exists p.origin bd.1 uz.1
  obtain rfl := adjoint_unique p (bd.add p uz bu dt) ac
  exact (ops.cancel p.origin dt ((mg_neg p h).mp r)) ▸ uz

theorem mg_sign_mul (p : Spine Q e f o) (l : mg_sign Q e f s a b u)
    (ka : Times Q e f k a c) (kb : Times Q e f k b d) (ku : Times Q e f k u v) :
    mg_sign Q e f s c d v := by
  rcases mg_cases p s with h|h
  · exact (mg_pos p h).mpr (p.left_dist ((mg_pos p h).mp l) ka kb ku)
  exact (mg_neg p h).mpr (p.left_dist ((mg_neg p h).mp l) kb ku ka)

theorem mg_sign_add (p : Spine Q e f o) (l : mg_sign Q e f s a b u)
    (r : mg_sign Q e f s c d v) (ac : Plus Q e f a c x) (bd : Plus Q e f b d y)
    (uv : Plus Q e f u v w) : mg_sign Q e f s x y w := by
  rcases mg_cases p s with h|h
  · exact (mg_pos p h).mpr (p.plus_medial ac bd ((mg_pos p h).mp l) ((mg_pos p h).mp r) uv)
  exact (mg_neg p h).mpr (p.plus_medial bd uv ((mg_neg p h).mp l) ((mg_neg p h).mp r) ac)

#print axioms mg_side
#print axioms mg_sign
#print axioms mg_cases
#print axioms mg_sides_spine
#print axioms mg_sides
#print axioms mg_pos
#print axioms mg_neg
#print axioms mg_sign_value
#print axioms mg_sign_unique
#print axioms mg_sign_adj
#print axioms mg_sign_mul
#print axioms mg_sign_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
