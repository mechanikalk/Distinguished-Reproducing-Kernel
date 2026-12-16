import PairCell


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

/-- The paired readings of a cube root can be assembled without
    a pre-existing field of scalar labels. -/
theorem pp_root (r : ReturnsAt K e f o) (h : script_sign_history K)
    (xy : K x y d) : ∃ a s t,
      K a e s ∧ K e a t ∧ Times (Links K) e f s s d := by
  obtain ⟨p,_,ab,ag⟩ := geometry r
  obtain ⟨u,form,cube⟩ := (ag _ _ _).mp xy
  obtain ⟨_,_,step⟩ := form
  obtain ⟨b,bb⟩ := (script_sign_squares_iff r).mp
    ((script_sign_history_iff r).mp h) u ((p.incidence.projective_plus p.moves _ _ _).mp step).1
  have rb := (product_axes bb).1
  obtain ⟨c,cb⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) rb
  have pc := (p.incidence.projective_plus p.moves _ _ _).mpr cb
  obtain ⟨s,ce⟩ := Escape.table_value r c e
  obtain ⟨t,ec⟩ := Escape.table_value r e c
  have bs := Range.returned_form r ce
    (show Projective.form (Links K) e true c e b from ⟨_,p.unit_pair pc.2.1,pc⟩)
  exact ⟨c,s,t,ce,ec,cube_product p ab bb bs bs cube⟩

/-- The same inputs can be reversed. Comparing their labels measures
    the square of the first label, because reversal supplies its adjoint. -/
theorem pp_square (r : ReturnsAt K e f o) (ab : K a b x) (ba : K b a y)
    (sq : Times (Links K) e f x x d) : ∃ u, K x y u ∧ K d e u := by
  have p := r.spine
  obtain ⟨u,k⟩ := Escape.table_value r x y
  have back := Cycle.flip r ba ab
  exact ⟨u,k,Range.copy_entry r k (line_pair p back.1 back sq) (p.unit_pair (product_axis sq))⟩

/-- Select the diagonal construction by comparing emitted labels.
    No equality test is needed on arbitrary input points. -/
theorem pp_refine (r : ReturnsAt K e f o) (h : script_sign_history K)
    (xy : K x y d) : ∃ a b s t, K a b s ∧ K b a t ∧
      Times (Links K) e f s s d ∧ (x=y → a=b) := by
  obtain ⟨v,xx⟩ := Escape.table_value r x x
  rcases axis_split r.spine (lg_radial r.2 xy) (lg_radial r.2 xx) with dv|ne
  · subst v
    have ladder := ((positive_joint_iff r).mp ((script_sign_history_iff r).mp h)).2
    obtain ⟨a,t,u,aa,tt,de⟩ := ladder x d xx
    exact ⟨a,a,t,t,aa,aa,(positive_step r xx aa).mp ⟨u,tt,de⟩,fun _ => rfl⟩
  obtain ⟨a,s,t,ae,ea,sq⟩ := pp_root r h xy
  refine ⟨a,e,s,t,ae,ea,sq,?_⟩
  rintro rfl
  exact (ne (datum_functional r.datum _ _ _ _ xy xx)).elim

theorem pp_iff (r : ReturnsAt K e f o) : pp_cells K e ↔ script_sign_history K := by
  refine ⟨pp_history r,?_⟩
  intro h x y d xy
  obtain ⟨a,b,s,t,ab,ba,sq,eq⟩ := pp_refine r h xy
  obtain ⟨u,st,de⟩ := pp_square r ab ba sq
  exact ⟨a,b,s,t,u,ab,ba,st,de,eq⟩

#print axioms pp_root
#print axioms pp_square
#print axioms pp_refine
#print axioms pp_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
