import ReturnRigidInterchange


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

/-- A whole terminal step lands at the two marks. At most one
    of them can occur in that step from any one predecessor.
    With a loop at both marks, transitivity propagates this bound. -/
theorem rr_single (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (oo : Q o o) (xa : sx_quiet Q x a) (xb : sx_quiet Q x b) :
    SameRow Q a b := by
  obtain ⟨y,yy,bound⟩ := rr_last h neq fixed ee
  obtain ⟨_,r,ey⟩ := rr_orbit h neq fixed ee yy
  obtain ⟨_,s,ex⟩ := rr_orbit h neq fixed ee (rr_loops h neq fixed ee oo x)
  have d := rr_compose r.flip s
  obtain ⟨u,ua⟩ := d.right a
  obtain ⟨v,vb⟩ := d.right b
  have yu := rr_quiet d.flip ⟨e,ey,ex⟩ ua xa
  have yv := rr_quiet d.flip ⟨e,ey,ex⟩ vb xb
  rcases bound _ yu with eu|ou <;> rcases bound _ yv with ev|ov
  · subst u
    subst v
    exact d.same_row ua vb
  · subst u
    subst v
    exact (rr_exclusive h neq fixed ee oo yu yv).elim
  · subst u
    subst v
    exact (rr_exclusive h neq fixed ee oo yv yu).elim
  subst u
  subst v
  exact d.same_row ua vb

theorem rr_quiet_row (sym : ∀ x y, Q x y → Q y x) (r : SameRow Q x y)
    (q : sx_quiet Q x t) : sx_quiet Q y t := by
  intro a ra ta
  rcases ra with eq|miss
  · subst a
    exact q x (.inl rfl) (sym _ _ ((r t).mpr (sym _ _ ta)))
  exact q a (.inr fun ⟨z,xz,az⟩ => miss ⟨z,(r z).mp xz,az⟩) ta

/-- Every angular layer is a single row, yet every layer is carried
    into itself by an exchange of the two different reference rows. -/
theorem rr_uniform (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (oo : Q o o) : False := by
  obtain ⟨S,r,hit,_⟩ := rr_layer h neq fixed ee
  have one := r (fun A => ∀ a b, A a → A b → SameRow Q a b)
    (fun _ _ => rr_single h neq fixed ee oo) (by
      rintro _ prev _ _ ⟨x,_,hx,xa⟩ ⟨y,_,hy,yb⟩
      exact rr_single h neq fixed ee oo (rr_quiet_row h.1 (prev x y hx hy) xa) yb)
  obtain ⟨D,d,eo⟩ := rr_swap h neq fixed ee oo
  obtain ⟨miss,axis,_⟩ := rr_axis h neq fixed ee
  have carry := r (fun A => ∀ a b, D a b → A a → A b) (by
    intro a b ab qa t rt
    have qb := rr_quiet d eo ab qa
    rcases axis t rt with eq|eq
    · subst t
      exact qb e (.inr fun ⟨z,oz,ez⟩ => miss ⟨z,ez,oz⟩)
    subst t
    exact qb o (.inl rfl)) (by
      rintro _ prev _ _ ab ⟨x,nx,hx,qx⟩
      obtain ⟨y,xy⟩ := d.left x
      exact ⟨y,fun ny => nx ((d.origin xy).mpr ny),prev x y xy hx,rr_quiet d xy ab qx⟩)
  exact miss ⟨e,ee,(one e o hit (carry e o eo hit) e).mp ee⟩

#print axioms rr_single
#print axioms rr_quiet_row
#print axioms rr_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
