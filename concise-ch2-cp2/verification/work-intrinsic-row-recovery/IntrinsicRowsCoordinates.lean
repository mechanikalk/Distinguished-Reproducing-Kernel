import IntrinsicRowsBase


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

local notation "L" => Links K

theorem ir_axis_eq (ho : Origin L o) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t) (ra : Radial L e a) (rb : Radial L e b)
    (same : Same L e a b) : a=b := by
  rcases ax.1 a ⟨_,ra,fun _ => Iff.rfl⟩ with eq|pa
  · subst a
    rcases ax.1 b ⟨_,rb,fun _ => Iff.rfl⟩ with eq|pb
    · exact eq.symm
    obtain ⟨u,pu,bu⟩ := sx_hits pt et pb
    exact (ho u ((same u (ax.2 _ _ (pair_self K e) pu)).mpr bu)).elim
  obtain ⟨u,pu,au⟩ := sx_hits pt et pa
  have bu := (same u (ax.2 _ _ (pair_self K e) pu)).mp au
  have pb := sc_at ho ax (fun z => z u bu) ⟨_,rb,fun _ => Iff.rfl⟩
  exact (ax.2 a b pa pb).resolve_right fun no => no ⟨u,au,bu⟩

/-- Use a turn to read both coordinates on the same radial
    set. The coordinate witness is relational throughout. -/
def ir_coord (Q D : X → X → Prop) (e x : X) (p : X × X) :=
  Radial Q e p.1 ∧ Radial Q e p.2 ∧ Same Q e x p.1 ∧
    ∃ y, D x y ∧ Same Q e y p.2

theorem ir_coordinates (ho : Origin L o) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t) (fb : D f b) (d : Bridge L L D)
    (pb : Partner K e b) (sep : rl_detect L e f)
    (cov : ∀ x, ∃ a, Radial L e a ∧ Same L e x a) :
    (∀ x, ∃ p, ir_coord L D e x p) ∧
      ∀ x y p q, ir_coord L D e x p → ir_coord L D e y q → (SameRow L x y ↔ p=q) := by
  constructor
  · intro x
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨v,rv,xv⟩ := cov x
    obtain ⟨w,rw,uw⟩ := cov u
    exact ⟨(v,w),rv,rw,xv,u,xu,uw⟩
  rintro x y ⟨i,j⟩ ⟨k,l⟩ ⟨ri,rj,xi,u,xu,uj⟩ ⟨rk,rl,yk,v,yv,vl⟩
  constructor
  · intro row
    have xy : Same L f x y := fun t _ => row t
    have uv := (cm_partner_same pb u v).mp (d.same fb xu yv xy)
    have ik : i=k := ir_axis_eq ho ax pt et ri rk (fun t r =>
      (xi t r).symm.trans ((row t).trans (yk t r)))
    have jl : j=l := ir_axis_eq ho ax pt et rj rl (fun t r =>
      (uj t r).symm.trans ((uv t r).trans (vl t r)))
    cases ik
    cases jl
    rfl
  rintro eq
  cases eq
  apply sep x y (fun t r => (xi t r).trans (yk t r).symm)
  exact d.flip.same fb xu yv ((cm_partner_same pb u v).mpr
    (fun t r => (uj t r).trans (vl t r).symm))

#print axioms ir_axis_eq
#print axioms ir_coord
#print axioms ir_coordinates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
