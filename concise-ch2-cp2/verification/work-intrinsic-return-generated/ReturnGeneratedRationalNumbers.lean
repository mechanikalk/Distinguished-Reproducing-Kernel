import ReturnGeneratedBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4500000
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


open Concise.FieldModel

open NativeIncidencePlane (Numeral)
open PencilMoves (cancel_factor)

variable {α β γ : Nat} {u₀ v₀ : Rational.Diff} {r₀ s₀ : Rational.Raw}

/-- Naturals are read by starting at the origin and adding the unit. -/
theorem ge_rat_num_single (p : Spine Q e f o) (hx : Numeral Q e f α x)
    (hy : Numeral Q e f α y) : x = y := by
  obtain ⟨_,_,_,one⟩ := Temperature.index_value p α
  exact (one _ hx).trans (one _ hy).symm

theorem ge_rat_num_fixed (p : Spine Q e f o) (hx : Numeral Q e f α x) :
    Adjoint Q e f x x := by
  obtain ⟨_,_,mk,one⟩ := Temperature.index_value p α
  obtain rfl := one _ hx
  exact mark_fixed p mk

theorem ge_rat_num_add (p : Spine Q e f o) (hx : Numeral Q e f α x)
    (hy : Numeral Q e f β y) : ∃ z, Numeral Q e f (α+β) z ∧ Plus Q e f x y z := by
  have m := Seed.moves p.incidence p.moves
  induction β generalizing y with
  | zero => exact ⟨x,hx,m.plus_zero (numeral_radial hx) hy⟩
  | succ β ih =>
    obtain ⟨_,prev,step⟩ := hy
    obtain ⟨z,hz,sum⟩ := ih prev
    obtain ⟨w,inc⟩ := m.sum_exists p.origin (b:=e) sum.1 (.inl rfl)
    exact ⟨w,⟨z,hz,inc⟩,add_chain p sum step inc⟩

theorem ge_rat_num_mul (p : Spine Q e f o) (hx : Numeral Q e f α x)
    (hy : Numeral Q e f β y) : ∃ z, Numeral Q e f (α*β) z ∧ Times Q e f x y z := by
  have rx := numeral_radial hx
  induction β generalizing y with
  | zero =>
    obtain rfl := p.pin hy
    exact ⟨_,p.origin,p.times_zero_right rx⟩
  | succ β ih =>
    obtain ⟨_,prev,step⟩ := hy
    obtain ⟨z,hz,prod⟩ := ih prev
    obtain ⟨w,hw,sum⟩ := ge_rat_num_add p hz hx
    obtain ⟨v,mul⟩ := p.product rx step.1
    have eq := p.incidence.single p.moves (p.left_dist step prod (p.unit_right rx) mul) sum
    exact ⟨w,hw,eq ▸ mul⟩

/-- A signed numerator (a,b) is represented by the solution of b+x=a. -/
def ge_rat_num (Q : X → X → Prop) (e f : X) (u₀ : Rational.Diff) (x : X) : Prop :=
  ∃ a b, Numeral Q e f u₀.a a ∧ Numeral Q e f u₀.b b ∧ Plus Q e f b x a

theorem ge_rat_num_total (p : Spine Q e f o) (u₀ : Rational.Diff) :
    ∃ x, ge_rat_num Q e f u₀ x := by
  obtain ⟨a,ha,ma,_⟩ := Temperature.index_value p u₀.a
  obtain ⟨b,hb,mb,_⟩ := Temperature.index_value p u₀.b
  obtain ⟨x,eq⟩ := (Seed.moves p.incidence p.moves).solve p.origin mb.radial ma.radial
  exact ⟨x,a,b,ha,hb,eq⟩

theorem ge_rat_num_axis (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x) :
    Radial Q e x := by
  obtain ⟨_,_,_,_,s⟩ := hx
  exact ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1

theorem ge_rat_num_equal (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x)
    (hy : ge_rat_num Q e f v₀ y) (h : u₀.bal v₀) : x=y := by
  obtain ⟨a,b,ha,hb,bx⟩ := hx
  obtain ⟨c,d,hc,hd,dy⟩ := hy
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,_,bd⟩ := ge_rat_num_add p hb hd
  obtain ⟨_,had,ad⟩ := ge_rat_num_add p ha hd
  obtain ⟨_,hbc,bc⟩ := ge_rat_num_add p hb hc
  have eq := ge_rat_num_single p (h ▸ had : Numeral Q e f (u₀.b+v₀.a) _) hbc
  have lhs := add_chain p (m.commute p.origin bx) bd ad
  have rhs := add_chain p (m.commute p.origin dy) (m.commute p.origin bd) (m.commute p.origin bc)
  exact m.cancel p.origin (eq ▸ m.commute p.origin lhs) (m.commute p.origin rhs)

theorem ge_rat_num_sum (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x)
    (hy : ge_rat_num Q e f v₀ y) (h : Plus Q e f x y z) :
    ge_rat_num Q e f (u₀+v₀) z := by
  obtain ⟨a,b,ha,hb,bx⟩ := hx
  obtain ⟨c,d,hc,hd,dy⟩ := hy
  obtain ⟨_,hac,ac⟩ := ge_rat_num_add p ha hc
  obtain ⟨_,hbd,bd⟩ := ge_rat_num_add p hb hd
  exact ⟨_,_,hac,hbd,p.plus_medial bd h bx dy ac⟩

theorem ge_rat_num_scale (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x)
    (hy : Numeral Q e f β y) (h : Times Q e f x y z) :
    ge_rat_num Q e f (u₀.scale β) z := by
  obtain ⟨a,b,ha,hb,bx⟩ := hx
  obtain ⟨_,hay,ay⟩ := ge_rat_num_mul p ha hy
  obtain ⟨_,hby,by'⟩ := ge_rat_num_mul p hb hy
  exact ⟨_,_,hay,hby,p.right_dist bx by' h ay⟩

#print axioms ge_rat_num_single
#print axioms ge_rat_num_fixed
#print axioms ge_rat_num_add
#print axioms ge_rat_num_mul
#print axioms ge_rat_num
#print axioms ge_rat_num_total
#print axioms ge_rat_num_axis
#print axioms ge_rat_num_equal
#print axioms ge_rat_num_sum
#print axioms ge_rat_num_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
