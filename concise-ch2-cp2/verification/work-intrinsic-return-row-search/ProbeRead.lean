import ProbeSample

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput
variable {τ : Nat → Bool}

theorem pg_exists (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (τ : Nat → Bool) (j : Nat) :
    ∃ x, pg_sample Q e o d K L τ j x := by
  obtain ⟨a,b,p⟩ := pg_total w read ee j
  rcases pg_test τ j with yes|no
  · exact ⟨b,a,b,p,.inr ⟨yes,am_refl⟩⟩
  exact ⟨a,a,b,p,.inl ⟨no,am_refl⟩⟩

theorem pg_move {j : Nat} (p : pg_sample Q e o d K L τ j x) (r : SameRow Q x y) :
    pg_sample Q e o d K L τ j y := by
  obtain ⟨a,b,h,l|u⟩ := p
  · exact ⟨a,b,h,.inl ⟨l.1,am_trans l.2 r⟩⟩
  exact ⟨a,b,h,.inr ⟨u.1,am_trans u.2 r⟩⟩

theorem pg_same (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) {j : Nat}
    (p : pg_sample Q e o d K L τ j x) (q : pg_sample Q e o d K L τ j y) :
    SameRow Q x y := by
  obtain ⟨a,b,h,l⟩ := p
  obtain ⟨u,v,g,r⟩ := q
  have t := pg_agree w read ee h g
  rcases l with ⟨neg,ax⟩|⟨yes,bx⟩ <;> rcases r with ⟨no,uy⟩|⟨pos,vy⟩
  · exact am_trans (am_rev ax) (am_trans t.1 uy)
  · exact False.elim (neg pos)
  · exact False.elim (no yes)
  exact am_trans (am_rev bx) (am_trans t.2 vy)

theorem pg_location (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (dc : cq_cube Q e o d c)
    {j : Nat} (p : pg_sample Q e o d K L τ j x) :
    ro_positive Q e o x ∧ ro_less Q e o x c ∧
      (ro_less Q e o d x ↔ pg_seen τ j) ∧ (ro_less Q e o x d ↔ ¬ pg_seen τ j) := by
  obtain ⟨a,b,h,l⟩ := p
  obtain ⟨pa,pb,ad,db,bc⟩ := pg_bounds w read ee dc h
  rcases l with ⟨no,ax⟩|⟨yes,bx⟩
  · have xd := ro_lt_rows w ad ax am_refl
    exact ⟨ro_pos_transfer w pa ax,ro_trans w xd (pc_two_lt w ee dc),
      ⟨fun lt => False.elim (ro_reverse w xd lt),fun hit => False.elim (no hit)⟩,
      ⟨fun _ => no,fun _ => xd⟩⟩
  have dx := ro_lt_rows w db am_refl bx
  exact ⟨ro_pos_transfer w pb bx,ro_lt_rows w bc bx am_refl,⟨fun _ => yes,fun _ => dx⟩,
    ⟨fun lt => False.elim (ro_reverse w dx lt),fun no => False.elim (no yes)⟩⟩

theorem pg_order (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) {j k : Nat} (jk : j < k)
    (p : pg_sample Q e o d K L τ j x) (q : pg_sample Q e o d K L τ k y) :
    ro_less Q e o x y := by
  obtain ⟨a,b,h,l⟩ := p
  obtain ⟨u,v,g,r⟩ := q
  have t := pg_strict w read ee jk h g
  rcases l with ⟨_,ax⟩|⟨yes,bx⟩ <;> rcases r with ⟨no,uy⟩|⟨_,vy⟩
  · exact ro_lt_rows w t.1 ax uy
  · obtain ⟨c,dc⟩ := cq_eval w (trq_two w ee)
    exact ro_lt_rows w (ro_trans w (pg_bounds w read ee dc h).2.2.1
      (pg_bounds w read ee dc g).2.2.2.1) ax vy
  · exact False.elim (no (pg_expand (Nat.le_of_lt jk) yes))
  exact ro_lt_rows w t.2 bx vy

theorem pg_cross (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (τ : Nat → Bool) :
    (∃ x, pg_range Q e o d K L τ x ∧ ro_less Q e o d x) ↔ pg_hit τ := by
  obtain ⟨c,dc⟩ := cq_eval w (trq_two w ee)
  constructor
  · rintro ⟨x,⟨j,p⟩,dx⟩
    exact pg_found ((pg_location w read ee dc p).2.2.1.mp dx)
  rintro ⟨j,h⟩
  obtain ⟨x,p⟩ := pg_exists w read ee τ j
  exact ⟨x,⟨j,p⟩,(pg_location w read ee dc p).2.2.1.mpr ⟨j,Nat.le_refl _,h⟩⟩

#print axioms pg_exists
#print axioms pg_move
#print axioms pg_same
#print axioms pg_location
#print axioms pg_order
#print axioms pg_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
