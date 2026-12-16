import ReturnBareLiteral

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
/-- Multiplication is the action from the unit, extended by zero. -/
def ls_mul (Q : X → X → Prop) (e o a x y : X) :=
  (a=o ∧ y=o) ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ H x y

/-- Run the chosen action backwards from the unit. -/
def ls_inverse (Q : X → X → Prop) (e a b : X) :=
  ∃ H J, pmv_pair Q H J ∧ H e a ∧ H b e

/-- Run the partner backwards from the unit. -/
def ls_star (Q : X → X → Prop) (e o a b : X) :=
  (a=o ∧ b=o) ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ J b e

theorem ls_ok (w : ls_marked Q e o f M D) : ent_datum Q :=
  sgl_iff.mp (sgl_literal.mp (ls_input.mp ⟨e,o,M,f,D,w⟩))

theorem ls_mul_iff (w : ls_marked Q e o f M D) (ra : Radial Q e a) (rx : Radial Q e x) :
    ls_mul Q e o a x y ↔ ent_mul (ent_kernel Q e) e a x y := by
  have base := ls_base w
  constructor
  · rintro (⟨rfl,rfl⟩|⟨H,J,p,ea,xy⟩)
    · exact ent_zero_mul base x
    obtain ⟨b,be⟩ := p.2.1.2.1 e
    exact (ent_action base (ls_ok w) ((cpx_pairs base).1 _ _ p) ea be xy rx).2
  intro mul
  rcases sgl_reach (sgl_required base) a ra with rfl|⟨H,J,p,ea⟩
  · exact .inl ⟨rfl,ent_times_unique base mul (ent_zero_mul base x)⟩
  obtain ⟨b,be⟩ := p.2.1.2.1 e
  obtain ⟨z,xz⟩ := p.1.1 x
  have eq := ent_times_unique base mul
    (ent_action base (ls_ok w) ((cpx_pairs base).1 _ _ p) ea be xz rx).2
  exact .inr ⟨H,J,p,ea,eq.symm ▸ xz⟩

theorem ls_star_iff (w : ls_marked Q e o f M D) (ra : Radial Q e a) :
    ls_star Q e o a b ↔ ent_kernel Q e a e b := by
  have base := ls_base w
  have zero := (ent_normal base).2.2.2
  constructor
  · rintro (⟨rfl,rfl⟩|⟨H,J,p,ea,be⟩)
    · exact (zero _ _).mpr (ent_void base (ent_facts base).1)
    exact (ent_action base (ls_ok w) ((cpx_pairs base).1 _ _ p) ea be ea (.inl rfl)).1
  intro star
  rcases sgl_reach (sgl_required base) a ra with rfl|⟨H,J,p,ea⟩
  · exact .inl ⟨rfl,ent_unique base star ((zero _ _).mpr (ent_void base (ent_facts base).1))⟩
  obtain ⟨c,ce⟩ := p.2.1.2.1 e
  have eq := ent_unique base star
    (ent_action base (ls_ok w) ((cpx_pairs base).1 _ _ p) ea ce ea (.inl rfl)).1
  exact .inr ⟨H,J,p,ea,eq.symm ▸ ce⟩

theorem ls_product (w : ls_marked Q e o f M D) (ra : Radial Q e a) (rx : Radial Q e x) :
    ∃ y, Radial Q e y ∧ ls_mul Q e o a x y ∧ ∀ z, ls_mul Q e o a x z → z=y := by
  obtain ⟨y,ry,m,pin⟩ := ent_product (ls_base w) (ls_ok w) ra rx
  exact ⟨y,ry,(ls_mul_iff w ra rx).mpr m,fun _ h => pin _ ((ls_mul_iff w ra rx).mp h)⟩

theorem ls_mul_unique (w : ls_marked Q e o f M D) (ra : Radial Q e a) (rx : Radial Q e x)
    (m : ls_mul Q e o a x y) (n : ls_mul Q e o a x z) : y=z :=
  ent_times_unique (ls_base w) ((ls_mul_iff w ra rx).mp m) ((ls_mul_iff w ra rx).mp n)

theorem ls_star_unique (w : ls_marked Q e o f M D) (ra : Radial Q e a)
    (m : ls_star Q e o a x) (n : ls_star Q e o a y) : x=y :=
  ent_unique (ls_base w) ((ls_star_iff w ra).mp m) ((ls_star_iff w ra).mp n)

theorem ls_star_reverse (w : ls_marked Q e o f M D) (m : ls_star Q e o a b) :
    ls_star Q e o b a := by
  rcases m with ⟨rfl,rfl⟩|⟨H,J,p,ea,be⟩
  · exact .inl ⟨rfl,rfl⟩
  have r := (cpx_pairs (ls_base w)).1 _ _ p
  exact .inr ⟨_,_,pmv_of (rb_shift_back (sc_swap w.1 r)),be,ea⟩

#print axioms ls_mul
#print axioms ls_inverse
#print axioms ls_star
#print axioms ls_ok
#print axioms ls_mul_iff
#print axioms ls_star_iff
#print axioms ls_product
#print axioms ls_mul_unique
#print axioms ls_star_unique
#print axioms ls_star_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
