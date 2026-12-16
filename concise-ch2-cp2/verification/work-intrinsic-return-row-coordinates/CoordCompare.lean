import CoordColumn
import PolarComparison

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

variable {plus minus times : Y → Y → Y}

/-- The other presentation is just a type and operations. Test its order
    by a nonzero square increment, with no imported order or field laws. -/
def cq_inc (O : Y) (plus times : Y → Y → Y) (A B : Y) :=
  ∃ Z, times Z Z ≠ O ∧ plus A (times Z Z) = B

def cq_bound (R : Y → Y → Prop) (T : Y → Prop) (B : Y) :=
  ∀ A, T A → ¬ R B A

def cq_sup (R : Y → Y → Prop) (T : Y → Prop) (B : Y) :=
  cq_bound R T B ∧ ∀ A, cq_bound R T A → ¬ R A B

def cq_whole (R : Y → Y → Prop) :=
  ∀ T : Y → Prop, (∃ A, T A) → (∃ B, cq_bound R T B) → ∃ B, cq_sup R T B

theorem cq_order (w : rw_marked Q e o f M D P)
    (h : pz_real Q e o O E plus minus times F) {A B : Y} (fx : F x A) (fy : F y B) :
    ro_less Q e o x y ↔ cq_inc O plus times A B := by
  obtain ⟨fo,_,front,back,real,op⟩ := h
  constructor
  · rintro ⟨a,⟨⟨z,sz,zz⟩,nz⟩,xa⟩
    obtain ⟨Z,fz⟩ := front _ ((tn_real w am_refl).mpr sz)
    have fa := (op _ _ _ _ fz fz).2.2.2 _ zz
    exact ⟨Z,fun r => nz ((op _ _ _ _ fa fo).1.mpr r),
      (op _ _ _ _ ((op _ _ _ _ fx fa).2.1 _ xa) fy).1.mp am_refl⟩
  rintro ⟨Z,nz,eq⟩
  obtain ⟨z,fz⟩ := back Z
  have sz := (tn_real w am_refl).mp (real _ _ fz)
  obtain ⟨a,zz,_⟩ := am_total w (am_star_axis w sz) z
  have fa := (op _ _ _ _ fz fz).2.2.2 _ zz
  obtain ⟨u,xu⟩ := (an_group w).reversible.total x a
  have uy := (op _ _ _ _ ((op _ _ _ _ fx fa).2.1 _ xu) fy).1.mpr eq
  exact ⟨a,⟨⟨z,sz,zz⟩,fun r => nz ((op _ _ _ _ fa fo).1.mp r)⟩,
    (ag_rows w am_refl am_refl uy).mp xu⟩

/-- An arithmetic comparison carries bounds and least bounds in both
    directions. The two predicates need only cover each other under F. -/
theorem cq_bounds_match (w : rw_marked Q e o f M D P)
    (h : pz_real Q e o O E plus minus times F) {T : Y → Prop}
    (left : ∀ x, S x → ∃ A, T A ∧ F x A) (right : ∀ A, T A → ∃ x, S x ∧ F x A)
    {A : Y} (fx : F x A) :
    (cq_upper Q e o S x ↔ cq_bound (cq_inc O plus times) T A) ∧
    (cq_lub Q e o S x ↔ cq_sup (cq_inc O plus times) T A) := by
  have bound {y : X} {B : Y} (fy : F y B) :
      cq_upper Q e o S y ↔ cq_bound (cq_inc O plus times) T B := by
    constructor
    · intro u C t l
      obtain ⟨z,sz,fz⟩ := right C t
      exact u.2 _ sz ((cq_order w h fy fz).mpr l)
    intro u
    refine ⟨(tn_real w am_refl).mp (h.2.2.2.2.1 _ _ fy),?_⟩
    intro z sz l
    obtain ⟨C,t,fz⟩ := left z sz
    exact u _ t ((cq_order w h fy fz).mp l)
  refine ⟨bound fx,?_⟩
  constructor
  · rintro ⟨u,v⟩
    refine ⟨(bound fx).mp u,?_⟩
    intro B b l
    obtain ⟨y,fy⟩ := h.2.2.2.1 B
    exact v _ ((bound fy).mpr b) ((cq_order w h fy fx).mpr l)
  rintro ⟨u,v⟩
  refine ⟨(bound fx).mpr u,?_⟩
  intro y b l
  obtain ⟨B,fy⟩ := h.2.2.1 y ((tn_real w am_refl).mpr b.1)
  exact v _ ((bound fy).mp b) ((cq_order w h fy fx).mp l)

/-- This theorem compares a property of presentations in a common
    language. It makes no assumption that either presentation is complete. -/
theorem cq_transfer (w : rw_marked Q e o f M D P)
    (h : pz_real Q e o O E plus minus times F) :
    cq_complete Q e o ↔ cq_whole (cq_inc O plus times) := by
  have front : ∀ x, am_star Q e o x x → ∃ A, F x A :=
    fun _ sx => h.2.2.1 _ ((tn_real w am_refl).mpr sx)
  have back := h.2.2.2.1
  constructor
  · rintro all T ⟨A,t⟩ ⟨B,b⟩
    let U := fun x => ∃ C, T C ∧ F x C
    have left : ∀ x, U x → ∃ C, T C ∧ F x C := fun _ u => u
    have right : ∀ C, T C → ∃ x, U x ∧ F x C := by
      intro C u
      obtain ⟨x,fx⟩ := back C
      exact ⟨x,⟨C,u,fx⟩,fx⟩
    have re : ∀ x, U x → am_star Q e o x x := by
      rintro x ⟨C,_,fx⟩
      exact (tn_real w am_refl).mp (h.2.2.2.2.1 _ _ fx)
    obtain ⟨x,u,_⟩ := right _ t
    obtain ⟨y,fy⟩ := back B
    obtain ⟨z,s⟩ := all U re ⟨x,u⟩ ⟨y,(cq_bounds_match w h left right fy).1.mpr b⟩
    obtain ⟨C,fz⟩ := front z s.1.1
    exact ⟨C,(cq_bounds_match w h left right fz).2.mp s⟩
  rintro all U re ⟨x,u⟩ ⟨y,b⟩
  let T := fun A => ∃ z, U z ∧ F z A
  have left : ∀ z, U z → ∃ A, T A ∧ F z A := by
    intro z v
    obtain ⟨A,fz⟩ := front _ (re z v)
    exact ⟨A,⟨z,v,fz⟩,fz⟩
  have right : ∀ A, T A → ∃ z, U z ∧ F z A := fun _ t => t
  obtain ⟨A,t,_⟩ := left _ u
  obtain ⟨B,fy⟩ := front _ b.1
  obtain ⟨C,s⟩ := all T ⟨A,t⟩ ⟨B,(cq_bounds_match w h left right fy).1.mp b⟩
  obtain ⟨z,fz⟩ := back C
  exact ⟨z,(cq_bounds_match w h left right fz).2.mpr s⟩

#print axioms cq_inc
#print axioms cq_bound
#print axioms cq_sup
#print axioms cq_whole
#print axioms cq_order
#print axioms cq_bounds_match
#print axioms cq_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
