import ReturnProdWindow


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

/-- The test only asks for one strictly interior, positive ceiling
    in one recovered compact frame. -/
def pm_local (K : X → X → X → Prop) (e : X) :=
  ∃ (Y : Type) (R : Y → Y → Prop) (E F O y : Y),
    cx_frame K e R E F O ∧ NormLess R E O y ∧ NormLess R E y E ∧
    ∀ B, mc_pos R E F O B → lub_upper R E F B y → mc_real R E F B

theorem pm_complete (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ A, mc_pos Q e f o A → mc_real Q e f A) ↔ lub_complete Q e f := by
  have p := s.1.spine
  constructor
  · intro all
    apply (lub_interval_iff h s).mpr
    intro U bounds pop
    have fixed := fun x ux => (bounds x ux).1
    have upper : lub_upper Q e f U e := ⟨adjoint_unit p,fun x ux => lub_le s (bounds x ux).2.2⟩
    have a := mc_close s fixed pop ⟨e,upper⟩
    obtain ⟨x,ux⟩ := pop
    have zero := mc_down s a (mc_in (fixed x ux) ux) (bounds x ux).2.1
    obtain ⟨y,fy,eq⟩ := all _ ⟨a,zero⟩
    have mem := (eq y).mpr (norm_refl p fy.1)
    exact ⟨y,⟨fy,fun z uz => (eq z).mp (mc_in (fixed z uz) uz)⟩,mem.2⟩
  intro complete U u
  obtain ⟨x,top,least⟩ := complete U (fun _ ux => mc_fixed u.1 ux) u.1.1 u.1.2.1
  have ux := (u.1.2.2 x).mpr ⟨top.1,least⟩
  exact ⟨x,top.1,fun z => ⟨top.2 z,mc_down s u.1 ux⟩⟩

theorem pm_frame (p : rf_solution Q e K L) (u : cx_frame K e R E F O)
    (oi : NormLess R E O I) :
    (∀ B, mc_pos R E F O B → lub_upper R E F B I → mc_real R E F B) ↔
      rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  have h := u.1
  have s := u.2.1
  have chain := (rv_frame p u).trans ((dy_equiv h s).trans (lim_equivalence h s))
  exact (pm_window h s oi).trans ((pm_complete h s).trans
    ((lub_split h s).trans (and_congr chain.symm Iff.rfl)))

theorem pm_local_iff (p : rf_solution Q e K L) :
    pm_local K e ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,u,oi,_,test⟩
    exact (pm_frame p u oi).mp test
  intro a
  obtain ⟨Y,R,E,F,O,u⟩ := cx_source p
  obtain ⟨i,_,oi,ie⟩ := lub_nest_half u.2.1
  exact ⟨Y,R,E,F,O,i,u,oi,ie,(pm_frame p u oi).mpr a⟩

theorem pm_local_closed (p : rf_solution Q e K L) : pm_local K e ↔ rv_closed K :=
  (pm_local_iff p).trans (rv_split p).symm

theorem pm_no_local {S : Nat → X → Prop} (j : cu_history K L e f o S) :
    ¬ pm_local K e :=
  fun test => (rv_gap_reject j.1 (rv_history j)).1 ((pm_local_iff j.2.2.2.1).mp test).1

/-- Given a solution representing every nonnegative cut in one positive
    window, exactly the same local test on a second solution characterizes
    transport of both tables and the recovered geometry. -/
theorem pm_class (p : rf_solution Q e K L) (q : rf_solution R E C D')
    (a : pm_local K e) : pm_local C E
    ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i) := by
  obtain ⟨returnK,logic⟩ := (pm_local_iff p).mp a
  have test := (rv_main q).trans (dy_tables p q ((rv_main p).mp returnK))
  exact (pm_local_iff q).trans
    ⟨fun b => test.mp b.1,fun g => ⟨test.mpr g,logic⟩⟩

#print axioms pm_local
#print axioms pm_complete
#print axioms pm_frame
#print axioms pm_local_iff
#print axioms pm_local_closed
#print axioms pm_no_local
#print axioms pm_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
