import ReturnMeetTower

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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


/-- The transverse turn still passes all radial trials. No trials
are required of the other simultaneous actions. -/
def uc_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  (∀ x, Radial Q e x → ¬ M x x) ∧ co_turns Q e o

theorem uc_stage (g : uc_base Q e o G) : co_stage Q e o :=
  mt_stage g.1 g.2.1 (g.2.2.1 e (.inl rfl)) g.2.2.2

theorem uc_initial (g : uc_base Q e o G) : ct_axis Q e o :=
  mt_initial g.1 g.2.1 (g.2.2.1 e (.inl rfl)) g.2.2.2

theorem uc_step (g : uc_base Q e o G) : tr_step Q e o G :=
  gr_step g.1 g.2.1 (uc_initial g) g.2.2.2.1 g.2.2.1

theorem uc_angles (g : uc_base Q e o G) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  obtain ⟨_,_,_,_,_,test⟩ := g.2.2.2.2
  obtain ⟨_,_,r,se,ek,pin⟩ := co_ref test (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  exact co_one_time (uc_stage g) r se ek pin

theorem uc_away (g : uc_base Q e o G) (nx : ¬ Origin Q x) (q : sx_quiet Q e x) :
    ¬ Aligned Q e x := by
  have stage := uc_stage g
  have zero := stage.2.1
  have h := sx_graph g.1 zero (ex_live_e g.1 g.2.1)
  exact fun a => tr_away ((h.origin _).mp zero) (co_axes stage)
    (fun k => tr_self g.1 zero (uc_step g) ((sc_transfer h).mpr k))
    (fun z => nx ((h.origin _).mpr z)) ((sc_transfer h).mp q) ((aligned_change h _ _).mp a)

theorem uc_next (g : uc_base Q e o G) (ny : ¬ Origin Q y) (ey : Aligned Q e y)
    (yx : sx_quiet Q y x) : sx_quiet Q e x := by
  have stage := uc_stage g
  have zero := stage.2.1
  have s := sx_graph g.1 zero (ex_live_e g.1 g.2.1)
  exact (sc_transfer s).mpr ((ev_axis_quiet (co_axes stage)
    ((s.origin _).mp zero) ((aligned_change s _ _).mp ey)
    (fun z => ny ((s.origin _).mpr z)) x).mp ((sc_transfer s).mp yx))

#print axioms uc_base
#print axioms uc_stage
#print axioms uc_initial
#print axioms uc_step
#print axioms uc_angles
#print axioms uc_away
#print axioms uc_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

