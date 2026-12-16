import ReturnCompareRecord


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

/-- Close a set of self-adjoint readings under all its upper comparisons. -/
def mc_hull (Q : X → X → Prop) (e f : X) (U : X → Prop) (x : X) :=
  Adjoint Q e f x x ∧ ∀ b, lub_upper Q e f U b → NormBelow Q e f x b

/-- A bounded, inhabited fixed subset of this comparison operation. -/
def mc_state (Q : X → X → Prop) (e f : X) (U : X → Prop) :=
  (∃ x, U x) ∧ (∃ b, lub_upper Q e f U b) ∧ ∀ x, U x ↔ mc_hull Q e f U x

def mc_pos (Q : X → X → Prop) (e f o : X) (U : X → Prop) :=
  mc_state Q e f U ∧ U o

def mc_point (Q : X → X → Prop) (e f x z : X) := NormBelow Q e f z x

def mc_sum (Q : X → X → Prop) (e f : X) (U V : X → Prop) :=
  mc_hull Q e f (fun z => ∃ x y, U x ∧ V y ∧ Plus Q e f x y z)

theorem mc_left (s : Start Q e f o) (ay : Adjoint Q e f y y)
    (xy : NormBelow Q e f x y) : Adjoint Q e f x x := by
  obtain ⟨a,sa,xa⟩ := xy
  have p := s.1.spine
  exact norm_fixed_gap p (norm_square_fixed p sa) ay
    ((Seed.moves p.incidence p.moves).commute p.origin xa)

theorem mc_right (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (xy : NormBelow Q e f x y) : Adjoint Q e f y y := by
  obtain ⟨a,sa,xa⟩ := xy
  exact ax.add s.1.spine (norm_square_fixed s.1.spine sa) xa xa

theorem mc_fixed (u : mc_state Q e f U) (ux : U x) : Adjoint Q e f x x :=
  ((u.2.2 x).mp ux).1

theorem mc_down (s : Start Q e f o) (u : mc_state Q e f U)
    (uy : U y) (xy : NormBelow Q e f x y) : U x :=
  (u.2.2 x).mpr ⟨mc_left s (mc_fixed u uy) xy,fun b ub =>
    norm_trans s.1.spine s.from_contact xy (((u.2.2 y).mp uy).2 b ub)⟩

theorem mc_in (ax : Adjoint Q e f x x) (ux : U x) : mc_hull Q e f U x :=
  ⟨ax,fun _ ub => ub.2 x ux⟩

theorem mc_upper (fixed : ∀ x, U x → Adjoint Q e f x x) :
    lub_upper Q e f (mc_hull Q e f U) b ↔ lub_upper Q e f U b :=
  ⟨fun p => ⟨p.1,fun x ux => p.2 x (mc_in (fixed x ux) ux)⟩,
   fun p => ⟨p.1,fun _ hx => hx.2 _ p⟩⟩

theorem mc_close (_s : Start Q e f o) (fixed : ∀ x, U x → Adjoint Q e f x x)
    (pop : ∃ x, U x) (bound : ∃ b, lub_upper Q e f U b) :
    mc_state Q e f (mc_hull Q e f U) := by
  obtain ⟨a,ua⟩ := pop
  obtain ⟨b,ub⟩ := bound
  refine ⟨⟨a,mc_in (fixed a ua) ua⟩,⟨b,(mc_upper fixed).mpr ub⟩,?_⟩
  exact fun _ => ⟨fun hx => mc_in hx.1 hx,
    fun hx => ⟨hx.1,fun _ up => hx.2 _ ((mc_upper fixed).mpr up)⟩⟩

theorem mc_principal (s : Start Q e f o) (ax : Adjoint Q e f x x) :
    mc_state Q e f (mc_point Q e f x) := by
  have xx := norm_refl s.1.spine ax.1
  have up : lub_upper Q e f (mc_point Q e f x) x := ⟨ax,fun _ h => h⟩
  exact ⟨⟨x,xx⟩,⟨x,up⟩,fun _ => ⟨fun h => mc_in (mc_left s ax h) h,
    fun h => h.2 x up⟩⟩

#print axioms mc_hull
#print axioms mc_state
#print axioms mc_pos
#print axioms mc_point
#print axioms mc_sum
#print axioms mc_left
#print axioms mc_right
#print axioms mc_fixed
#print axioms mc_down
#print axioms mc_in
#print axioms mc_upper
#print axioms mc_close
#print axioms mc_principal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
