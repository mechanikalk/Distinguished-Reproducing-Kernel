import TrackOrbit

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

/-- The index records the number of positive steps, without selecting a
    representative at any stage. -/
def pi_at (Q : X → X → Prop) (e o d : X) : Nat → X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (fun x => SameRow Q x e)
    (fun _ s x => ∃ y, s y ∧ trq_move Q e o d y x)

theorem pi_orbit {j : Nat} (h : pi_at Q e o d j x) : trq_orbit Q e o d x := by
  induction j generalizing x with
  | zero => exact fun _ init _ => init x h
  | succ j ih =>
    obtain ⟨y,hy,yx⟩ := h
    exact trq_push (ih hy) yx

theorem pi_index (h : trq_orbit Q e o d x) : ∃ j, pi_at Q e o d j x := by
  refine h (fun y => ∃ j, pi_at Q e o d j y) (fun _ r => ⟨0,r⟩) ?_
  rintro y z ⟨j,hj⟩ yz
  exact ⟨j.succ,y,hj,yz⟩

theorem pi_total (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) (j : Nat) :
    ∃ x, pi_at Q e o d j x := by
  induction j with
  | zero => exact ⟨e,am_refl⟩
  | succ j ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,xy⟩ := trm_next w (trq_two w ee) (trq_grow w ee (pi_orbit hx)).1
    exact ⟨y,x,hx,xy⟩

theorem pi_same (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    {j : Nat} (a : pi_at Q e o d j x) (b : pi_at Q e o d j y) : SameRow Q x y := by
  induction j generalizing x y with
  | zero => exact am_trans a (am_rev b)
  | succ j ih =>
    obtain ⟨u,hu,ux⟩ := a
    obtain ⟨v,hv,vy⟩ := b
    exact (trm_rows w (trq_two w ee) ux vy).mp (ih hu hv)

theorem pi_order (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    {j k : Nat} (jk : j < k) (a : pi_at Q e o d j x) (b : pi_at Q e o d k y) :
    ro_less Q e o x y := by
  change j.succ ≤ k at jk
  induction jk generalizing y with
  | refl =>
    obtain ⟨u,hu,uy⟩ := b
    exact ro_lt_rows w ((trq_grow w ee (pi_orbit hu)).2.2 y uy) (pi_same w ee hu a) am_refl
  | step _ ih =>
    obtain ⟨u,hu,uy⟩ := b
    exact ro_trans w (ih hu) ((trq_grow w ee (pi_orbit hu)).2.2 y uy)

#print axioms pi_at
#print axioms pi_orbit
#print axioms pi_index
#print axioms pi_total
#print axioms pi_same
#print axioms pi_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
