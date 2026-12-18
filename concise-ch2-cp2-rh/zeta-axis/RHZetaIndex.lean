import RHNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {j' k' n' m' : Nat}

/-- External index for the internal successor relation. No
    representative function and no quotient type are required. -/
def CountAt (Q : X → X → Prop) (e o : X) (n : Nat) : X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (fun x => SameRow Q x o)
    (fun _ prev x => ∃ y, prev y ∧ IntrinsicSum Q y e x) n

theorem zeta_total (w : rw_marked Q e o f M D P) (n : Nat) :
    ∃ x, CountAt Q e o n x := by
  induction n with
  | zero => exact ⟨o,am_refl⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,ab⟩ := (an_group w).reversible.toProbeSum.total a e
    exact ⟨b,a,ha,ab⟩

theorem zeta_count (named : CountAt Q e o n' x) : rc_count Q e o x := by
  induction n' generalizing x with
  | zero => exact rc_null named
  | succ n ih =>
    obtain ⟨y,hy,yx⟩ := named
    exact rc_succ (ih hy) yx

theorem zeta_live (w : rw_marked Q e o f M D P) (named : CountAt Q e o n'.succ x) :
    ro_positive Q e o x := by
  obtain ⟨a,ha,ax⟩ := named
  exact ro_rise w (roc_nonnegative w (zeta_count ha)) (ro_unit w) ax

theorem zeta_move (w : rw_marked Q e o f M D P) (named : CountAt Q e o n' x)
    (same : SameRow Q x y) : CountAt Q e o n' y := by
  cases n' with
  | zero => exact am_trans (am_rev same) named
  | succ n =>
    obtain ⟨a,ha,ax⟩ := named
    exact ⟨a,ha,(ag_rows w am_refl am_refl same).mp ax⟩

theorem zeta_unique (w : rw_marked Q e o f M D P)
    (hx : CountAt Q e o n' x) (hy : CountAt Q e o n' y) : SameRow Q x y := by
  induction n' generalizing x y with
  | zero => exact am_trans hx (am_rev hy)
  | succ n ih =>
    obtain ⟨a,ha,ax⟩ := hx
    obtain ⟨b,hb,by'⟩ := hy
    exact (an_group w).single ((ag_rows w (ih ha hb) am_refl am_refl).mp ax) by'

/-- An index is shared exactly when the two comparison rows agree. -/
theorem zeta_index (w : rw_marked Q e o f M D P) (hx : CountAt Q e o n' x) (hy : CountAt Q e o m' y) :
    SameRow Q x y ↔ n' = m' := by
  constructor
  · intro same
    induction n' generalizing m' x y with
    | zero =>
      cases m' with
      | zero => exact rfl
      | succ m => exact False.elim ((zeta_live w hy).2 (am_trans (am_rev same) hx))
    | succ n ih =>
      cases m' with
      | zero => exact False.elim ((zeta_live w hx).2 (am_trans same hy))
      | succ m =>
        obtain ⟨a,ha,ax⟩ := hx
        obtain ⟨b,hb,by'⟩ := hy
        exact congrArg Nat.succ (ih ha hb (rc_injective w ax by' same))
  rintro rfl
  exact zeta_unique w hx hy

#print axioms CountAt
#print axioms zeta_total
#print axioms zeta_count
#print axioms zeta_live
#print axioms zeta_move
#print axioms zeta_unique
#print axioms zeta_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
