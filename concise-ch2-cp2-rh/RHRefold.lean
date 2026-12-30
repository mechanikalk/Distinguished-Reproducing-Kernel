import RHReapply

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {R : X → X → Prop} {K L U V : X → X → X → Prop}
variable {Z T W : Prop} {B : OnFrame}

open OrbitPlane.Polar

/-- Return to the original source on the compact flag presentation.
    All observable entries use the very same table and naming map. -/
theorem frame_chart (X : Type) (K : X → X → X → Prop) (e : X)
    (Y : Type) (R : Y → Y → Prop) (a b c : Y) (F : Y → X)
    (chart : Presented K e R a b c F) :
    Incidence R a b ∧ Movements R a ∧ Planar R a b ∧ OrbitPlane.Step R a b c ∧
    Abelian R a b ∧ Start R a b c ∧ DualTests R a b c ∧
    MotionSketch R a b c ∧ MotionCore R a b c ∧ DistinctAxis R a ∧
    ExchangeAxes R a b ∧ Direction.Homogeneous R a ∧ Contact R a b ∧ Direction.PlaneData R a b ∧
    Datum (Table K F) a b c ∧ ReturnsAt (Table K F) a b c ∧ OrbitSource (Table K F) a b c ∧
    ProbeFrame (Table K F) a b c ∧ IntrinsicChart (Table K F) a b c := by
  have draw := chart.2.2.1
  have p := draw.spine
  have anc := p.step_iff.mp draw.2.2.2.1
  have plane := planar_iff.mp draw.plane
  have panel := (plane.mobile p.origin).panel
  have ab : Abelian R a b := fun {_ _ _} h => panel.drawing_comm h
  have st : Start R a b c := by
    obtain ⟨_,_,z,_,neg,hit⟩ := anc
    exact ⟨weak_sketch_iff.mpr p,(commute_abelian p).mpr ab,
      (contact_iff p).mpr ⟨_,_,z,neg,hit⟩⟩
  have tests := dual_tests_start.mpr st
  have ag := chart.2.2.2
  have back := fun x y z => (ag x y z).symm
  have edge : Equivalent R (KernelEdges (Table K F)) := fun x y =>
    (dual_edges p anc ab x y).trans ⟨au_edges ag,au_edges back⟩
  have old : Datum (Table K F) a b c := dual_tests_datum.mpr ⟨move_tests tests edge,
    fun x y z => (back x y z).trans (edge.dual a true x y z)⟩
  have ret := datum_returns_at old
  obtain ⟨pf,sep,box,path,within,full⟩ := joint_height_iff.mpr ret
  have intrinsic := (joint_height_recovery pf sep box path within full).1
  have mot := motion_converse p
  exact ⟨p.incidence,p.moves,draw.plane,draw.2.2.2.1,ab,st,tests,mot,mot.toMotionCore,
    mot.distinct,draw.2.1,draw.2.2.1,draw.2.2.2.2,plane,old,ret,ret.source,pf,intrinsic⟩

/-- Recover the starting roster from a record at any depth, after a
    further history. The final tables need no prior validity proof. -/
theorem fold_after (h : FoldDepth Z B W) (path : hs_course K L W U V T)
    (stored : hs_member U V T) : Z :=
  fold_extract h (hs_course_read path (hs_member_read stored))

/-- A single record on the displayed tables restarts the applications
    at any depth and carries every other depth into every later state. -/
def Refolds (Z : Prop) (B : OnFrame) : Prop :=
  ∀ S, FoldDepth Z B S → Reapplied S B ∧
    ∀ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      hs_member K L (S ∧ ObservedPair Q e K L) →
      ∀ W U V T, hs_course K L W U V T →
        ∀ A, FoldDepth Z B A →
          hs_member U V (A ∧ ObservedPair Q e U V) ∧ hs_member U V (FoldStep A B) ∧
          hs_member U V (AtSolution B ∧ Reapplied A B)

/-- This direction uses no existence theorem and no new frame supplied
    by the caller. One translation from the original roster suffices. -/
theorem refold (Z : Prop) (B : OnFrame) (derive : Z → AtSolution B) : Refolds Z B := by
  intro S h
  refine ⟨reapply S B (fun s => derive (fold_extract h s)),?_⟩
  intro X Q e K L saved W U V T path A depth
  obtain ⟨s,live⟩ := observed_read saved
  have z := fold_extract h s
  have later := (hs_later live path).1
  have write := (later True U V True hs_course_start).2.2.2.2.2.2.1
  have stored := (write _).mp (fold_build derive (fold_more depth) z)
  exact ⟨observed_write later (fold_build derive depth z),stored,(write _).mp (fold_use stored)⟩

/-- The initial receipt and replay rules are recorded on one fixed
    pair. No specific numeral bounds the number of admissible folds. -/
def ReturnedRoster (Z : Prop) (B : OnFrame) : Prop :=
  ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
    hs_member K L (Z ∧ ObservedPair Q e K L) ∧
    hs_member K L (Refolds Z B ∧ (Z → AtSolution B) ∧
      ((Z → AtSolution B) → Refolds Z B)) ∧
    ∀ S, FoldDepth Z B S → hs_member K L (S ∧ ObservedPair Q e K L)

/-- Reuse the actual witnesses of the bare book instead of asking
    for a fresh model or an independent proof of the statements. -/
theorem roster_return (Z : Prop) (B : OnFrame) (derive : Z → AtSolution B)
    (book : Book Z B) : ReturnedRoster Z B := by
  obtain ⟨X,Q,e,_,_,_,_,_,_,_,K,L,_,_,_,_,_,_,_,reg,_,_,_,_,_,_,saved,_⟩ := book
  have live := registers_read reg
  have z := (hs_member_read saved).1
  have write := (live True K L True hs_course_start).2.2.2.2.2.2.1
  exact ⟨X,Q,e,K,L,observed_write live z,(write _).mp ⟨refold Z B derive,derive,refold Z B⟩,
    fun _ h => observed_write live (fold_build derive h z)⟩

/-- Use the stored derivation and its stored application rule. In
    particular neither the model construction nor refold is called. -/
theorem roster_read (Z : Prop) (B : OnFrame) (stored : ReturnedRoster Z B) :
    Z ∧ AtSolution B ∧ Refolds Z B := by
  obtain ⟨_,_,_,_,_,h,k,_⟩ := stored
  have z := (hs_member_read h).1
  obtain ⟨_,derive,again⟩ := hs_member_read k
  exact ⟨z,derive z,again derive⟩

#print axioms frame_chart
#print axioms fold_after
#print axioms refold
#print axioms roster_return
#print axioms roster_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
