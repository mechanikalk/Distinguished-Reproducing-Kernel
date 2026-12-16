import ReturnOrderReading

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
variable {Z W : Prop}

theorem rbit_flip (w : rw_marked Q e o f M D P) (p : rbit_read Q e o Z x) :
    ∃ y, IntrinsicSum Q x y e ∧ rbit_read Q e o (¬ Z) y := by
  have zero := (an_group w).reversible.zero (ra_origin w) e
  rcases (rbit_classify w).mp p.1 with r|r
  · have n : ¬ Z := fun h => am_one_live w (am_trans (am_rev (p.2.mp h)) r)
    exact ⟨e,(ag_rows w r am_refl am_refl).mpr zero.1,rbit_one n⟩
  exact ⟨o,(ag_rows w r am_refl am_refl).mpr zero.2,rbit_zero w (fun n => n (p.2.mpr r))⟩

theorem rbit_agree (s : au_solution Q e K L) :
    ReadsBit K Z x ↔ ReadsBit L Z x := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp s
  exact (rbit_both w k l).1.trans (rbit_both w k l).2.symm

/-- Reading a truth value requires decidability one proposition at a time.
    The fixed-point test for both tables cannot introduce excluded middle. -/
theorem rbit_limit (s : au_solution Q e K L) :
    (∃ x, ReadsBit K Z x ∧ ReadsBit L Z x) ↔ Z ∨ ¬ Z := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp s
  constructor
  · rintro ⟨x,p,_⟩
    exact rbit_decide w ((rbit_both w k l).1.mp p)
  intro h
  obtain ⟨x,p⟩ := (rbit_iff w).mpr h
  exact ⟨x,(rbit_both w k l).1.mpr p,(rbit_both w k l).2.mpr p⟩

theorem rbit_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o K L, au_solution Q e K L ∧
      (∀ Z x, (ReadsBit K Z x ↔ rbit_read Q e o Z x) ∧
        (ReadsBit L Z x ↔ rbit_read Q e o Z x)) ∧
      (∀ Z, (∃ x, ReadsBit K Z x ∧ ReadsBit L Z x) ↔ Z ∨ ¬ Z) ∧
      (∀ Z x, ReadsBit K Z x → ∃ y, IntrinsicSum Q x y e ∧ ReadsBit L (¬ Z) y) ∧
      ∀ Z W x y, ReadsBit K Z x → ReadsBit L W y →
        ∃ a b z, am_mul Q e o x y a ∧ IntrinsicSum Q x y b ∧ IntrinsicSum Q a z b ∧
          ReadsBit K (Z ∧ W) a ∧ ReadsBit L (Z ∧ W) a ∧
          ReadsBit K (Z ∨ W) z ∧ ReadsBit L (Z ∨ W) z := by
  obtain ⟨e,K,L,s⟩ := au_iff.mp h
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp s
  refine ⟨e,o,K,L,s,fun _ _ => rbit_both w k l,fun _ => rbit_limit s,?_,?_⟩
  · intro Z x p
    obtain ⟨y,t,b⟩ := rbit_flip w ((rbit_both w k l).1.mp p)
    exact ⟨y,t,(rbit_both w k l).2.mpr b⟩
  intro Z W x y p q
  obtain ⟨a,b,z,m,t,u,pa,pz⟩ :=
    rbit_binary w ((rbit_both w k l).1.mp p) ((rbit_both w k l).2.mp q)
  exact ⟨a,b,z,m,t,u,(rbit_both w k l).1.mpr pa,(rbit_both w k l).2.mpr pa,
    (rbit_both w k l).1.mpr pz,(rbit_both w k l).2.mpr pz⟩

#print axioms rbit_flip
#print axioms rbit_agree
#print axioms rbit_limit
#print axioms rbit_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
