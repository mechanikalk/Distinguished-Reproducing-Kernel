import NativeFactorsSeed

/-! An unmarked operator on ternary relations. Candidate rows may be empty. An admissible comparison must recover its own contact and satisfy the column and motion tests. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def AdmitsLift (K : X → X → X → Prop) (e f o : X) :=
  RowBound K e o ∧ FactorGeometry (Touches K o) e f o

def Regrow (K : X → X → X → Prop) (x y z : X) :=
  ∃ e f o, AdmitsLift K e f o ∧ LiftTable (Touches K o) e f o x y z

def Stabilized (K : X → X → X → Prop) := Regrow (Regrow K)

theorem AdmitsLift.live (h : AdmitsLift K e f o) : LiveReading K := by
  obtain ⟨_,_,_,_,_,q⟩ := h.2.anchor
  exact q.elim (fun k => ⟨_,_,_,k⟩) (fun k => ⟨_,_,_,k⟩)

theorem AdmitsLift.value (h : AdmitsLift K e f o) (x : X) : Regrow K x o e :=
  ⟨_,_,_,h,lift_zero h.2.spine h.2.anchor x (generated_stable _ _ _).seed⟩

theorem regrow_live : LiveReading (Regrow K) ↔ ∃ e f o, AdmitsLift K e f o :=
  ⟨fun ⟨_,_,_,_,_,_,h,_⟩ => ⟨_,_,_,h⟩,fun ⟨_,_,o,h⟩ => ⟨_,_,_,h.value o⟩⟩

theorem regrow_null (n : ¬ LiveReading K) : Agree K (Regrow K) :=
  fun _ _ _ => ⟨fun v => (n ⟨_,_,_,v⟩).elim,
    fun ⟨_,_,_,g,_⟩ => (n (AdmitsLift.live g)).elim⟩

theorem AdmitsLift.pinned (h : AdmitsLift K e f o) (m : RowBound (Regrow K) b j) :
    Start (Touches K o) e f o ∧ j=o ∧ b=e :=
  (bound_lift h.2 b j).mp (fun _ _ t => m _ _ ⟨_,_,_,h,t⟩)

theorem AdmitsLift.completed (h : AdmitsLift K e f o) (m : RowBound (Regrow K) b j) :
    Reconstructs (Touches K o) e f o (Regrow K) := by
  obtain ⟨s,rfl,rfl⟩ := h.pinned m
  refine direct_dual.mpr ⟨s,fun x y z => ⟨?_,fun v => ⟨_,_,_,h,(lift_dual s _ _ _).mpr v⟩⟩⟩
  rintro ⟨_,_,_,t,k⟩
  obtain ⟨s',rfl,rfl⟩ := AdmitsLift.pinned t m
  exact (lift_dual s' _ _ _).mp k

#print axioms AdmitsLift
#print axioms Regrow
#print axioms Stabilized
#print axioms AdmitsLift.live
#print axioms AdmitsLift.value
#print axioms regrow_live
#print axioms regrow_null
#print axioms AdmitsLift.pinned
#print axioms AdmitsLift.completed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
