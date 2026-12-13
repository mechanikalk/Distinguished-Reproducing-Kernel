import NativeRoleSingle

/-! Treat labels with equal nonempty occurrence sets interchangeably when reading incidence. No separate reversal or confirmation clause. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def PencilSite (Q : X → X → Prop) (e f o : X) :=
  Origin Q o ∧ Thin Q ∧ ExchangeAxes Q e f ∧
    (∀ x, Same Q f o x → Same Q e o x → x=o) ∧
    (∀ x, SameRow Q x e → x=e) ∧
    (∀ x, CentredReading Q e o x) ∧
    ∀ x, Same Q e e x → ∃ D y, Bridge Q Q D ∧ D x y ∧ Same Q f o y

def ReadRoles (K : X → X → X → Prop) (e f o : X) :=
  Observe (Participation K) K e f o

def RoleFixed (K : X → X → X → Prop) (e f o : X) :=
  PencilSite (Participation K) e f o ∧ Populated K ∧ Agree K (ReadRoles K e f o)

theorem pencil_of_weak (w : WeakSite Q e f o) : PencilSite Q e f o :=
  ⟨w.origin,w.thin,w.exchange,fun _ => w.zero,fun _ => w.unit,w.read,w.sweep⟩

theorem pencil_weak (w : PencilSite (Participation K) e f o) :
    WeakSite (Participation K) e f o := by
  obtain ⟨a,b,c,d,j,l,r⟩ := w
  exact ⟨a,fun _ k => participate_reverse k,b,c,fun {_} => d _,fun {_} => j _,l,r⟩

theorem role_observed : RoleFixed K e f o ↔ Observed (Participation K) K e f o :=
  ⟨fun ⟨w,h,v⟩ => expand_at (pencil_weak w) (fun _ _ => participate) h v,
   fun g => ⟨pencil_of_weak g.1.weakSite,g.2.2.1,g.2.2.2⟩⟩

theorem RoleFixed.observed (g : RoleFixed K e f o) : Observed (Participation K) K e f o :=
  role_observed.mp g

theorem RoleFixed.edges (g : RoleFixed K e f o) :
    Equivalent (Participation K) (KernelEdges K) := g.observed.edges

theorem RoleFixed.recognized (g : RoleFixed K e f o) : Recognized K (Participation K) :=
  g.observed.recognizes (admits_participation K).2.2

theorem RoleFixed.tests (g : RoleFixed K e f o) : DualTests (Participation K) e f o :=
  g.observed.tests_iff.mp g.recognized

theorem RoleFixed.confirm (g : RoleFixed K e f o)
    (tick : ShiftEntry (Participation K) e f o e e h) (p : PanelTrack (Participation K) e f o b h z t) :
    Confirm (Participation K) K e f o t ↔ TableReturnTo (Participation K) K e f o t :=
  g.observed.confirm g.recognized tick p

theorem RoleFixed.datum (g : RoleFixed K e f o) : Datum K e f o :=
  g.observed.datum g.recognized

theorem role_fixed_iff : RoleFixed K e f o ↔ Datum K e f o := by
  refine ⟨RoleFixed.datum,fun d => role_observed.mpr (observed_of_datum d ?_)⟩
  exact participation_exact (fun _ _ => d.spine.symmetric) (datum_functional d)

theorem role_feedback : RoleFixed K e f o ↔ Reproduces K e f o :=
  role_fixed_iff.trans reproduces_iff.symm

#print axioms PencilSite
#print axioms ReadRoles
#print axioms RoleFixed
#print axioms pencil_of_weak
#print axioms pencil_weak
#print axioms role_observed
#print axioms RoleFixed.observed
#print axioms RoleFixed.edges
#print axioms RoleFixed.recognized
#print axioms RoleFixed.tests
#print axioms RoleFixed.confirm
#print axioms RoleFixed.datum
#print axioms role_fixed_iff
#print axioms role_feedback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
