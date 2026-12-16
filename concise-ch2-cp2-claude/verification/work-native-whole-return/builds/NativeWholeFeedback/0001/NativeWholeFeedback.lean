import NativeWholeRepeat
import NativeWholeFinish

/-! Only the symmetries preserving every label may be used. A reading must work for every synchronized repetition at the same diagonal input. -/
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

def Confirm (Q : X → X → Prop) (K : X → X → X → Prop) (e f o t : X) :=
  ∀ h u, ShiftEntry Q e f o e e h → PanelTrack Q e f o h h u t →
    TableReturnTo Q K e f o u

def Feedback (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  Evolve Q e f o (Confirm Q K e f o)

def Reproduces (K : X → X → X → Prop) (e f o : X) :=
  IncidenceSite (KernelEdges K) e f o ∧ Populated K ∧ Agree K (Feedback K e f o)

theorem confirm_iff (p : Spine Q e f o) (a : Anchor Q e) (eq : Equivalent Q (KernelEdges K))
    (k : PreservesProbes Q K) :
    Confirm Q K e f o t ↔ CommonReturn Q (ProbeSymmetry Q) e f o t := by
  have r (u : X) := (table_return_iff (t:=u) p a eq k).trans (return_to_iff p a).symm
  exact ⟨fun v h u m s => (r u).mp (v h u m s),fun v h u m s => (r u).mpr (v h u m s)⟩

theorem feedback_update (p : Spine (KernelEdges K) e f o) (a : Anchor (KernelEdges K) e)
    (k : PreservesProbes (KernelEdges K) K) :
    Agree (Feedback K e f o) (Update K e f o) := by
  have b (t : X) := confirm_iff (t:=t) p a (fun _ _ => Iff.rfl) k
  intro x y z
  exact ⟨fun ⟨h,t,w,i,j,m,s⟩ => ⟨h,t,w,i,(b t).mp j,m,s⟩,
    fun ⟨h,t,w,i,j,m,s⟩ => ⟨h,t,w,i,(b t).mpr j,m,s⟩⟩

theorem feedback_probes (v : Agree K (Feedback K e f o)) : PreservesProbes (KernelEdges K) K :=
  fun x y u w s z => (v x y z).trans
    ((evolve_probes _ e f o (Confirm _ K e f o) x y u w s z).trans (v u w z).symm)

theorem Reproduces.retained (g : Reproduces K e f o) :
    Retained K e f o (Confirm (KernelEdges K) K e f o) := by
  obtain ⟨inc,⟨x,y,z,h⟩,eq⟩ := g
  exact ⟨inc,⟨x,y,z,(eq x y z).mp h⟩,fun a b c => (eq a b c).mpr⟩

theorem Reproduces.repeated (g : Reproduces K e f o) : Repeated K e f o :=
  ⟨g.1,g.2.1,fun x y z => (g.2.2 x y z).trans
    (feedback_update g.retained.spine g.retained.anchor (feedback_probes g.2.2) x y z)⟩

theorem Reproduces.tests (g : Reproduces K e f o) : DualTests (KernelEdges K) e f o :=
  g.repeated.tests

theorem SurveyInput.feedback (g : SurveyInput Q K e f o) :
    Agree (Feedback K e f o) (Renew Q e f o) := by
  have d := move_tests g.near.tests g.near.edges
  have h := d.1.geometry
  have k : PreservesProbes (KernelEdges K) K := by
    have b : Bridge Q (KernelEdges K) Eq := by
      refine ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,?_⟩
      rintro x y _ _ rfl rfl
      exact g.near.edges x y
    exact fun _ _ _ _ s => g.near.2.2.1 _ _ _ _
      (mirror_across g.near.spine b rfl rfl rfl rfl s)
  exact fun x y z => (feedback_update h.spine h.anchor k x y z).trans
    ((recompute_renew d x y z).trans (reapply_renew g x y z))

theorem reproduces_iff : Reproduces K e f o ↔ Datum K e f o := by
  refine ⟨fun g => g.repeated.datum,fun d => ?_⟩
  have r := repeated_iff.mpr d
  exact ⟨r.1,r.2.1,fun x y z =>
    (r.reapply x y z).trans ((datum_input d).feedback x y z).symm⟩

#print axioms Confirm
#print axioms Feedback
#print axioms Reproduces
#print axioms confirm_iff
#print axioms feedback_update
#print axioms feedback_probes
#print axioms Reproduces.retained
#print axioms Reproduces.repeated
#print axioms Reproduces.tests
#print axioms SurveyInput.feedback
#print axioms reproduces_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
