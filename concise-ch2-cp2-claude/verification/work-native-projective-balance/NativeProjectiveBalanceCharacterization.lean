import NativeProjectiveBalanceRecover
import NativeProjectiveBalanceFilter

/-! The compact datum is exactly local pencil invariance, one-way growth on one column, one conserved weight and coverage of the axis, within the paired frame. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Whole (K : X → X → X → Prop) (e f o : X) :=
  Balanced K e f o ∧ Meets K e

theorem whole_iff : Whole K e f o ↔ Datum K e f o :=
  ⟨fun h => rebuilds_iff.mp (h.1.input.full.mpr (h.1.1.total.mp h.2)),
    fun d => ⟨datum_balanced d,fun a _ => d.2.1 a e⟩⟩

theorem Whole.reproduces (h : Whole K e f o) : Rebuilds K e f o :=
  rebuilds_iff.mpr (whole_iff.mp h)

theorem Whole.synchronized (h : Whole K e f o) : MotionData K e f o :=
  (Paired.unit_iff.mp h.reproduces).1

theorem Whole.commutative (h : Whole K e f o) : Abelian (KernelEdges K) e f :=
  h.1.input.comm h.reproduces.occupied

theorem whole_pair : Whole K e f o ↔ ∃ L, Polar.Closure K L e f o ∧
    ∀ B, Polar.Closure K B e f o → Agree B L :=
  whole_iff.trans Polar.bootstrap

theorem whole_motion : Whole K e f o ↔ MotionData K e f o ∧ Conserves K e f o := by
  refine ⟨fun h => ⟨h.synchronized,h.1.2⟩,?_⟩
  rintro ⟨m,c⟩
  have p := motion_iff.mp m
  have l := (local_iff m.spine).mpr p.2.1
  have g := motion_frame m
  have t : Column K e f o := by
    intro a ra z k
    obtain ⟨_,u,ua⟩ := m.spine.moves.dilations a ra
    obtain ⟨v,kv,r⟩ := (m.column (m.spine.unit_pair ra) u ua z).mp k
    rcases r.cases with ⟨_,eq⟩ | ⟨i,j,path,adv,tick⟩
    · exact (p.nonempty kv eq).elim
    have h := (track_iff g u ua).mpr path
    have rad := h (fun x y => Radial (KernelEdges K) e x ∧ Radial (KernelEdges K) e y)
      ⟨.inl rfl,.inl rfl⟩ (fun _ _ _ _ _ ⟨_,_,a⟩ ⟨_,_,b⟩ =>
        ⟨(g.step.mp a).2.2.1,(g.step.mp b).2.2.1⟩)
    exact ⟨v,kv,i,j,h,(step_advance g u ua rad.1).mpr (adv.elim id advance_identity.mpr),
      (step_advance g (identity_dilation _) rfl rad.2).mpr tick⟩
  exact ⟨⟨⟨g,l,t⟩,c⟩,fun a _ => (m.total a e).elim (fun _ j => ⟨_,j.2⟩)⟩

#print axioms Whole
#print axioms whole_iff
#print axioms Whole.reproduces
#print axioms Whole.synchronized
#print axioms Whole.commutative
#print axioms whole_pair
#print axioms whole_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
