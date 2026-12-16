import NativePairedActionsFixed
import NativePairedActionsProjection

/-! On a sound table, recovery of the paired orbit after one rereading is equivalent to commutativity and to survival of every paired action. One occupied cell per probe class suffices. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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

def Persists (K : X → X → X → Prop) (o : X) :=
  ∀ M N, Action K o M N → Action (Reread K) o M N

theorem Sound.comm (d : Sound K e f o) (v : Visible K e) : Abelian (KernelEdges K) e f :=
  visible_comm d.spine d.anchor d.1.1.reach d.value v

theorem Sound.complete (d : Sound K e f o) (c : Abelian (KernelEdges K) e f) :
    Datum (Reread K) e f o :=
  (regenerate d.spine d.anchor c d.dual
    (L:=Dual (KernelEdges K) e false) (fun _ _ _ => Iff.rfl)).1

theorem Sound.persists (d : Sound K e f o) (c : Abelian (KernelEdges K) e f) :
    Persists K o := by
  intro M N h
  have p := d.spine
  obtain ⟨a,ma⟩ := h.rows.total e
  obtain ⟨b,nb⟩ := h.cols.total e
  obtain ⟨_,adj⟩ := adjoint_exists p (p.parallel_axis h.cols h.right (.inl rfl) nb)
  have ak := h.inverse p d.anchor ma nb adj
  refine ⟨parallel_under d.edges h.rows,parallel_under d.edges h.cols,h.left,h.right,?_⟩
  intro x y u v mx ny
  obtain ⟨_,rt,g,_⟩ := pair_value p x y
  obtain ⟨_,at'⟩ := p.product (product_axes ak).1 rt
  have rk := p.associate (c at') ak (p.unit_right rt)
  have j := pair_move p h.rows h.cols h.left h.right ma nb adj mx ny g at' rk
  exact dual_probes p true d.dual x y u v ((probe_equal p g j).mpr rfl)

theorem Sound.reach (d : Sound K e f o) (s : Persists K o) : Reach (Reread K) e o := by
  intro a ra na
  obtain ⟨M,N,h,ma,one⟩ := d.1.1.reach a ((d.edges.radial e a).mpr ra)
    (fun h => na ((d.edges.origin a).mp h))
  exact ⟨M,N,s M N h,ma,one⟩

theorem Sound.from_reach (d : Sound K e f o) (r : Reach (Reread K) e o) :
    Abelian (KernelEdges K) e f := by
  have l := spine_under d.edges d.spine
  have a := anchor_under d.edges d.anchor
  have v : Agree (Reread K) (Dual (KernelEdges (Reread K)) e true) :=
    fun x y z => (d.dual x y z).trans (d.edges.dual e true x y z)
  intro x y z t
  exact (central_iff d.spine).mp (central_under d.edges.reverse
    ((central_iff l).mpr (paired_comm l a r v))) t

theorem Sound.survival (d : Sound K e f o) :
    (Persists K o ↔ Abelian (KernelEdges K) e f) ∧
    (Reach (Reread K) e o ↔ Persists K o) ∧
    (Datum (Reread K) e f o ↔ Persists K o) :=
  ⟨⟨fun s => d.from_reach (d.reach s),d.persists⟩,
   ⟨fun r => d.persists (d.from_reach r),d.reach⟩,
   ⟨fun h => d.persists (d.from_reach (datum_reach h)),
    fun s => d.complete (d.from_reach (d.reach s))⟩⟩

#print axioms Persists
#print axioms Sound.comm
#print axioms Sound.complete
#print axioms Sound.persists
#print axioms Sound.reach
#print axioms Sound.from_reach
#print axioms Sound.survival
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
