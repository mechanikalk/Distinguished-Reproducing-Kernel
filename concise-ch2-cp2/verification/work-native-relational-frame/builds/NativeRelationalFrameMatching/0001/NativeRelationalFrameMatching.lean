import NativeRelationalFrameResponse

/-! The observational criterion is exact. Under axial reach any compatible compact table agrees with the constructed response. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

theorem reach_recognizes (p : Spine (KernelEdges K) e f o) (r : Reach K e o) :
    Recognizes K e o := by
  intro a b ra rb t
  apply p.axis_unique ra rb
  intro x rx
  rcases p.split rx with z|n
  · exact ⟨fun j => (z _ (p.symmetric j)).elim,fun j => (z _ (p.symmetric j)).elim⟩
  obtain ⟨_,_,h,u,_⟩ := r x rx n
  exact t x ⟨_,_,h,u⟩

variable (d : Matches K L e f o)
include d

theorem Matches.spine : Spine (KernelEdges K) e f o := spine_under d.2.reverse d.1.spine

theorem Matches.identify (j : Matches K A e f o) : Agree L A := by
  have g : Equivalent (KernelEdges L) (KernelEdges A) :=
    fun x y => (d.2 x y).symm.trans (j.2 x y)
  exact fun x y z => ((datum_iff.mp d.1).2.2.2 x y z).trans
    ((g.dual e true x y z).trans ((datum_iff.mp j.1).2.2.2 x y z).symm)

variable (r : Reach K e o)
include r

theorem Matches.response : Agree (Walk K e f o) L :=
  fun x y z => (walk_change d.spine (datum_frame d.1) d.2 r x y z).trans
    ((fixed_datum.mpr d.1).2 x y z).symm

theorem Matches.trace : Trace K e f o := by
  have p := d.spine
  refine ⟨⟨p.origin,p.unit⟩,fun _ _ => p.symmetric,?_,reach_recognizes p r,
    detects_spine p,p.exchange,p.orbits,?_⟩
  · intro x
    obtain ⟨_,j⟩ := d.1.2.1 x e
    exact ⟨_,(d.response r _ _ _).mpr j⟩
  · intro z
    have h := datum_sound d.1
    exact ⟨fun t => (h.constant z (fun y => (d.response r o y z).mp (t y))).2,
      fun eq y => (d.response r _ _ _).mpr (eq.symm ▸ h.row y)⟩

theorem Matches.responds : Responds K e f o := by
  have t := d.response r
  refine ⟨d.trace r,?_,?_⟩
  · obtain ⟨x,h⟩ := (hits_datum d.1).1
    exact ⟨_,_,(d.2 x e).mpr (((identified d.1).edges x e).mpr h),(t x e o).mpr h⟩
  · have g := t.edges
    intro x rx missing
    apply (g.origin _).mpr
    apply detected d.1 x ((g.radial _ _).mp rx)
    rintro u ⟨M,N,h,a⟩ hit
    have act : Action (Walk K e f o) o M N :=
      action_under (fun _ _ _ => (t _ _ _).symm) h
    exact missing u ⟨_,_,act,a⟩ ((g x u).mpr hit)

omit d r in
theorem responds_iff : Responds K e f o ↔ Reach K e o ∧ ∃ L, Matches K L e f o :=
  ⟨fun h => ⟨h.1.reach,_,h.matches⟩,fun ⟨r,_,h⟩ => h.responds r⟩

omit d r in
theorem respond_self (h : Datum K e f o) : Responds K e f o :=
  responds_iff.mpr ⟨(datum_frame h).reach,K,h,fun _ _ => Iff.rfl⟩

#print axioms reach_recognizes
#print axioms Matches.spine
#print axioms Matches.identify
#print axioms Matches.response
#print axioms Matches.trace
#print axioms Matches.responds
#print axioms responds_iff
#print axioms respond_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
