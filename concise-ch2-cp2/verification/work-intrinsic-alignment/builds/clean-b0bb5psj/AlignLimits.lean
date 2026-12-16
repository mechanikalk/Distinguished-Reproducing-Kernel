import AlignIncidence

/- The set of streams with endpoints is a complete invariant. Full
   completion is already a predicate on printed graphs in the local book. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)

theorem transport_end (h : Three Q e f i) (k : Three R l m j')
    (d : Profile.Covers Q e f i R l m j') {C : Nat → GaussianCode}
    (a : ∃ x, Flow.Tends Q e f i C x) : ∃ p, Flow.Tends R l m j' C p := by
  obtain ⟨x,lim⟩ := a
  obtain ⟨p,g⟩ := d.total h x (endpoint_radial h lim)
  exact ⟨p,transfer_tends h k d g lim⟩

theorem swept_streams_iff (h : Three Q e f i) (k : Three R l m j') (sw : Sweep Q e) (sv : Sweep R l) :
    SameTable Q e f i R l m j' ↔
      ∀ C, (∃ x, Flow.Tends Q e f i C x) ↔ (∃ p, Flow.Tends R l m j' C p) := by
  constructor
  · exact fun d _ => ⟨transport_end h k d.1,transport_end k h d.2⟩
  intro matchEnds
  apply (swept_same_iff h k sw sv).mpr
  constructor
  · rintro C fast ⟨v,ev⟩
    obtain ⟨p,hp⟩ := k.point.limits.finish (u:=v) ⟨C,ev,fast⟩
    exact (matchEnds C).mpr ⟨p,(Flow.tends_iff k ev).mpr hp⟩
  rintro C fast ⟨u,eu⟩
  obtain ⟨x,hx⟩ := h.point.limits.finish (u:=u) ⟨C,eu,fast⟩
  exact (matchEnds C).mp ⟨x,(Flow.tends_iff h eu).mpr hx⟩

theorem full_sweep (b : Basis.Full Q e f i) : Sweep Q e :=
  (sweep_iff (panel_of_three b.intrinsic.inputs)).mpr
    ((basis_report b.intrinsic.inputs).stronger b.limits)

theorem full_ends (b : Basis.Full Q e f i) {C : Nat → GaussianCode} (fast : Fast Q e f C) :
    ∃ x, Flow.Tends Q e f i C x := by
  have h := b.intrinsic.inputs
  obtain ⟨_,pr,idx⟩ := Flow.trace_of_stream h C
  obtain ⟨x,lim⟩ := b.limits.finish pr ((Basis.fast_iff b.intrinsic.basic idx).mpr fast)
  exact ⟨x,(Flow.Indexed.end_iff h idx x).mp lim⟩

theorem full_iff_ends (h : Three Q e f i) (sw : Sweep Q e) :
    Basis.Full Q e f i ↔ ∀ C, Fast Q e f C → ∃ x, Flow.Tends Q e f i C x := by
  refine ⟨fun b _ => full_ends b,?_⟩
  intro finish
  have a := Basis.intrinsic_iff.mpr h
  refine ⟨a.geometry,a.orbit,a.cover,?_⟩
  apply (table_limit_iff (mobile_of_sweep h sw) a.turning).mpr
  refine ⟨?_,((continuity_report h).feedback sw).2.2⟩
  intro U pr fast
  obtain ⟨C,idx⟩ := Flow.stream_of_trace h pr
  obtain ⟨x,lim⟩ := finish C ((Basis.fast_iff a.basic idx).mp fast)
  exact ⟨x,(Flow.Indexed.end_iff h idx x).mpr lim⟩

theorem full_receives (b : Basis.Full Q e f i) (k : Three R l m j') :
    Receives Q e f i R l m j' :=
  fun _ fast _ => full_ends b ((Profile.fast_iff b.intrinsic.inputs k).mpr fast)

theorem full_same (b : Basis.Full Q e f i) (d : Basis.Full R l m j') :
    SameTable Q e f i R l m j' :=
  (swept_same_iff b.intrinsic.inputs d.intrinsic.inputs (full_sweep b) (full_sweep d)).mpr
    ⟨full_receives b d.intrinsic.inputs,full_receives d b.intrinsic.inputs⟩

theorem same_full_iff (h : Three Q e f i) (sw : Sweep Q e) (b : Basis.Full R l m j') :
    SameTable Q e f i R l m j' ↔ Basis.Full Q e f i := by
  refine ⟨fun tab => (full_iff_ends h sw).mpr ?_,fun a => full_same a b⟩
  intro C fast
  have k := b.intrinsic.inputs
  exact transport_end k h tab.2 (full_ends b ((Profile.fast_iff h k).mp fast))

#print axioms transport_end
#print axioms swept_streams_iff
#print axioms full_sweep
#print axioms full_ends
#print axioms full_iff_ends
#print axioms full_receives
#print axioms full_same
#print axioms same_full_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
