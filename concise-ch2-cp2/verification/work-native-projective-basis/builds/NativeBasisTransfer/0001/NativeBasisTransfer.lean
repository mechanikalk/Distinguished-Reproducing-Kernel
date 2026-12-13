import NativeBasisControl
import NativeBasisMotion

/-! Transfer between the selected limit tests and tests on point
sequences. Each conversion carries a
display of the same values, so the six inputs use the same index. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
variable {X : Type} {Q : X → X → Prop} {e f i x : X}
variable {U : X → X → Prop} {V : Nat → X}

theorem basic_of_three (h : Three Q e f i) : Basic Q e f i :=
  ⟨panel_of_three h,no_return h,turn_of_motion (panel_of_three h) (motion_of_three h)⟩

theorem arrival_control (h : Basic Q e f i) (v : Arrival Q e f i V x) :
    ∃ U, Control Q e i U x ∧ Displays Q e f V U := by
  rcases v with rapid|⟨hx,same⟩
  · obtain ⟨_,run,d⟩ := rapid_to_run h rapid
    exact ⟨_,.inl run,d⟩
  · refine ⟨fun _ y => y=x,.inr ⟨hx,fun _ _ _ => Iff.rfl⟩,?_⟩
    intro n j key y
    rw [same n]
    exact Eq.comm

theorem control_arrival (h : Basic Q e f i) (u : Control Q e i U x) :
    ∃ V, Arrival Q e f i V x ∧ Displays Q e f V U := by
  rcases u with run|⟨hx,same⟩
  · obtain ⟨_,rapid,d⟩ := run_to_rapid h run
    exact ⟨_,.inl rapid,d⟩
  · refine ⟨fun _ => x,.inr ⟨hx,fun _ => rfl⟩,?_⟩
    intro n j key y
    exact (same j ((mark_iff_numeral h j).mpr ⟨n,key⟩) y).trans Eq.comm

theorem keep_slices (h : Basic Q e f i) (l : SelectedLimits Q e f i) :
    KeepSlices Q e f (Arrival Q e f i) := by
  intro p pe A B C T D Z a b c t d z ha hb hc ht hd hz each
  obtain ⟨_,ua,ra⟩ := arrival_control h ha
  obtain ⟨_,ub,rb⟩ := arrival_control h hb
  obtain ⟨_,uc,rc⟩ := arrival_control h hc
  obtain ⟨_,ut,rt⟩ := arrival_control h ht
  obtain ⟨_,ud,rd⟩ := arrival_control h hd
  obtain ⟨_,uz,rz⟩ := arrival_control h hz
  apply l.closed p pe ua ub uc ut ud uz
  intro j mj
  obtain ⟨n,key⟩ := (mark_iff_numeral h j).mp mj
  exact ⟨A n,B n,C n,T n,D n,Z n,(ra key _).mpr rfl,(rb key _).mpr rfl,
    (rc key _).mpr rfl,(rt key _).mpr rfl,(rd key _).mpr rfl,(rz key _).mpr rfl,each n⟩

theorem selected_of_three (h : Three Q e f i) : SelectedLimits Q e f i := by
  have bse := basic_of_three h
  have l := limits h
  constructor
  · intro U pr fast live
    obtain ⟨C,ind⟩ := stream_of_trace bse pr
    obtain ⟨V,d⟩ := (live_iff bse).mp live
    have v := (displays_iff bse ind).mp d
    obtain ⟨x,lim⟩ := l.finish ⟨C,v,(fast_iff bse ind).mp fast⟩
    exact ⟨x,(end_iff bse ind v x).mpr lim⟩
  · intro p pe A B C T D Z a b c t d z ha hb hc ht hd hz each
    obtain ⟨_,ua,ra⟩ := control_arrival bse ha
    obtain ⟨_,ub,rb⟩ := control_arrival bse hb
    obtain ⟨_,uc,rc⟩ := control_arrival bse hc
    obtain ⟨_,ut,rt⟩ := control_arrival bse ht
    obtain ⟨_,ud,rd⟩ := control_arrival bse hd
    obtain ⟨_,uz,rz⟩ := control_arrival bse hz
    apply l.closed p pe ua ub uc ut ud uz
    intro n
    obtain ⟨j,key⟩ := bse.number n
    obtain ⟨_,_,_,_,_,_,u,v,w,r,s,y,sl⟩ := each j ((mark_iff_numeral bse j).mpr ⟨n,key⟩)
    rw [(ra key _).mp u,(rb key _).mp v,(rc key _).mp w,
      (rt key _).mp r,(rd key _).mp s,(rz key _).mp y]
    exact sl

#print axioms basic_of_three
#print axioms arrival_control
#print axioms control_arrival
#print axioms keep_slices
#print axioms selected_of_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
