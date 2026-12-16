import AlignBase

/- A late sample suffices for each tolerance. A fast code therefore
   inherits the endpoint of any subsequence indexed at least as late. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram (GaussianCode)

variable {X : Type} {Q : X → X → Prop} {e f i x : X} {C : Nat → GaussianCode}

theorem cofinal_end (h : Three Q e f i) (m1 : Mobile Q e f i) (fast : Flow.RapidCode Q e f C)
    {s : Nat → Nat} (late : ∀ n, n ≤ s n) (lim : Flow.Tends Q e f i (fun n => C (s n)) x) :
    Flow.Tends Q e f i C x := by
  obtain ⟨_,_,idx⟩ := Flow.trace_of_stream h C
  have fg := (Flow.Indexed.fast_iff h idx).mpr fast
  apply (Flow.Indexed.end_iff h idx x).mp
  intro t ht
  obtain ⟨_,pa,chain⟩ := close_chain m1 (endpoint_radial h lim) ht
  obtain ⟨j,_,mj,rad,inside⟩ := radius_cofinal m1 pa
  obtain ⟨n,nj⟩ := (Flow.mark_iff_numeral h j).mp mj
  obtain ⟨_,pos,enc⟩ := (Flow.positive_code h _).mp pa
  obtain ⟨N,tail⟩ := lim _ pos
  obtain ⟨_,nb⟩ := CodeDraw.number h (s (n+N))
  obtain ⟨v,hv⟩ := encode h (C (s (n+N)))
  have vx := (Flow.ball_iff h enc v x).mpr (tail (n+N) (Nat.le_add_left N n) _ hv)
  have jb := (Flow.later_iff h nj nb).mpr (Nat.le_trans (Nat.le_add_right n N) (late _))
  exact ⟨j,mj,fun _ mr jr _ hu => chain vx (inside (radius_fast m1 fg mj rad
    (Seed.numeral_mark h nb) mr jb jr ((idx nb v).mpr hv) hu))⟩

theorem cofinal_full (h : Three Q e f i) (sm : Flow.Sample Q e f i) : Basis.Full Q e f i := by
  have base := Basis.intrinsic_iff.mpr h
  have centered := (basis_report h).reach.mpr (Flow.sample_reached h sm)
  have sw := (direction_report h).sweep.mpr centered
  have m1 := (direction_report h).mobile.mpr centered
  refine ⟨base.geometry,base.orbit,base.cover,?_⟩
  apply (Continuity.table_limit_iff m1 base.turning).mpr
  refine ⟨?_,((continuity_report h).feedback sw).2.2⟩
  intro U pr fg
  obtain ⟨C,idx⟩ := Flow.stream_of_trace h pr
  have fast := (Flow.Indexed.fast_iff h idx).mp fg
  obtain ⟨s,_,late,enc⟩ := sm C fast
  obtain ⟨x,lim⟩ := (fast.later s late).finish h enc
  exact ⟨x,(Flow.Indexed.end_iff h idx x).mpr
    (cofinal_end h m1 fast late ((Flow.tends_iff h enc).mpr lim.2))⟩

#print axioms cofinal_end
#print axioms cofinal_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
