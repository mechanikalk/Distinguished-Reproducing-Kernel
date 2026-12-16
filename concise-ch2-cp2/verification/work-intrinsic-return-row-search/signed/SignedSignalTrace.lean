import SignedSignal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

variable {Z : X → X → X → X → Prop}
variable {I J : X → Prop} {a' b' c' d' u' v' x' y' z' : X}

/-- One measurement on the unit fixes the transfer on every scalar row. -/
theorem hs_signal_gain (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z)
    (ri : Aligned Q e i) (x y : X) :
    ∃ q, Aligned Q e q ∧ hs_signal_turn Q e o Z i x y e q ∧
      ∀ a b, Aligned Q e a → (hs_signal_turn Q e o Z i x y a b ↔ am_mul Q e o q a b) := by
  obtain ⟨l,h,_⟩ := ap_total w x y
  obtain ⟨r,rr,shift,_⟩ := ah_sum w am_unit h.1
  obtain ⟨q,iq,_⟩ := am_total w ri r
  have rq := am_closed w iq rr
  exact ⟨q,rq,(hs_signal_turn_iff w rule h shift iq am_unit).mpr (am_one_right w rq),
    fun _ _ => hs_signal_turn_iff w rule h shift iq⟩

theorem hs_signal_law (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z)
    (ri : Aligned Q e i) (start : hs_signal_turn Q e o Z i x y e q)
    (ra : Aligned Q e a) : hs_signal_turn Q e o Z i x y a b ↔ am_mul Q e o q a b := by
  obtain ⟨t,rt,_,all⟩ := hs_signal_gain w rule ri x y
  have tq := am_congr w (am_one_right w rt) ((all e q am_unit).mp start) am_refl am_refl
  exact (all a b ra).trans
    ⟨fun m => am_move w m tq am_refl am_refl,fun m => am_move w m (am_rev tq) am_refl am_refl⟩

/-- Every two consecutive transfers give the trace relation, including
    a zero first measurement. Neither a run nor a stopping rule is needed. -/
theorem hs_signal_recurrence (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z)
    (ri : Aligned Q e i) (start : hs_signal_turn Q e o Z i x y e q)
    (ab : hs_signal_turn Q e o Z i x y a b) (bc : hs_signal_turn Q e o Z i x y b c)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n)
    (au : hs_trace Q e o a u) (bv : hs_trace Q e o b v) (ck : hs_trace Q e o c k)
    (nu : am_mul Q e o n u a') (tv : am_mul Q e o t v b') : IntrinsicSum Q a' k b' :=
  hs_trace_step w qp qt qn
    ((hs_signal_law w rule ri start (hs_trace_axis w au).1).mp ab)
    ((hs_signal_law w rule ri start (hs_trace_axis w bv).1).mp bc) au bv ck nu tv

theorem hs_signal_track (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z)
    (ri : Aligned Q e i) (start : hs_signal_turn Q e o Z i x y e q)
    (h : hs_follow Q e o (hs_signal_turn Q e o Z i x y) e I d a) : rpow_at Q e o q d a := by
  have rq := ad_axis w ((hs_signal_law w rule ri start am_unit).mp start)
  refine h (fun _ j b => rpow_at Q e o q j b) (fun _ r => rpow_null rq r am_refl) ?_
  intro A B l m s t pow cut lm st
  exact rpow_succ pow lm ((hs_signal_law w rule ri start (rpow_axis w pow)).mp st)

theorem hs_signal_path (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z)
    (ri : Aligned Q e i) (start : hs_signal_turn Q e o Z i x y e q)
    (depth : rd_depth Q e o I d) :
    ∃ a, hs_follow Q e o (hs_signal_turn Q e o Z i x y) e I d a := by
  have rq := ad_axis w ((hs_signal_law w rule ri start am_unit).mp start)
  refine depth (fun A j => ∃ b, hs_follow Q e o (hs_signal_turn Q e o Z i x y) e A j b) ?_ ?_
  · intro j jo
    exact ⟨e,fun _ seed _ => seed j jo⟩
  rintro A B l m ⟨a,run⟩ cut lm
  obtain ⟨b,qb,_⟩ := am_total w rq a
  have step := (hs_signal_law w rule ri start (rpow_axis w (hs_signal_track w rule ri start run))).mpr qb
  exact ⟨b,fun W seed advance => advance A B l m a b (run W seed advance) cut lm step⟩

/-- Compare the trace of a signal to the first register of a trace run
    at the very same residual set and length. -/
theorem hs_signal_traces (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z)
    (ri : Aligned Q e i) (start : hs_signal_turn Q e o Z i x y e q)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n) :
    (∃ j k, hs_trace_run Q e o t n I d j k ∧ SameRow Q j u) ↔
      ∃ a, hs_follow Q e o (hs_signal_turn Q e o Z i x y) e I d a ∧ hs_trace Q e o a u := by
  constructor
  · rintro ⟨j,k,run,ju⟩
    have depth : rd_depth Q e o I d :=
      run (fun A l _ _ => rd_depth Q e o A l) (fun _ _ h _ => rd_seed h)
        (fun _ _ _ _ _ _ _ _ _ h cut step _ _ _ => rd_step h cut step)
    obtain ⟨a,path⟩ := hs_signal_path w rule ri start depth
    obtain ⟨s,_,pow,_,sj,_⟩ := hs_run_power w qp qt qn run
    exact ⟨a,path,hs_trace_move w sj (rpow_unique w pow (hs_signal_track w rule ri start path)) ju⟩
  rintro ⟨a,path,au⟩
  obtain ⟨j,k,run⟩ := hs_run_exists w qp qt qn (hs_follow_depth path)
  obtain ⟨s,_,pow,_,sj,_⟩ := hs_run_power w qp qt qn run
  exact ⟨j,k,run,hs_trace_unique w sj au (rpow_unique w pow (hs_signal_track w rule ri start path))⟩

theorem hs_signal_terminal (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z)
    (ri : Aligned Q e i) (start : hs_signal_turn Q e o Z i x y e q)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n) :
    hs_cut_trace Q e o t n u ↔ ∃ I d a, rd_terminal Q e o d ∧
      hs_follow Q e o (hs_signal_turn Q e o Z i x y) e I d a ∧ hs_trace Q e o a u := by
  constructor
  · rintro ⟨I,d,j,k,terminal,run,ju⟩
    obtain ⟨a,path,au⟩ := (hs_signal_traces w rule ri start qp qt qn (I := I) (d := d)
      (u := u)).mp ⟨j,k,run,ju⟩
    exact ⟨I,d,a,terminal,path,au⟩
  rintro ⟨I,d,a,terminal,path,au⟩
  obtain ⟨j,k,run,ju⟩ := (hs_signal_traces w rule ri start qp qt qn (I := I) (d := d)
    (u := u)).mpr ⟨a,path,au⟩
  exact ⟨I,d,j,k,terminal,run,ju⟩

#print axioms hs_signal_gain
#print axioms hs_signal_law
#print axioms hs_signal_recurrence
#print axioms hs_signal_track
#print axioms hs_signal_path
#print axioms hs_signal_traces
#print axioms hs_signal_terminal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
