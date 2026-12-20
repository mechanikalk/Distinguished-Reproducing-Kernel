import AbcSlopeLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m v V : X}

def AbcOutputWidths (Q : X → X → Prop) (e o m v w d q : X) : Prop :=
  ∃ t i j p, rc_count Q e o t ∧ am_mul Q e o t m q ∧ am_mul Q e o t v d ∧
    IntrinsicSum Q m m i ∧ IntrinsicSum Q i i j ∧ IntrinsicSum Q d j p ∧ IntrinsicSum Q p e w

/-- Take t = 4m + 2. Then t(v + 1) = K + 1, so multiplying by m
    gives q(v + 1) = Km + m with a positive final summand. -/
theorem abc_output_widths (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hv : rc_count Q e o v) (vV : IntrinsicSum Q v e V) :
    ∃ K d q F H, AbcOutputWidths Q e o m v K d q ∧ rc_count Q e o K ∧
      rc_count Q e o d ∧ rc_count Q e o q ∧ am_mul Q e o K m F ∧
      am_mul Q e o q V H ∧ Smaller Q e o F H := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨i,mm⟩ := plus m m
  obtain ⟨j,ii⟩ := plus i i
  obtain ⟨a,je⟩ := plus j e
  obtain ⟨t,ae⟩ := plus a e
  have hi := count_add w hm hm mm
  have hj := count_add w hi hi ii
  have ht := rc_succ (rc_succ hj je) ae
  obtain ⟨q,hq,tm⟩ := cd_mul w ht hm
  obtain ⟨d,hd,tv⟩ := cd_mul w ht hv
  obtain ⟨p,dj⟩ := plus d j
  obtain ⟨K,pe⟩ := plus p e
  have hK := rc_succ (count_add w hd hj dj) pe
  obtain ⟨Z,hZ,tV⟩ := cd_mul w ht (rc_succ hv vV)
  have dt := ag_distrib w vV tv (am_one_right w (cd_axis w ht)) tV
  have da := (rc_add_step w je dj).mpr pe
  have KZ := (rc_add_step w ae da).mp dt
  obtain ⟨F,_,Km⟩ := cd_mul w hK hm
  obtain ⟨H,_,Zm⟩ := cd_mul w hZ hm
  have qV := am_compose w (aq_comm w tm (cd_axis w hm)) tV (aq_comm w Zm (cd_axis w hm))
  exact ⟨K,d,q,F,H,⟨t,i,j,p,ht,tm,tv,mm,ii,dj,pe⟩,hK,hd,hq,Km,qV,
    m,hm,nm,ad_right w law KZ Km am_one_left Zm⟩

#print axioms AbcOutputWidths
#print axioms abc_output_widths
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
