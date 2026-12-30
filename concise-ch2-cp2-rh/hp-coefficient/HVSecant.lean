import HVSequence

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d i j n q s t u v h g x y z U V H G Y J : X}
variable {u' h' v' g' y' j' U' H' V' G' : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The second reading is the first plus the shift gap times the
    comparison reading. This also makes sense for a blank gap. -/
def HVGap (Q : X → X → Prop) (e o d u U v : X) : Prop :=
  ∃ t, am_mul Q e o d U t ∧ IntrinsicSum Q u t v

theorem hv_gap_add (w : rw_marked Q e o f M D P)
    (a : HVGap Q e o d x U i) (b : HVGap Q e o d y V j)
    (xy : IntrinsicSum Q x y u) (uv : IntrinsicSum Q U V t) (ij : IntrinsicSum Q i j v) :
    HVGap Q e o d u t v := by
  obtain ⟨_,dU,xi⟩ := a
  obtain ⟨_,dV,yj⟩ := b
  obtain ⟨_,dt,_⟩ := am_total w (ad_axis w dU) t
  exact ⟨_,dt,raq_medial w xi yj xy (ag_distrib w uv dU dV dt) ij⟩

/-- The shifted product gains the old position as well as the
    second shift times the change of position. -/
theorem hv_gap_step (w : rw_marked Q e o f M D P) (zd : IntrinsicSum Q z d s)
    (one : HVDelta Q e o z s n u h U H y j Y J)
    (two : NormStep Q e o s n u' h' y' j')
    (xu : HVGap Q e o d u U u') (hh : HVGap Q e o d h H h') :
    HVGap Q e o d y Y y' ∧ HVGap Q e o d j J j' := by
  obtain ⟨⟨a,b,zu,hj,nu,bj⟩,_,Hu,⟨r,k,sU,add,nU,kY⟩⟩ := one
  obtain ⟨c,l,su',hj',nu',ly⟩ := two
  obtain ⟨p,dU,up⟩ := xu
  have rd := ad_axis w dU
  obtain ⟨t,ur⟩ := (an_group w).reversible.toProbeSum.total u r
  obtain ⟨_,du,_⟩ := am_total w rd u
  obtain ⟨_,su,_⟩ := am_total w (ad_axis w sU) u
  obtain ⟨_,dr,_⟩ := am_total w rd r
  obtain ⟨_,dt,_⟩ := am_total w rd t
  have ac : HVGap Q e o d a t c :=
    ⟨_,dt,az_rotate w (ad_right w (an_group w) zd zu du su)
      (ag_distrib w ur du dr dt) (ag_distrib w up su (packet_commute w dU sU dr) su')⟩
  have jj := hv_gap_add w hh ac hj (az_rotate w Hu ur add) hj'
  obtain ⟨_,dk,_⟩ := am_total w rd k
  have bl : HVGap Q e o d b k l :=
    ⟨_,dk,ag_distrib w up nu (packet_commute w dU nU dk) nu'⟩
  exact ⟨hv_gap_add w bl jj bj kY ly,jj⟩

/-- On a fixed order the same comparison reading reconstructs both
    columns at the second shift, without division by the gap. -/
theorem hv_secant (w : rw_marked Q e o f M D P) (seq : HVSequence Q e o i q C)
    (rd : Aligned Q e d) (zd : IntrinsicSum Q z d s)
    (one : C z s u h v g U H V G) (two : C s s u' h' v' g' U' H' V' G') :
    HVGap Q e o d u U u' ∧ HVGap Q e o d h H h' ∧
    HVGap Q e o d v V v' ∧ HVGap Q e o d g G g' := by
  refine seq (fun _ T => ∀ u h v g U H V G u' h' v' g' U' H' V' G',
    T z s u h v g U H V G → T s s u' h' v' g' U' H' V' G' →
    HVGap Q e o d u U u' ∧ HVGap Q e o d h H h' ∧
    HVGap Q e o d v V v' ∧ HVGap Q e o d g G g') ?_ ?_
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ one two
  · have blank : ∀ x, HVGap Q e o d x o x := fun x =>
      ⟨o,am_zero_right w rd,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).2⟩
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨blank _,blank _,blank _,blank _⟩
  rintro _ _ _ _ _ prev _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨_,_,_,_,_,_,_,_,base,left,right⟩ ⟨_,_,_,_,_,_,_,_,next,left',right'⟩
  obtain ⟨a,b,c,d₀⟩ := prev _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base next
  obtain ⟨x,j⟩ := hv_gap_step w zd left left'.1 a b
  exact ⟨x,j,hv_gap_step w zd right right'.1 c d₀⟩

#print axioms HVGap
#print axioms hv_gap_add
#print axioms hv_gap_step
#print axioms hv_secant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
