import RHComposite

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f t n m : X}
variable {a b c : X × X}

/-- The two coordinates update as P' = (t+n)P and H' = P+nH.
    These equations still make sense when the shift t is zero. -/
def Channel (Q : X → X → Prop) (e o t n : X) (a b : X × X) : Prop :=
  ∃ c d, IntrinsicSum Q t n c ∧ am_mul Q e o c a.1 b.1 ∧
    am_mul Q e o n a.2 d ∧ IntrinsicSum Q a.1 d b.2

theorem channel_total (w : rw_marked Q e o f M D P)
    (rt : Aligned Q e t) (rn : Aligned Q e n) (a : X × X) :
    ∃ b, Channel Q e o t n a b := by
  obtain ⟨c,rc,tn,_⟩ := ah_sum w rt rn
  obtain ⟨p,cp,_⟩ := am_total w rc a.1
  obtain ⟨d,nh,_⟩ := am_total w rn a.2
  obtain ⟨h,pd⟩ := (an_group w).reversible.toProbeSum.total a.1 d
  exact ⟨(p,h),c,d,tn,cp,nh,pd⟩

theorem channel_axis (w : rw_marked Q e o f M D P)
    (rt : Aligned Q e t) (rn : Aligned Q e n)
    (ra : Aligned Q e a.1 ∧ Aligned Q e a.2) (step : Channel Q e o t n a b) :
    Aligned Q e b.1 ∧ Aligned Q e b.2 := by
  obtain ⟨_,_,tn,cp,nh,pd⟩ := step
  exact ⟨am_closed w (aq_comm w cp ra.1) (an_sum_axis w rt rn tn),
    an_sum_axis w ra.1 (am_closed w nh ra.2) pd⟩

theorem channel_pair {Y Z : Type} {u v : Y × Z} (first : u.1 = v.1) (second : u.2 = v.2) :
    u = v := by
  calc
    u = (v.1,u.2) := congrArg (fun x => (x,u.2)) first
    _ = v := congrArg (fun x => (v.1,x)) second

theorem channel_single (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rt : Aligned Q e t) (rn : Aligned Q e n)
    (ra : Aligned Q e a.1 ∧ Aligned Q e a.2)
    (step : Channel Q e o t n a b) (step' : Channel Q e o t n a c) :
    b = c := by
  have rc := channel_axis w rt rn ra step'
  obtain ⟨_,_,tn,cp,nh,pd⟩ := step
  obtain ⟨_,_,tn',cp',nh',pd'⟩ := step'
  have group := an_group w
  have first := am_congr w cp cp' (group.single tn tn') am_refl
  have eq := am_congr w nh nh' am_refl am_refl
  have second := group.single ((ag_rows w am_refl eq am_refl).mp pd) pd'
  exact channel_pair (pin (rw_exact pin rc.1) first) (pin (rw_exact pin rc.2) second)

/-- Interchanging the steps preserves both final coordinates. The
    second coordinate is the sum of tP, nP, mP and mnH in either order. -/
theorem channel_swap (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rt : Aligned Q e t) (rn : Aligned Q e n) (rm : Aligned Q e m)
    (ra : Aligned Q e a.1 ∧ Aligned Q e a.2)
    (step : Channel Q e o t n a b) (next : Channel Q e o t m b c) :
    ∃ d, Channel Q e o t m a d ∧ Channel Q e o t n d c := by
  obtain ⟨d,reverse⟩ := channel_total w rt rm a
  refine ⟨d,reverse,?_⟩
  obtain ⟨i,r,tn,ip,nh,pr⟩ := step
  obtain ⟨j,_,tm,jb,mb,last⟩ := next
  obtain ⟨l,_,tl,lp,mh,ps⟩ := reverse
  have jl : j = l := pin (rw_exact pin (an_sum_axis w rt rm tl)) ((an_group w).single tm tl)
  subst l
  obtain ⟨v,nd,_⟩ := am_total w rn d.2
  refine ⟨i,v,tn,packet_commute w lp ip jb,nd,?_⟩
  obtain ⟨_,pt,_⟩ := am_total w ra.1 t
  obtain ⟨_,pn,_⟩ := am_total w ra.1 n
  obtain ⟨_,pm,_⟩ := am_total w ra.1 m
  obtain ⟨_,mr,_⟩ := am_total w rm r
  have first := ag_distrib w tn pt pn (aq_comm w ip ra.1)
  have second := ag_distrib w pr (aq_comm w pm rm) mr mb
  have third := ag_distrib w tm pt pm (aq_comm w lp ra.1)
  have fourth := ag_distrib w ps (aq_comm w pn rn) (packet_commute w mh nh mr) nd
  exact raq_medial w first second third fourth last

#print axioms channel_total
#print axioms channel_axis
#print axioms channel_pair
#print axioms channel_single
#print axioms channel_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
