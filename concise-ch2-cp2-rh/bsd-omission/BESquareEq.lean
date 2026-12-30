import BEBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Consecutive column equations with opposite displacements cancel
    the two odd offsets. Their common second offset has coefficient
    a² − 2p and the fourth has coefficient p². -/
theorem be_square_eq (w : rw_marked Q e o f M D P)
    (pp : am_mul Q e o p p m) (aa : am_mul Q e o a a s)
    (add : IntrinsicSum Q p p r) (sum : IntrinsicSum Q r c s)
    (au : IntrinsicSum Q a u o)
    (first : BEEq Q e o p a x y z A)
    (middle : BEEq Q e o p a y z v B)
    (last : BEEq Q e o p a z v t E)
    (rev : BEEq Q e o p u A B E J) : BEEq Q e o m c x z t J := by
  obtain ⟨i,j,k,pz,ay,xi,Aj⟩ := first
  obtain ⟨l,b,d,pv,az,yl,Bb⟩ := middle
  obtain ⟨n,h,g,pt,av,zn,Eh⟩ := last
  obtain ⟨f',q,L',pE,uB,Af,Jq⟩ := rev
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rp := ad_axis w pp
  have ra := ad_axis w aa
  have rr := an_sum_axis w rp rp add
  have rc := az_diff_axis w rr (am_closed w aa ra) sum
  obtain ⟨U,aB,_⟩ := am_total w ra B
  obtain ⟨V,ab,_⟩ := am_total w ra b
  obtain ⟨W,ad,_⟩ := am_total w ra d
  obtain ⟨R,ph,_⟩ := am_total w rp h
  obtain ⟨S,pn,_⟩ := am_total w rp n
  obtain ⟨T,pg,_⟩ := am_total w rp g
  obtain ⟨Y,rz,_⟩ := am_total w rr z
  obtain ⟨Z,cz,_⟩ := am_total w rc z
  have minus := ad_right w grp (an_swap w au) uB aB am_zero_left
  have LJ := ro_back w Jq minus
  have UW := ag_distrib w Bb aB ab ad
  have jR := ag_distrib w yl ay (packet_commute w pv av ph) ad
  have iS := ag_distrib w zn pz pn pg
  have fR := ag_distrib w Eh pE ph pg
  obtain ⟨h',kT⟩ := plus k T
  have Lw := bp_grid w Aj fR kT Af jR
  have JV := defect_assoc w LJ UW Lw
  obtain ⟨u',xS⟩ := plus x S
  have right := bp_grid w xi (an_swap w iS) kT xS (ad_right w grp add pz pz rz)
  have ZY := ad_right w grp (an_swap w sum) cz rz (am_compose w aa az ab)
  obtain ⟨v',JZ⟩ := plus J Z
  have eq := grp.cancel (an_swap w (defect_assoc w JZ ZY JV)) (an_swap w right) am_refl
  exact ⟨S,Z,u',am_compose w pp pt pn,cz,xS,(ag_rows w am_refl am_refl eq).mp JZ⟩

#print axioms be_square_eq
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
