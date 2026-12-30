import BXAttach
import BXSeparate
import BXRule
import BXUnique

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


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

/-- One fresh prime reads the first trace. Two steps from an
    arbitrary index retain the same recurrence as the column. -/
theorem bx_rule (w : rw_marked Q e o f M D P)
    (all : ∀ p, CountPrime Q e o p → BQPrime Q e o i n q c p) :
    BXRule Q e o c (BXProduct Q e o c) := by
  have grp := an_group w
  refine ⟨fun _ _ => bx_start,?_⟩
  intro p hp
  constructor
  · intro bad x u b t first px to'
    obtain ⟨hx,nx⟩ := bx_input w first
    obtain ⟨v,second⟩ := bx_exists w all (count_mul w hp.1 hx px) (aq_live w px hp.2.1 nx)
    have vo := bx_blank w second hp bad ⟨x,hx,px⟩
    exact bx_move w second am_refl (am_trans vo (am_rev to'))
  intro good A B U scan ep' AU
  obtain ⟨_,_,R,N,z,T,_,_,read,hN,_,single,ep,Nz,NT,_,terms,_⟩ := all p hp
  have RB := grp.single ep ep'
  have TU := grp.cancel NT ((ag_rows w (single A scan) am_refl am_refl).mpr AU) RB
  have rp := cd_axis w hp.1
  have rz := az_diff_axis w (cd_axis w hN) (am_null w) Nz
  constructor
  · intro x u b t first px miss mul
    obtain ⟨a,h,step⟩ := norm_step_total w rz rp e e
    have aU := am_trans (terms.2.2.1 _ _ step) TU
    have walk : BQRepeat Q e o p z e a h := fun S base next =>
      next o e e e a h (base o am_refl) (grp.reversible.toProbeSum.zero (ra_origin w) e).1 step
    exact bx_attach w hp good read Nz (rpow_one w rp) walk first miss px
      (am_move w mul (am_rev aU) am_refl am_refl)
  intro x u b v d r s t first second px pb pu Uv tr
  obtain ⟨k,D',a,H,h,V,pow,walk,prev,pa,Da,HV⟩ := bx_separate w hp good single Nz first
  obtain ⟨l,E,J,g,Y,pe,next,one,Ea,JV,mid⟩ :=
    bx_extend w hp good read Nz rz terms pow walk prev pa Da px
  obtain ⟨_,_,G,_,Z,_,_,two,_,GV,last⟩ :=
    bx_extend w hp good read Nz rz terms pe next prev pa Ea pb
  have Yv := bx_unique w all mid second
  have Tv := am_move w Uv (am_rev TU) am_refl am_refl
  obtain ⟨L',pH,_⟩ := am_total w rp H
  obtain ⟨W,TJ,_⟩ := am_total w (ad_axis w Tv) J
  have law := terms.2.2.2.1 _ _ _ _ _ _ _ _ one two pH TJ
  have Zr := bx_scale w HV (am_move w JV am_refl am_refl Yv) GV pH TJ law pu Tv
  exact bx_move w last am_refl (grp.cancel (an_swap w Zr) (an_swap w tr) am_refl)

#print axioms bx_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
