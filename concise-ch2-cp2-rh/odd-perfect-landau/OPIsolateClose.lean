import OPIsolateCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Use the two bounds at the preceding prime count on the
    same least prime. The full power is either at most S, or
    its removal forces the comparison excluded above. -/
theorem op_isolate_close {B T H I E C S F R Z L Y : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (ki : IntrinsicSum Q k e i)
    (hB : rc_count Q e o B) (be : IntrinsicSum Q B e C)
    (bt : am_mul Q e o B i T) (bf : am_mul Q e o B T F)
    (first : OPIsolate Q e o d l k F H)
    (hh : IntrinsicSum Q H H I) (it : am_mul Q e o I T E) (el : Within Q e o E L)
    (ic : am_mul Q e o I C S) (bs : am_mul Q e o B S R)
    (second : OPIsolate Q e o d l k R Y)
    (sy : am_mul Q e o S Y Z) (zl : Within Q e o Z L)
    (hL : rc_count Q e o L) (nL : ¬ SameRow Q L o) :
    OPIsolate Q e o d l i B L := by
  refine ⟨hL,nL,?_⟩
  intro n c s read odd few test
  rcases hs_row_cases w n e with ne|ne
  · exact op_isolate_unit w hL nL ne
  obtain ⟨hn,_,hs⟩ := count_read_counts w read.2
  obtain ⟨r,_,bn⟩ := cd_mul w hB hn
  obtain ⟨z,_,bz⟩ := cd_mul w hB hs
  obtain ⟨p,hp,pn,pt,_⟩ := op_tail_point w read few hB bt bn bz
    (op_isolate_choose w hB hL nL read ne test bn bz)
  obtain ⟨q,a,m,h,b,j,u,_,pow,am,free,power,base,_,bu⟩ := op_split_read w hp read
  have ha := (count_read_counts w power.2).1
  have hm := (count_read_counts w base.2).1
  have mn : CountDvd Q e o m n := ⟨a,ha,aq_comm w am (cd_axis w hm)⟩
  have om := fun dm => odd (cd_trans w dm mn)
  obtain ⟨k',ki',rest⟩ := op_tail_remove w few hp pn mn free
  have next := op_tail_move w rest (rc_injective w ki' ki am_refl)
  have hS := count_mul w (count_add w first.1 first.1 hh) (rc_succ hB be) ic
  rcases op_bound w ha hS with small|⟨g,hg,_,sg⟩
  · exact op_isolate_small w hB hS bs sy zl second test power base am bu om next small
  exact (op_isolate_cut w two three four hB be bf first hh it el ic ⟨g,hg,sg⟩ hL nL test hp
    (fun dp => odd (cd_trans w dp pn)) pt pow power base am bu om next).elim

#print axioms op_isolate_close
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
