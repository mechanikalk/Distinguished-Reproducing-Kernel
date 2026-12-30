import BYjArea
import BPyStep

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
variable {A B : X} {F G : X → X → Prop}

/-- One insertion at its original cell t. The loss in the sum of positions
    and the loss in the sum of prefix counts add to the same successor z
    of the square m, while the signed second difference rises by one. -/
def BYjCell (Q : X → X → Prop) (e o A B p : X) (F G : X → X → Prop) (x y m z : X) : Prop :=
  ∃ a s b u t v j d r l, CountRead Q e o (BVLeft Q e o A B p F) m a s ∧
    CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x y)) m b u ∧
    BVCell Q e o p x y t ∧ IntrinsicSum Q b e a ∧ IntrinsicSum Q u t s ∧
    BGdJump Q e o (BOTotal Q e o G) p v ∧
    BGdJump Q e o (BOTotal Q e o (BODiv Q e o G)) p j ∧
    IntrinsicSum Q a v p ∧ IntrinsicSum Q b j p ∧ IntrinsicSum Q v e j ∧
    BOTotal Q e o (BFsKeep Q o (BVLeft Q e o A B p F) (BAOnes Q e)) m r ∧
    BOTotal Q e o (BFsKeep Q o (BVLeft Q e o A B p (BVInsert Q F x y)) (BAOnes Q e)) m l ∧
    IntrinsicSum Q l d r ∧ IntrinsicSum Q t d z ∧
    rc_count Q e o t ∧ ¬ SameRow Q t o ∧ Within Q e o t m ∧
    rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d m

/-- Keep both outputs of the original scan when using the supplied
    representative of the common square. -/
theorem byj_at_grid (w : rw_marked Q e o f M D P) (pp : am_mul Q e o p p m)
    (read : BARead Q e o A B p F a s) : CountRead Q e o (BVLeft Q e o A B p F) m a s := by
  obtain ⟨n,square,scan⟩ := read
  have nm := am_congr w square pp am_refl am_refl
  rcases count_read_cases scan with ⟨no,ao,so⟩|⟨k,c,u,hk,prev,kn,last⟩
  · exact count_read_start (am_trans (am_rev nm) no) ao so
  refine count_read_next hk prev ((ag_rows w am_refl am_refl nm).mp kn) ?_
  rcases last with ⟨yes,ca,us⟩|⟨miss,ca,us⟩
  · exact .inl ⟨bv_left_move w yes nm,ca,(ag_rows w am_refl nm am_refl).mp us⟩
  exact .inr ⟨fun hit => miss (bv_left_move w hit (am_rev nm)),ca,us⟩

theorem byj_cell (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pp : am_mul Q e o p p m) (mz : IntrinsicSum Q m e z)
    (step : BPyStep Q e o A B p F G x y) : BYjCell Q e o A B p F G x y m z := by
  obtain ⟨a,s,b,u,t,v,j,left,right,cell,be,ut,old,new,av,bj,vj⟩ := step
  have first := byj_at_grid w pp left
  have second := byj_at_grid w pp right
  obtain ⟨_,r,α,area,za,rs⟩ := byj_area w first mz
  obtain ⟨_,l,β,rest,zb,lu⟩ := byj_area w second mz
  have sum := ag_distrib w be zb (am_one_right w (ad_axis w zb)) za
  obtain ⟨g,h,⟨n,nt,div⟩,gp,hp',xy⟩ := cell
  obtain ⟨k,_,_,⟨q,hq,kq⟩,_,single⟩ :=
    (bq_grid w hp.1 hp.2.1 pp).2 g h div.2.1 div.1 gp hp'
  have kt := single t g h am_refl am_refl ⟨n,nt,div⟩
  have tq := (ag_rows w kt am_refl am_refl).mp kq
  have hn : rc_count Q e o n := by
    obtain ⟨hh,hg,_,_,ph,ng⟩ := div
    exact count_add w (count_mul w hp.1 hh ph) hg ng
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,qd⟩ := plus q e
  have td := az_rotate w tq qd mz
  obtain ⟨i,ld⟩ := plus l d
  have is' := bp_grid w lu (an_swap w td) sum ld ut
  have ir := (an_group w).cancel (an_swap w is') (an_swap w rs) am_refl
  exact ⟨a,s,b,u,t,v,j,d,r,l,first,second,⟨g,h,⟨n,nt,div⟩,gp,hp',xy⟩,
    be,ut,old,new,av,bj,vj,area,rest,(ag_rows w am_refl am_refl ir).mp ld,td,
    rc_succ hn nt,roc_live w hn nt,⟨q,hq,tq⟩,rc_succ hq qd,roc_live w hq qd,
    ⟨n,hn,bp_swap w (an_swap w nt) tq (an_swap w qd)⟩⟩

#print axioms BYjCell
#print axioms byj_at_grid
#print axioms byj_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
