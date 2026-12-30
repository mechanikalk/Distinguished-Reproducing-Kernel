import BYsModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g i j k l m n p q r s t u v x y z : X}
variable {F : X → X → Prop} {A B : X}

/-- Keep the two individual deletions on the original grid. The last
    comparison subtracts the two prefix losses from the position losses. -/
def BYtCell (Q : X → X → Prop) (e o A B p : X) (F : X → X → Prop)
    (x y z v : X) : Prop :=
  ∃ i j d g l m a b r s u, BYoScan Q e o A B p F x y i d ∧
    BYoScan Q e o A B p F x z j g ∧ ¬ SameRow Q i j ∧
    IntrinsicSum Q l e i ∧ IntrinsicSum Q m e j ∧
    CountDivision Q e o p l b a ∧ CountDivision Q e o p m r a ∧
    IntrinsicSum Q b r p ∧ IntrinsicSum Q i j s ∧ IntrinsicSum Q d g u ∧
    IntrinsicSum Q u v s

/-- A deletion with a prescribed position already determines a prefix
    loss, without selecting a divisor layer. -/
theorem byt_scan (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (left : BARead Q e o A B p F a s) (right : BARead Q e o A B p (BVInsert Q F x y) b u)
    (cell : BVCell Q e o p x y t) (be : IntrinsicSum Q b e a) (ut : IntrinsicSum Q u t s) :
    ∃ d, BYoScan Q e o A B p F x y t d := by
  obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨z,mz⟩ := plus m e
  have first := byj_at_grid w pp left
  have second := byj_at_grid w pp right
  obtain ⟨_,r,_,area,za,rs⟩ := byj_area w first mz
  obtain ⟨_,l,_,rest,zb,lu⟩ := byj_area w second mz
  have sum := ag_distrib w be zb (am_one_right w (ad_axis w zb)) za
  obtain ⟨g,h,⟨n,nt,div⟩,gp,hp',xy⟩ := cell
  obtain ⟨k,_,_,⟨q,hq,kq⟩,_,single⟩ :=
    (bq_grid w hp.1 hp.2.1 pp).2 g h div.2.1 div.1 gp hp'
  have kt := single t g h am_refl am_refl ⟨n,nt,div⟩
  have tq := (ag_rows w kt am_refl am_refl).mp kq
  have hn := residue_count w hp.1 div
  obtain ⟨d,qd⟩ := plus q e
  have td := az_rotate w tq qd mz
  obtain ⟨i,ld⟩ := plus l d
  have is' := bp_grid w lu (an_swap w td) sum ld ut
  have ir := (an_group w).cancel (an_swap w is') (an_swap w rs) am_refl
  exact ⟨d,m,z,a,s,b,u,r,l,pp,mz,first,second,⟨g,h,⟨n,nt,div⟩,gp,hp',xy⟩,
    be,ut,area,rest,(ag_rows w am_refl am_refl ir).mp ld,td,
    rc_succ hn nt,roc_live w hn nt,⟨q,hq,tq⟩,rc_succ hq qd,roc_live w hq qd,
    ⟨n,hn,bp_swap w (an_swap w nt) tq (an_swap w qd)⟩⟩

theorem byt_cells (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (list : BVList Q e o A B k F) (pt : BUPoint Q e o A B x y)
    (fresh : BVFresh Q F x) (ny : ¬ SameRow Q y o) (neg : IntrinsicSum Q y z o) :
    BVOutside Q e o (fun p => ∃ v, BYtCell Q e o A B p F x y z v) := by
  refine bv_map (bor_signs w hA hB list pt fresh ny neg) ?_
  rintro p hp ⟨_,_,_,_,_,_,i,j,l,m,a,b,r,old,left,right,dc,gc,_,ui,vj,_,
    yi,zj,diff,li,mj,first,second,br,_⟩
  obtain ⟨d,one⟩ := byt_scan w hp old left yi dc ui
  obtain ⟨g,two⟩ := byt_scan w hp old right zj gc vj
  have grp := an_group w
  obtain ⟨s,ij⟩ := grp.reversible.toProbeSum.total i j
  obtain ⟨u,dg⟩ := grp.reversible.toProbeSum.total d g
  obtain ⟨v,uv⟩ := grp.reversible.onto u s
  exact ⟨v,i,j,d,g,l,m,a,b,r,s,u,one,two,diff,li,mj,first,second,br,ij,dg,uv⟩

/-- After removing the unit step, the first prefix loss plus the
    common remainder is p times the opposite quotient. -/
theorem byt_offset (w : rw_marked Q e o f M D P)
    (scan : BYoScan Q e o A B p F x y i d)
    (li : IntrinsicSum Q l e i) (mj : IntrinsicSum Q m e j)
    (first : CountDivision Q e o p l b a) (second : CountDivision Q e o p m r a)
    (br : IntrinsicSum Q b r p) (aa : IntrinsicSum Q a a n) (ne : IntrinsicSum Q n e k) :
    IntrinsicSum Q d k j := by
  obtain ⟨_,_,_,_,_,_,_,_,pp,hz,_,_,_,_,_,_,_,_,loss,_⟩ := scan
  obtain ⟨_,_,_,_,pb,la⟩ := first
  obtain ⟨_,_,_,R,pr,ma⟩ := second
  have full := ag_distrib w br pb pr pp
  have grp := an_group w
  obtain ⟨_,ld⟩ := grp.reversible.toProbeSum.total l d
  have size := rc_injective w (bp_swap w li loss ld) hz am_refl
  obtain ⟨_,ad⟩ := grp.reversible.toProbeSum.total a d
  have eq := grp.cancel (az_rotate w la ad ((ag_rows w am_refl am_refl size).mp ld)) full am_refl
  have da : IntrinsicSum Q d a R := an_swap w ((ag_rows w am_refl am_refl eq).mp ad)
  exact az_rotate w (az_rotate w da aa ma) ne mj

/-- The two square terms cancel. The remaining difference is twice
    the successor of the doubled abscissa representative. -/
theorem byt_area (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (cell : BYtCell Q e o A B p F x y z v) :
    ∃ a j k, rc_count Q e o a ∧ Smaller Q e o a p ∧ BVAt Q e o p x a ∧
      IntrinsicSum Q a a j ∧ IntrinsicSum Q j e k ∧ IntrinsicSum Q k k v := by
  obtain ⟨i,j,d,g,l,m,a,b,r,s,u,left,right,_,li,mj,first,second,br,ij,dg,uv⟩ := cell
  have grp := an_group w
  obtain ⟨n,aa⟩ := grp.reversible.toProbeSum.total a a
  obtain ⟨k,ne⟩ := grp.reversible.toProbeSum.total n e
  have dj := byt_offset w left li mj first second br aa ne
  have gi := byt_offset w right mj li second first (an_swap w br) aa ne
  obtain ⟨_,kk⟩ := grp.reversible.toProbeSum.total k k
  have eq := grp.cancel (bp_grid w dj gi (an_swap w ij) dg kk) uv am_refl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,pos,_,_,atX,_⟩,_⟩ := left
  have index : BQCell Q e o p i a b := ⟨l,li,first⟩
  have same := (bq_cell_unique w hp.1 pos index am_refl).1
  exact ⟨a,n,k,first.2.1,first.2.2.1,bv_at_move w atX am_refl same,aa,ne,
    (ag_rows w am_refl am_refl eq).mp kk⟩

#print axioms BYtCell
#print axioms byt_scan
#print axioms byt_cells
#print axioms byt_offset
#print axioms byt_area
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
