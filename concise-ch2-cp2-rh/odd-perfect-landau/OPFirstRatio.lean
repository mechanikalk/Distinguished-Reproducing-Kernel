import OPScanRatio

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

/-- Beyond any bound, one first mark has either a larger
    cofactor or exact return at a simultaneous multiple of all
    positive inputs through the bound. -/
theorem op_first_ratio (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    ∃ y p c n q, rc_count Q e o y ∧ Smaller Q e o b y ∧ CountEven Q e o y ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e n ∧
      CountPrime Q e o p ∧ Smaller Q e o y p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
      (∀ i, Turn Q e o i → OPFirstRow Q e o i y p) ∧
      (Smaller Q e o b q ∨ SameRow Q n p ∧
        (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i b → CountDvd Q e o i y)) := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨g,a,z,t,h,m,l,r,x,j,y,c,k,u,n,v,hg,ng,bg,dg,all,da,gg,zz,tt,th,hl,gr,rt,
    ax,xg,jl,dy,xx,ck,yy,un,gv,kv,nv,bh⟩ := op_scan_parameters w two hb
  have hd := rc_succ (count_one w) two
  have ha := count_mul w hd hg da
  have hz := count_mul w hg hg gg
  have ht := count_mul w hz hz zz
  have hh := count_mul w ht ht tt
  have hm := count_mul w ht hh th
  have nz := aq_live w gg ng ng
  have nt := aq_live w zz nz nz
  obtain ⟨s,short⟩ := op_batch_exists w hd (rc_null am_refl) hh
  obtain ⟨f',long⟩ := op_batch_exists w ha (rc_null am_refl) hm
  obtain ⟨p,hp,pf,miss⟩ := op_scan_fresh w two dg hh (aq_live w tt nt nt) hm da gg gr rt th
    dy yy un gv nv ax xx ck kv short long
  obtain ⟨i,b',n',hi,_,di,si,ip,ii,be,hit,cut⟩ :=
    op_scan_root w two hg ng da hh short hm long ax hp pf miss
  obtain ⟨q,hq,pq⟩ := id hit
  obtain ⟨j',hj',dj⟩ := id di
  obtain ⟨k',hk',_,hk⟩ := id si
  have bi := (op_bound w hi hb).resolve_left
    (fun ib => read_no_back w bh (within_trans w ⟨k',hk',hk⟩ ib))
  exact ⟨i,p,b',n',q,hi,bi,⟨j',hj',(ri_double w two).mp dj⟩,ii,be,hp,ip,hq,pq,
    fun _ turn => (op_first_row_test w turn two hi di ii be).mpr ⟨hp,ip,hit⟩,
    op_scan_ratio w hb bg all hh hl (count_mul w ha hm ax) xg jl hi si ii be hp hq pq cut⟩

#print axioms op_first_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
