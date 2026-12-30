import BObBase
import BObTranspose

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The cut and its predecessor are forced by the row of r.
    Compare the same spacings at the two representatives of that
    predecessor before subtracting the first r contributions. -/
theorem bob_read_data (w : rw_marked Q e o f M D P) (data : BOData Q e o G) :
    BOData Q e o (BObRead Q e o G) := by
  have grp := an_group w
  have sums := bo_sum_data w (bo_repeat_data w data)
  refine ⟨?_,?_,?_⟩
  · intro r hr nr
    obtain ⟨s,rs⟩ := grp.reversible.toProbeSum.total r e
    obtain ⟨N,hN,rS⟩ := cd_mul w hr (rc_succ hr rs)
    obtain ⟨n,hn,nN⟩ := (rc_cases hN).resolve_left (aq_live w rS nr (roc_live w hr rs))
    obtain ⟨u,all⟩ := bo_exists w sums (rc_null am_refl) hn
    obtain ⟨v,front⟩ := bo_exists w (bk_at_data w data hn) (rc_null am_refl) hr
    obtain ⟨z,vz⟩ := grp.reversible.onto v u
    exact ⟨z,s,N,n,u,v,rs,rS,hn,nN,all,front,vz⟩
  · rintro _ _ _ _ ⟨_,_,_,_,_,_,_,hn,_,all,front,vz⟩
    exact bpo_diff w (bo_signed w sums all) (bo_signed w (bk_at_data w data hn) front)
      (an_swap w vz)
  rintro r r' x y hr nr rr ⟨s,N,n,u,v,rs,rS,hn,nN,all,front,vx⟩
    ⟨s',N',m,u',v',rs',rS',hm,mN,all',front',vy⟩
  have ss := grp.single ((ag_rows w rr am_refl am_refl).mp rs) rs'
  have nm := rc_injective w nN mN (am_congr w rS rS' rr ss)
  have uu := bo_prefix w am_refl (fun i j p q hi ni _ => sums.2.2 i j p q hi ni) all all' nm
  have vv : SameRow Q v v' := by
    refine bo_prefix w am_refl ?_ front front' rr
    intro i j a b hi ni _ ij ia jb
    have out := bk_at_data w data hm
    obtain ⟨c,ic⟩ := out.1 i hi ni
    have col := bo_sum_data w (bk_stride w data hi ni)
    exact am_trans (bo_prefix w am_refl
      (fun d g p q hd nd _ => col.2.2 d g p q hd nd) ia ic nm)
      (out.2.2 i j c b hi ni ij ic jb)
  exact grp.cancel ((ag_rows w vv am_refl am_refl).mp vx) vy uu

/-- Recover the transposed tail at the specified product, keeping
    precisely the signed difference in the given reading. -/
theorem bob_read (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (rs : IntrinsicSum Q r e s) (rS : am_mul Q e o r s N)
    (read : BObRead Q e o G r z) :
    ∃ n, rc_count Q e o n ∧ IntrinsicSum Q n e N ∧
      BOScan Q e o (BLAt Q e o (BLongAfter Q e o r) G n) o r z := by
  obtain ⟨s',N',n,u,v,rs',rS',hn,nN',all,front,vz⟩ := read
  have grp := an_group w
  have NN := am_congr w rS' rS am_refl (grp.single rs' rs)
  have nN := (ag_rows w am_refl am_refl NN).mp nN'
  obtain ⟨z',tail,vz'⟩ := bob_transpose w data hr nr rs rS hn nN all front
  exact ⟨n,hn,nN,ba_fold_move w tail (grp.cancel vz' vz am_refl)⟩

/-- The same input supplies both adjacent readings and the factor
    multiplying the common scale. -/
theorem bob_supply (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) :
    ∃ c z, BObEdge Q e o G r c z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have src := bob_read_data w data
  obtain ⟨s,rs⟩ := plus r e
  obtain ⟨t,st⟩ := plus s e
  have hs := rc_succ hr rs
  have ht := rc_succ hs st
  obtain ⟨N,hN,rS⟩ := cd_mul w hr hs
  obtain ⟨c,_,Nt⟩ := cd_mul w hN ht
  obtain ⟨R,hR,rr⟩ := cd_mul w hr hr
  obtain ⟨T,hT,tt⟩ := cd_mul w ht ht
  obtain ⟨x,rx⟩ := src.1 r hr nr
  obtain ⟨y,sy⟩ := src.1 s hs (roc_live w hr rs)
  obtain ⟨a,Tx,_⟩ := am_total w (cd_axis w hT) x
  obtain ⟨b,Ry,_⟩ := am_total w (cd_axis w hR) y
  obtain ⟨z,az⟩ := grp.reversible.onto a b
  exact ⟨c,z,s,t,N,R,T,x,y,a,b,rs,st,rS,Nt,rr,tt,rx,sy,Tx,Ry,az⟩

theorem bob_valid (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (edge : BObEdge Q e o G r c z) :
    rc_count Q e o c ∧ ¬ SameRow Q c o ∧ Whole Q e o z := by
  obtain ⟨s,t,N,R,T,x,y,a,b,rs,st,rS,Nt,rr,tt,rx,sy,Tx,Ry,az⟩ := edge
  have src := bob_read_data w data
  have hs := rc_succ hr rs
  have ns := roc_live w hr rs
  have ht := rc_succ hs st
  have ha := whole_mul w (.inl (count_mul w ht ht tt)) (src.2.1 r x hr nr rx) Tx
  have hb := whole_mul w (.inl (count_mul w hr hr rr)) (src.2.1 s y hs ns sy) Ry
  exact ⟨count_mul w (count_mul w hr hs rS) ht Nt,
    aq_live w Nt (aq_live w rS nr ns) (roc_live w hs st),bpo_diff w hb ha (an_swap w az)⟩

/-- Changing representatives in either adjacent total preserves
    both the factor and the signed difference. -/
theorem bob_unique (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (edge : BObEdge Q e o G r c z) (edge' : BObEdge Q e o G r c₁ z₁) :
    SameRow Q c c₁ ∧ SameRow Q z z₁ := by
  obtain ⟨s,t,N,R,T,x,y,a,b,rs,st,rS,Nt,rr,tt,rx,sy,Tx,Ry,az⟩ := edge
  obtain ⟨s',t',N',R',T',x',y',a',b',rs',st',rS',Nt',rr',tt',rx',sy',Tx',Ry',az'⟩ := edge'
  have grp := an_group w
  have same := (bob_read_data w data).2.2
  have ss := grp.single rs rs'
  have ts := grp.single ((ag_rows w ss am_refl am_refl).mp st) st'
  have cc := am_congr w Nt Nt' (am_congr w rS rS' am_refl ss) ts
  have xx := same r r x x' hr nr am_refl rx rx'
  have yy := same s s' y y' (rc_succ hr rs) (roc_live w hr rs) ss sy sy'
  have aa := am_congr w Tx Tx' (am_congr w tt tt' ts ts) xx
  have bb := am_congr w Ry Ry' (am_congr w rr rr' am_refl am_refl) yy
  exact ⟨cc,grp.cancel ((ag_rows w aa am_refl am_refl).mp az) az' bb⟩

#print axioms bob_read_data
#print axioms bob_read
#print axioms bob_supply
#print axioms bob_valid
#print axioms bob_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
