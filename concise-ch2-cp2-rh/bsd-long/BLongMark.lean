import BLongResidue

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

/-- Test only the error of the long-spacing sum against the
    remaining affine count c. No depth, length, independence
    predicate or asymptotic test enters this local observation. -/
def BLongAt (Q : X → X → Prop) (e o A B : X) (H G : X → X → Prop) (p : X) : Prop :=
  ∃ c N r n t m l E v u δ, BVTally Q e o A B p H N ∧ IntrinsicSum Q c e N ∧
    IntrinsicSum Q p e r ∧ am_mul Q e o r r n ∧ am_mul Q e o n r t ∧
    rc_count Q e o m ∧ ¬ CountDvd Q e o p m ∧ am_mul Q e o p m l ∧
    rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o r l ∧
    BLongError Q e o G p r n l t E ∧ am_mul Q e o m c v ∧ am_mul Q e o t v u ∧
    IntrinsicSum Q E δ u ∧ BPEven Q e o p δ

/-- There is one finite prime exception for the actual layer
    and fixed list. At every other prime, even a single successful
    choice of clearing detects divisibility of the length difference. -/
theorem blong_gap (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (marks : BCuList Q e o A B s H)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j G)
    (sd : IntrinsicSum Q s d j) :
    BVOutside Q e o (fun p => BLongAt Q e o A B H G p ↔ BPEven Q e o p d) := by
  have law := bu_reading w hA hB mask
  have layer := law.2.2.2 j G path
  have hd := bpo_diff w (.inl (bo_layer w law.1 path).1) (.inl (bsg_length marks)) (an_swap w sd)
  have plus := (an_group w).reversible.toProbeSum.total
  refine bv_map (bv_join w (bv_keep ((bu_mask w hA hB).2 h mask).1 nh)
    (bcu_loss w hA hB marks)) ?_
  rintro p hp ⟨ph,loss⟩
  obtain ⟨N,grid,_⟩ := (law.2.1 p hp).1
  obtain ⟨R,rest,rs⟩ := loss N grid
  obtain ⟨T,ep⟩ := plus e p
  obtain ⟨z,tj⟩ := plus T j
  obtain ⟨x,px⟩ := layer.1.1 p hp.1 hp.2.1
  have nx := layer.2.2.1 p N T z x hp ph grid ep tj px
  constructor
  · rintro ⟨c,k,r,n,t,m,l,E,v,u,δ,tally,ce,pr,rr,nt,hm,miss,pm,_,_,_,err,mc,tv,split,hit⟩
    obtain ⟨q,cx⟩ := plus c x
    have pd := bsg_balance w ((ag_rows w am_refl am_refl (bv_single w tally rest)).mp ce)
      rs nx ep tj sd cx
    exact (blong_residue w layer.1 hp pr rr nt hm miss pm px cx hd pd err mc tv split).mp hit
  intro ev
  obtain ⟨c,ec⟩ := (an_group w).reversible.onto e R
  obtain ⟨q,cx⟩ := plus c x
  have ce := an_swap w ec
  have pd := bsg_balance w ce rs nx ep tj sd cx
  have pr := an_swap w ep
  have hr := rc_succ hp.1 pr
  obtain ⟨n,hn,rr⟩ := cd_mul w hr hr
  obtain ⟨t,ht,nt⟩ := cd_mul w hn hr
  obtain ⟨m,l,hm,miss,pm,hl,nl,cover⟩ := blong_cover w hp pr
  obtain ⟨E,err⟩ := blong_error w layer.1 hp.1 pr rr nt hl cover
  obtain ⟨v,mc,_⟩ := am_total w (cd_axis w hm) c
  obtain ⟨u,tv,_⟩ := am_total w (cd_axis w ht) v
  obtain ⟨δ,split⟩ := (an_group w).reversible.onto E u
  exact ⟨c,R,T,n,t,m,l,E,v,u,δ,rest,ce,pr,rr,nt,hm,miss,pm,hl,nl,cover,err,mc,tv,split,
    (blong_residue w layer.1 hp pr rr nt hm miss pm px cx hd pd err mc tv split).mpr ev⟩

#print axioms BLongAt
#print axioms blong_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
