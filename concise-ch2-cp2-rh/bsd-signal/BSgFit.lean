import BSgResidue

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

/-- If the layer is j, deleting s cells leaves c + G(p) = p + (j - s). -/
theorem bsg_balance (w : rw_marked Q e o f M D P)
    (ce : IntrinsicSum Q c e r) (rs : IntrinsicSum Q r s N)
    (nx : IntrinsicSum Q N x z) (ep : IntrinsicSum Q e p t) (tj : IntrinsicSum Q t j z)
    (sd : IntrinsicSum Q s d j) (cx : IntrinsicSum Q c x q) : IntrinsicSum Q p d q := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨b,cs⟩ := plus c s
  obtain ⟨a,qs⟩ := plus q s
  have ea := az_rotate w (az_rotate w (an_swap w ce) cs rs) (bp_swap w cx qs cs) nx
  obtain ⟨u,pd⟩ := plus p d
  obtain ⟨v,us⟩ := plus u s
  have ev := az_rotate w ep (az_rotate w pd (an_swap w sd) us) tj
  exact (ag_rows w am_refl am_refl (grp.cancel (an_swap w us) (an_swap w qs) (grp.cancel ev ea am_refl))).mp pd

theorem bsg_length (marks : BCuList Q e o A B s H) : rc_count Q e o s :=
  marks (fun n _ => rc_count Q e o n) (fun _ io => rc_null io)
    (fun _ _ _ _ _ hi ij _ _ => rc_succ hi ij)

/-- Compute the discrepancy on a common set of primes. In particular
    the test can be instantiated with an actual clearing and total. -/
theorem bsg_gap (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (marks : BCuList Q e o A B s H)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j G) (sd : IntrinsicSum Q s d j) :
    BVOutside Q e o (fun p => BSgAt Q e o A B H G p ↔ BPEven Q e o p d) := by
  have law := bu_reading w hA hB mask
  have layer := law.2.2.2 j G path
  have hd := bpo_diff w (.inl (bo_layer w law.1 path).1) (.inl (bsg_length marks)) (an_swap w sd)
  have plus := (an_group w).reversible.toProbeSum.total
  refine bv_map (bv_join w (bv_keep ((bu_mask w hA hB).2 h mask).1 nh)
    (bcu_loss w hA hB marks)) ?_
  rintro p hp ⟨ph,loss⟩
  obtain ⟨N,grid,_⟩ := (law.2.1 p hp).1
  obtain ⟨r,rest,rs⟩ := loss N grid
  obtain ⟨t,ep⟩ := plus e p
  obtain ⟨z,tj⟩ := plus t j
  obtain ⟨x,px⟩ := layer.1.1 p hp.1 hp.2.1
  have nx := layer.2.2.1 p N t z x hp ph grid ep tj px
  constructor
  · rintro ⟨c,k,tally,ce,check⟩
    obtain ⟨q,cx⟩ := plus c x
    have pd := bsg_balance w ((ag_rows w am_refl am_refl (bv_single w tally rest)).mp ce)
      rs nx ep tj sd cx
    obtain ⟨m,l,hm,miss,pm,_,_,cover⟩ := bcn_residue_cover w hp
    obtain ⟨a,read⟩ := bcn_average_read w layer.1 hp.1 cover
    obtain ⟨v,mc,_⟩ := am_total w (cd_axis w hm) c
    obtain ⟨u,av⟩ := plus a v
    exact (bsg_test w layer.1 hp hm miss pm px cx hd pd read mc av).mp
      (check m l a v u hm miss pm read mc av)
  intro ev
  obtain ⟨c,ec⟩ := (an_group w).reversible.onto e r
  obtain ⟨q,cx⟩ := plus c x
  have pd := bsg_balance w (an_swap w ec) rs nx ep tj sd cx
  refine ⟨c,r,rest,an_swap w ec,?_⟩
  intro m l a v u hm miss pm read mc av
  exact (bsg_test w layer.1 hp hm miss pm px cx hd pd read mc av).mpr ev

/-- A fixed nonzero whole row cannot vanish at all retained primes. -/
theorem bsg_zero (w : rw_marked Q e o f M D P) (hd : Whole Q e o d) :
    BVOutside Q e o (fun p => BPEven Q e o p d) ↔ SameRow Q d o := by
  constructor
  · intro out
    refine (hs_row_cases w d o).resolve_right ?_
    intro nd
    rcases hd with pos|⟨a,ha,ad⟩
    · obtain ⟨p,_,hp,_,ev,miss⟩ := bv_witness w (bv_join w out (bv_keep pos nd))
      exact miss (bp_even_count w hp pos ev)
    have na := fun ao => nd ((rc_add_zero w ao).mp (an_swap w ad))
    obtain ⟨p,_,hp,_,ev,miss⟩ := bv_witness w (bv_join w out (bv_keep ha na))
    exact miss (bp_even_count w hp ha (bp_even_neg w ev (an_swap w ad)))
  exact fun zero => bv_all w (fun _ hp => bhc_signed (cd_zero w hp.1 zero))

theorem bsg_fit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (marks : BCuList Q e o A B s H)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j G) :
    BSgFit Q e o A B H G ↔ SameRow Q s j := by
  obtain ⟨d,sd⟩ := (an_group w).reversible.onto s j
  have gap := bsg_gap w hA hB mask nh marks path sd
  have hj := (bo_layer w (bu_reading w hA hB mask).1 path).1
  have zero := bsg_zero w (bpo_diff w (.inl hj) (.inl (bsg_length marks)) (an_swap w sd))
  constructor
  · intro fit
    have eq := zero.mp (bv_map (bv_join w gap fit) (fun _ _ pair => pair.1.mp pair.2))
    exact (rc_add_zero w eq).mp sd
  intro sj
  have so := (rc_add_zero w (show SameRow Q o o from am_refl)).mpr sj
  exact bv_map (bv_join w gap (zero.mpr ((an_group w).cancel sd so am_refl)))
    (fun _ _ pair => pair.1.mpr pair.2)

#print axioms bsg_balance
#print axioms bsg_length
#print axioms bsg_gap
#print axioms bsg_zero
#print axioms bsg_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
