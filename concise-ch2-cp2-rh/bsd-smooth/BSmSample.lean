import BSmRoom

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

/-- Place an arbitrary positive m at a multiple of a fresh prime
    in an arbitrarily late square. If m+1 ≤ r and p = r+1 then
    pm = rm + m ≤ rm + r ≤ r². -/
theorem bsm_sample (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hm : rc_count Q e o m) :
    ∃ r z p n, rc_count Q e o r ∧ Within Q e o b r ∧ am_mul Q e o r r z ∧
      CountPrime Q e o p ∧ ¬ Within Q e o p r ∧ am_mul Q e o p m n ∧ Within Q e o n z := by
  obtain ⟨a,ma⟩ := (an_group w).reversible.toProbeSum.total m e
  have ha := rc_succ hm ma
  obtain ⟨l,hl,both⟩ := bb_middle_after w hb ha
  obtain ⟨r,z,p,hr,lr,rr,hp,rp,_⟩ := bsm_room w hl
  obtain ⟨br,ar,_⟩ := both r lr
  obtain ⟨n,_,pm⟩ := cd_mul w hp.1 hm
  obtain ⟨u,_,rm⟩ := cd_mul w hr hm
  obtain ⟨v,_,ra⟩ := cd_mul w hr ha
  have mr := within_trans w ⟨e,count_one w,ma⟩ ar
  have nv := bds_harmonic_add w (bo_inside w) mr
    (ad_right w (an_group w) rp rm am_one_left pm)
    (ag_distrib w ma rm (am_one_right w (cd_axis w hr)) ra)
  exact ⟨r,z,p,n,hr,br,rr,hp,read_no_back w ⟨e,count_one w,am_one_live w,rp⟩,
    pm,within_trans w nv (be_mono w hr ar ra rr)⟩

/-- At pm only the p column can survive. Its unit weight gives
    exactly the original reading at m, with either sign. -/
theorem bsm_at (w : rw_marked Q e o f M D P)
    (data : BOData Q e o I)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (cover : BACovers Q e o r t)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (pm : am_mul Q e o p m n) (nz : Within Q e o n z)
    (mx : I m x)
    (pass : BDsPass Q e o I (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) n y) :
    SameRow Q x y := by
  have hn := count_mul w hp.1 hm pm
  have nn := aq_live w pm hp.2.1 nm
  have pn : CountDvd Q e o p n := ⟨m,hm,pm⟩
  have weights := bfs_keep w (ba_ones w) (bqr_test w ht nt)
  refine bqr_single w (bl_cols w data weights hn nn) hp.1 hp.2.1
    (divisor_within w hp.1 nn pn) ?_ ?_ pass
  · exact ⟨e,x,.inl ⟨bqr_fresh w hp pt,am_refl⟩,.inl ⟨m,hm,pm,mx⟩,am_one_left⟩
  intro q u hq nq _ diff qu
  refine (hs_row_cases w u o).resolve_right ?_
  intro nu
  obtain ⟨prime,qt,qn⟩ := bqr_live w hr rr cover nn nz hq nq qu nu
  exact diff (bqr_unique w hr rr cover hn nn nz hp pt pn prime qt qn)

#print axioms bsm_sample
#print axioms bsm_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
