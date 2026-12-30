import BBRead
import BBMove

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- At p itself the factor is the affine count. At each further
    power it is the preceding index times the projective count. -/
def BBValue (Q : X → X → Prop) (e o p N d x : X) : Prop :=
  (SameRow Q d e ∧ IntrinsicSum Q x e N) ∨
  (CountDvd Q e o p d ∧ am_mul Q e o d N x)

theorem bb_identity (w : rw_marked Q e o f M D P)
    (rel : BEEq Q e o p a m o o v) : SameRow Q v m := by
  obtain ⟨l,r,s,po,ao,ml,vr⟩ := rel
  exact am_trans ((rc_add_zero w ((am_zero w ao).mpr (.inr am_refl))).mp vr)
    (am_rev ((rc_add_zero w ((am_zero w po).mpr (.inr am_refl))).mp ml))

/-- At b = p d and n = b m, the two earlier indices in the filter
    are d m and, when p divides d, (d/p) m. -/
theorem bb_compute (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hN : rc_count Q e o N)
    (Na : IntrinsicSum Q N a T) (ep : IntrinsicSum Q e p T)
    (hd : rc_count Q e o d) (pd : am_mul Q e o p d b) (hx : rc_count Q e o x)
    (value : BBValue Q e o p N d x)
    (hm : rc_count Q e o m) (pm : ¬ CountDvd Q e o p m)
    (bm : am_mul Q e o b m n)
    (rel : ∀ y z, BKStride Q e o (BLIndex Q) p n y →
      BKStride Q e o (BKStride Q e o (BLIndex Q) p) p n z → BEEq Q e o p a n y z v) :
    am_mul Q e o x m v := by
  have grp := an_group w
  obtain ⟨u,hu,dm⟩ := cd_mul w hd hm
  have pu := bhc_assoc w pd dm bm
  rcases value with ⟨de,xe⟩|⟨⟨q,hq,pq⟩,dN⟩
  · have um := am_congr w dm am_one_left de am_refl
    have pM := am_move w pu am_refl um am_refl
    obtain ⟨l,r,s,po,am',nl,vr⟩ := rel m o (.inl ⟨m,hm,pM,am_refl⟩)
      (.inl ⟨m,hm,pM,.inr ⟨pm,am_refl⟩⟩)
    obtain ⟨t,xa⟩ := grp.reversible.toProbeSum.total x a
    have te := bp_swap w xe Na xa
    have tp := grp.cancel (an_swap w te) ep am_refl
    have ns := (rc_add_zero w ((am_zero w po).mpr (.inr am_refl))).mp nl
    obtain ⟨c,_,xm⟩ := cd_mul w hx hm
    have cr := ad_right w grp xa xm am' (am_move w pM (am_rev tp) am_refl ns)
    exact am_move w xm am_refl am_refl (grp.cancel (an_swap w cr) (an_swap w vr) am_refl)
  obtain ⟨z,hz,qm⟩ := cd_mul w hq hm
  have pz := bhc_assoc w pq qm dm
  obtain ⟨l,r,s,pl,au,nl,vr⟩ := rel u z (.inl ⟨u,hu,pu,am_refl⟩)
    (.inl ⟨u,hu,pu,.inl ⟨z,hz,pz,am_refl⟩⟩)
  have lu := am_congr w pl pz am_refl am_refl
  obtain ⟨j,_,Tu⟩ := cd_mul w (rc_succ hp.1 (an_swap w ep)) hu
  obtain ⟨i,_,Nu⟩ := cd_mul w hN hu
  have Ts := grp.single (ad_right w grp (an_swap w ep) pu am_one_left Tu)
    ((ag_rows w am_refl lu am_refl).mp nl)
  have sum := ad_right w grp Na Nu au (am_move w Tu am_refl am_refl Ts)
  have iv := grp.cancel (an_swap w sum) (an_swap w vr) am_refl
  exact am_move w (am_compose w (aq_comm w dN (cd_axis w hN)) dm Nu) am_refl am_refl iv

theorem bb_kept (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h) (grid : BUCount Q e o A B p N)
    (pow : rpow_at Q e o p k d) (pd : am_mul Q e o p d b) :
    ∃ x, rc_count Q e o x ∧ BBValue Q e o p N d x ∧
      BBBlock Q e o p b x (BLWeight Q e o (BUCoeff Q e o A B h)) := by
  have data := bu_data w (bu_law w hA hB hh)
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have ret := bl_reproduce w data unit
  obtain ⟨g,hg,ph⟩ := cd_mul w hp.1 hh
  have law := bu_law w hA hB hg
  have one : BUCoeff Q e o A B g e e := bu_start am_refl am_refl
  obtain ⟨_,c,_,_,read,ce⟩ := id grid
  have hc := (count_read_counts w read).2.1
  have hN := rc_succ hc ce
  obtain ⟨T,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  obtain ⟨a,pa,Na⟩ := bu_prime w hp hN grid keep ep
  have ha := data.2.1 p a hp.1 hp.2.1 pa
  have rel := (be_column w hA hB hh hp keep ph pa).2
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨x,hx,value⟩ : ∃ x, rc_count Q e o x ∧ BBValue Q e o p N d x := by
    rcases rpow_cases pow with ⟨_,de⟩|⟨i,u,old,_,pu⟩
    · exact ⟨c,hc,.inl ⟨de,ce⟩⟩
    obtain ⟨v,hv,dN⟩ := cd_mul w hd hN
    exact ⟨v,hv,.inr ⟨⟨u,(tally_input w ((multiplicity_power w hp old p).1 am_refl)).1,pu⟩,dN⟩⟩
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  have next := rpow_succ pow kj pd
  refine ⟨x,hx,value,bb_read w (bu_data w law) one (bl_data w data) hp next
    (fun _ _ => bu_omit w law hp ⟨h,hh,ph⟩) ?_ (cd_axis w hx) ?_⟩
  · intro m u hm pm scan
    exact bb_identity w (bb_move w data (bu_data w law) (bl_data w data) ret hp ha rel hm (fun mo => pm (cd_zero w hp.1 mo))
      (.inr ⟨pm,am_refl⟩) (.inr ⟨pm,am_refl⟩) scan)
  intro m n v hm pm bm scan
  have hn := count_mul w (count_mul w hp.1 hd pd) hm bm
  have nn := aq_live w bm (aq_live w pd hp.2.1 nd) (fun mo => pm (cd_zero w hp.1 mo))
  exact bb_compute w hp hN Na ep hd pd hx value hm pm bm (fun _ _ first second =>
    bb_move w data (bu_data w law) (bl_data w data) ret hp ha rel hn nn first second scan)

#print axioms BBValue
#print axioms bb_identity
#print axioms bb_compute
#print axioms bb_kept
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
