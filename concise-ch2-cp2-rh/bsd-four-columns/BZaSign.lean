import BZaCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b p t t' : X}

/-- One column contains at most two ordinates. Its signed difference
    from one therefore lies in the unit box, including at zero. -/
theorem bza_sign (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ht : Whole Q e o t) :
    (∃ v, BZaSign Q e o p t v) ∧
    ∀ v, BZaSign Q e o p t v → Whole Q e o v ∧ Box Q e o v e := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have he := count_one w
  constructor
  · obtain ⟨r,root⟩ := byz_root_exists w hp (.inl (rc_null am_refl)) ht
    obtain ⟨v,rv⟩ := grp.reversible.onto r e
    exact ⟨v,r,root,rv⟩
  rintro v ⟨r,⟨C,j,row,scan⟩,rv⟩
  have hr := (count_read_counts w scan).2.1
  refine ⟨bpo_diff w (.inl he) (.inl hr) (an_swap w rv),?_⟩
  obtain ⟨d,hd,rd|ed⟩ := rc_distance w hr he
  · exact ⟨d,hd,⟨r,hr,an_swap w rd⟩,.inl (grp.cancel rv rd am_refl)⟩
  have roots : BCvRow Q e o p C (fun y => BCvRoot Q e o p y t) := by
    intro i y hy yp yi
    have hit := row i y hy yp yi
    refine ⟨?_,fun yt => hit.mpr ⟨t,(zero t).1,yt⟩⟩
    intro yes
    obtain ⟨s,os,ys⟩ := hit.mp yes
    exact (bcv_root w hp).2.2 y y s t ys am_refl (grp.single os (zero t).1)
  obtain ⟨u,two⟩ := grp.reversible.toProbeSum.total e e
  obtain ⟨c,hc,rc⟩ := bcv_two w hp ht roots scan two
  exact ⟨d,hd,⟨c,hc,an_swap w (az_difference w rc two ed)⟩,
    .inr (an_swap w (az_difference w rv (zero e).2 ed))⟩

/-- Equal residue labels give the same ordinate test at each position. -/
theorem bza_sign_eq (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (_ht : Whole Q e o t) (_ht' : Whole Q e o t') (eq : BVAt Q e o p t t')
    (left : BZaSign Q e o p t a) (right : BZaSign Q e o p t' b) : SameRow Q a b := by
  obtain ⟨u,⟨C,j,row,scan⟩,ua⟩ := left
  obtain ⟨v,root,vb⟩ := right
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have uv : SameRow Q u v := by
    refine byz_root_same w hp am_refl am_refl ⟨C,j,?_,scan⟩ root
    intro i y hy yp yi
    have old := row i y hy yp yi
    constructor
    · intro hit
      obtain ⟨r,orr,k,yy,kr⟩ := old.mp hit
      exact ⟨t',(zero t').1,k,yy,byz_sq_chain w hp kr
        (bv_add w hp (bv_equal w hp am_refl) eq orr (zero t').1)⟩
    rintro ⟨s,os,k,yy,ks⟩
    exact old.mpr ⟨t,(zero t).1,k,yy,byz_sq_chain w hp ks
      (byz_sq_rev w hp (bv_add w hp (bv_equal w hp am_refl) eq (zero t).1 os))⟩
  exact (an_group w).cancel ((ag_rows w uv am_refl am_refl).mp ua) vb am_refl

theorem bza_sign_data (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) :
    BYzData Q e o (BZaSign Q e o p) := by
  refine ⟨fun _ ht => (bza_sign w hp (.inl ht)).1,
    fun _ v ht hit => ((bza_sign w hp (.inl ht)).2 v hit).1,?_⟩
  intro x y _ _ hx xy
  exact bza_sign_eq w hp (.inl hx) (.inl (count_move w hx xy)) (bv_equal w hp (am_rev xy))

/-- Summing over all labels counts each ordinate once. These p
    contributions cancel the p units in the very same scan. -/
theorem bza_zero (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) :
    BYzSum Q e o p (BZaSign Q e o p) o := by
  have data := bza_sign_data w hp
  have he : Whole Q e o e := .inl (count_one w)
  have fixed := byz_const w he
  have all := byz_once w hp (.inl (rc_null am_refl))
  obtain ⟨u,signed⟩ := byz_exist w data hp.1
  obtain ⟨v,units⟩ := byz_exist w fixed hp.1
  have vp := am_congr w (byz_constant w he hp.1 units) am_one_left am_refl am_refl
  have pu : IntrinsicSum Q p u v := by
    refine byz_add w data fixed ?_ all signed units
    rintro _ _ _ _ _ root ⟨s,other,sv⟩ ve
    exact (ag_rows w (byz_root_same w hp am_refl am_refl other root)
      am_refl (am_rev ve)).mp sv
  exact ba_fold_move w signed ((an_group w).cancel pu
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) p).2 vp)

#print axioms bza_sign
#print axioms bza_sign_eq
#print axioms bza_sign_data
#print axioms bza_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
