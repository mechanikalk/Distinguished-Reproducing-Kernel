import OPImageTransfer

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

/-- Start at any positive x. Transfer the step from the unit to
    p = x²+1 to a step from t to y²+1, with t and y above m.
    All bounded residues persist. A different immediate image with
    generator above both m and p occurs in the new quotient. -/
theorem op_image_far (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (hm : rc_count Q e o m) :
    ∃ y b n t q, rc_count Q e o y ∧ Smaller Q e o m y ∧ Smaller Q e o x y ∧
      am_mul Q e o y y b ∧ IntrinsicSum Q b e n ∧
      rc_count Q e o t ∧ Smaller Q e o m t ∧ am_mul Q e o p t n ∧
      (CountCover Q e o p ↔ OPImmediate Q e o t n) ∧ (¬ CountCover Q e o n) ∧
      (∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d m →
        CongruentCount Q e o d x y ∧ CongruentCount Q e o d p n ∧
        CongruentCount Q e o d t e ∧ (CountDvd Q e o d p ↔ CountDvd Q e o d n)) ∧
      rc_count Q e o q ∧ Smaller Q e o m q ∧ Smaller Q e o p q ∧
      CountDvd Q e o q t ∧ CountCover Q e o q ∧
      (∀ r, rc_count Q e o r → (¬ SameRow Q r e) → CountDvd Q e o r t → Within Q e o q r) ∧
      ∃ A B, pmv_pair Q A B ∧ A e q ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have ha := count_mul w hx hx xx
  have hp := rc_succ ha ae
  have np := roc_live w ha ae
  have pe : ¬ SameRow Q p e := fun eq => aq_live w xx nx nx
    (rc_injective w ae (law.reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  obtain ⟨j,mp⟩ := plus m p
  have hj := count_add w hm hp mp
  have nj : ¬ SameRow Q j o := fun jo => np (ro_proper w (roc_nonnegative w hm)
    (roc_nonnegative w hp) ((ag_rows w am_refl am_refl jo).mp mp)).2
  have mj : Smaller Q e o m j := ⟨p,hp,np,mp⟩
  obtain ⟨l,hl,nl,all⟩ := count_common_multiple w hj
  have jl := divisor_within w hj nl (all j hj nj
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩)
  obtain ⟨h,hh,pl⟩ := cd_mul w hp hl
  have nh := aq_live w pl np nl
  obtain ⟨y,xh⟩ := plus x h
  have hy := count_add w hx hh xh
  have lh := divisor_within w hl nh ⟨p,hp,aq_comm w pl (cd_axis w hl)⟩
  have my := (op_bound w hy hm).resolve_left (fun ym => read_no_back w mj
    (within_trans w jl (within_trans w lh (within_trans w ⟨x,hx,an_swap w xh⟩ ym))))
  obtain ⟨b,_,yy⟩ := cd_mul w hy hy
  obtain ⟨n,be⟩ := plus b e
  obtain ⟨c,xy⟩ := plus x y
  have hc := count_add w hx hy xy
  have nc : ¬ SameRow Q c o := fun co => nx (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hy) ((ag_rows w am_refl am_refl co).mp xy)).1
  obtain ⟨v,hv,lc⟩ := cd_mul w hl hc
  obtain ⟨t,ve⟩ := plus v e
  have ht := rc_succ hv ve
  have nt := roc_live w hv ve
  have nv := aq_live w lc nl nc
  have te : ¬ SameRow Q t e := fun eq =>
    nv (rc_injective w ve (law.reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  have lv := divisor_within w hl nv ⟨c,hc,lc⟩
  have mt := (op_bound w ht hm).resolve_left (fun tm => read_no_back w mj
    (within_trans w jl (within_trans w lv (within_trans w ⟨e,count_one w,ve⟩ tm))))
  have pt := op_shift_factor w hx xx ae hl pl xh yy be xy lc ve
  have test := fun d (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dj : Within Q e o d j) =>
    op_shift_residues w hx xx ae hl pl xh yy be xy lc ve hd nd (all d hd nd dj)
  obtain ⟨q,hq,jq,qt,cover,action⟩ :=
    op_fresh_image w ht nt te hj (fun d hd nd dj => (test d hd nd dj).2.2.1)
  have mq := (op_bound w hq hm).resolve_left
    (fun qm => read_no_back w jq (within_trans w qm ⟨p,hp,mp⟩))
  have pq := (op_bound w hq hp).resolve_left
    (fun qp => read_no_back w jq (within_trans w qp ⟨m,hm,an_swap w mp⟩))
  obtain ⟨relative,blocked⟩ := op_scaled_image w hp np pe ht nt te pt
  exact ⟨y,b,n,t,q,hy,my,⟨h,hh,nh,xh⟩,yy,be,ht,mt,pt,relative,blocked,
    fun d hd nd dm => test d hd nd (within_trans w dm ⟨p,hp,mp⟩),hq,mq,pq,qt,cover,action⟩

#print axioms op_image_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
