import OPGapPick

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

/-- All positive first gaps on the interval exceed m. The swap
    law gives the corresponding assertion for the second gap. -/
def OPGapClear (Q : X → X → Prop) (e o m x z : X) : Prop :=
  ∀ y u v k a, rc_count Q e o y → Within Q e o x y → Within Q e o y z →
    rc_count Q e o u → (¬ SameRow Q u o) → rc_count Q e o v → rc_count Q e o k →
    IntrinsicSum Q k u a → IntrinsicSum Q a v y → OPGapState Q e o u v k →
    Smaller Q e o m u

/-- For each fixed cutoff there are arbitrarily long intervals
    beyond every starting bound avoiding every gap through it. -/
theorem op_gap_interval (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hb : rc_count Q e o b) (hg : rc_count Q e o g) :
    ∃ x z, rc_count Q e o x ∧ Smaller Q e o b x ∧ IntrinsicSum Q x g z ∧
      OPGapClear Q e o m x z := by
  have plus := (an_group w).reversible.toProbeSum.total
  refine rc_induct hm (fun t => ∀ b g, rc_count Q e o b → rc_count Q e o g →
    ∃ x z, rc_count Q e o x ∧ Smaller Q e o b x ∧ IntrinsicSum Q x g z ∧
      OPGapClear Q e o t x z) ?_ ?_ b g hb hg
  · intro t to' l r hl _
    obtain ⟨x,le⟩ := plus l e
    obtain ⟨z,xr⟩ := plus x r
    refine ⟨x,z,rc_succ hl le,⟨e,count_one w,am_one_live w,le⟩,xr,?_⟩
    intro y u v k a _ _ _ hu nu _ _ _ _ _
    exact ⟨u,hu,nu,an_swap w ((rc_add_zero w to').mpr am_refl)⟩
  intro t n ht old tn p s hp hs
  have hn := rc_succ ht tn
  have nn := roc_live w ht tn
  obtain ⟨d,nd⟩ := plus n n
  have hd := count_add w hn hn nd
  have live : ¬ SameRow Q d o := fun zero => nn
    (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hn)
      ((ag_rows w am_refl am_refl zero).mp nd)).1
  obtain ⟨r,hr,nr⟩ := cd_mul w hn hn
  obtain ⟨h,hh,he⟩ := (rc_cases hr).resolve_left (aq_live w nr nn nn)
  obtain ⟨i,se⟩ := plus s e
  obtain ⟨c,is'⟩ := plus i s
  have hc := count_add w (rc_succ hs se) hs is'
  obtain ⟨l,hl,dc⟩ := cd_mul w hd hc
  obtain ⟨j,hj,ll⟩ := cd_mul w hl hl
  obtain ⟨q,jh⟩ := plus j h
  have hq := count_add w hj hh jh
  obtain ⟨r',pq⟩ := plus p q
  obtain ⟨x,z,hx,rx,xc,free⟩ := old r' c (count_add w hp hq pq) hc
  obtain ⟨o',ho',_,ro⟩ := id rx
  have qx := within_trans w (show Within Q e o q r' from ⟨p,hp,an_swap w pq⟩) ⟨o',ho',ro⟩
  obtain ⟨a,b',g',i',ha,_,xa,bz,as',da,db,empty⟩ :=
    op_gap_pick w hd live hh hs se is' dc ll jh hx qx xc
  have pa := (op_bound w ha hp).resolve_left (fun ap => read_no_back w rx
    (within_trans w xa (within_trans w ap ⟨q,hq,pq⟩)))
  refine ⟨a,b',ha,pa,as',?_⟩
  intro y u v k f' hy ay yb hu nu hv hk ku fv state
  apply (op_bound w hu hn).resolve_left
  intro un
  rcases odd_upper w tn un with ut|eq
  · exact read_no_back w (free y u v k f' hy (within_trans w xa ay) (within_trans w yb bz)
      hu nu hv hk ku fv state) ut
  obtain ⟨w',_,ff⟩ := cd_mul w (count_add w hk hu ku) (count_add w hk hu ku)
  obtain ⟨c',_,uy⟩ := cd_mul w hu hy
  obtain ⟨z',cc⟩ := plus c' c'
  have prod : am_mul Q e o d y z' := by
    obtain ⟨j',_,dj⟩ := cd_mul w hd hy
    exact am_move w dj am_refl am_refl ((an_group w).single
      (ad_right w (an_group w) ((ag_rows w (am_rev eq) (am_rev eq) am_refl).mp nd) uy uy dj) cc)
  exact empty f' w' z' (count_add w hk hu ku) ff
    (op_gap_balance w hu hv hk ku fv state (am_move w nr (am_rev eq) (am_rev eq) am_refl) he ff uy cc)
    (op_within_mul w hd ay da prod) (op_within_mul w hd yb prod db)

#print axioms OPGapClear
#print axioms op_gap_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
