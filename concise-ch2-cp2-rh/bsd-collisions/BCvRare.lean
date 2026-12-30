import BOpReturn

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
variable {R S : X → X → Prop}

/-- A nonnegative count of exceptions whose first scan, magnified
    by k, is bounded by every sufficiently late endpoint. -/
def BCvRare (Q : X → X → Prop) (e o : X) (R : X → X → Prop) (k : X) : Prop :=
  BOData Q e o R ∧
  (∀ n y, rc_count Q e o n → ¬ SameRow Q n o → R n y → rc_count Q e o y) ∧
  ∃ b, rc_count Q e o b ∧ ∀ n u v, rc_count Q e o n → Within Q e o b n →
    BOScan Q e o R o n u → am_mul Q e o k u v → Within Q e o v n

theorem bcv_rare_zero (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ R, BCvRare Q e o R k ∧ ∀ n y, R n y → SameRow Q y o := by
  let R : X → X → Prop := fun _ y => SameRow Q y o
  have empty : ∀ n y, R n y → SameRow Q y o := fun _ _ yo => yo
  have data : BOData Q e o R :=
    ⟨fun _ _ _ => ⟨o,am_refl⟩,fun _ _ _ _ yo => .inl (rc_null yo),
      fun _ _ _ _ _ _ _ xo yo => am_trans xo (am_rev yo)⟩
  refine ⟨R,⟨data,fun _ _ _ _ yo => rc_null yo,o,rc_null am_refl,?_⟩,empty⟩
  intro n u v hn _ scan ku
  have uo := bk_zero w (fun a b _ _ => empty a b) scan
  have vo := am_congr w ku (am_zero_right w (cd_axis w hk)) am_refl uo
  exact ⟨n,hn,an_swap w ((rc_add_zero w vo).mpr am_refl)⟩

/-- Add the two counts at each index. A zero of the combined count
    forces the simultaneous absence of both kinds of exceptions. -/
theorem bcv_rare_add (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kk : IntrinsicSum Q k k i)
    (left : BCvRare Q e o R i) (right : BCvRare Q e o S i) :
    ∃ T, BCvRare Q e o T k ∧ ∀ n z, rc_count Q e o n → ¬ SameRow Q n o →
      T n z → SameRow Q z o →
        ∃ x y, R n x ∧ S n y ∧ SameRow Q x o ∧ SameRow Q y o := by
  obtain ⟨src,pos,b,hb,first⟩ := left
  obtain ⟨aux,nonneg,c,hc,second⟩ := right
  obtain ⟨T,out,add⟩ := bsz_cover_sum w src aux
  have total : ∀ n z, rc_count Q e o n → ¬ SameRow Q n o → T n z → rc_count Q e o z := by
    intro n z hn nn nz
    obtain ⟨x,nx⟩ := src.1 n hn nn
    obtain ⟨y,ny⟩ := aux.1 n hn nn
    exact count_add w (pos n x hn nn nx) (nonneg n y hn nn ny) (add n x y z hn nn nx ny nz)
  refine ⟨T,⟨out,total,?_⟩,?_⟩
  · obtain ⟨d,hd,after⟩ := bb_middle_after w hb hc
    refine ⟨d,hd,?_⟩
    intro n u v hn dn scan ku
    obtain ⟨bn,cn,_⟩ := after n dn
    obtain ⟨x,l⟩ := bo_exists w src (rc_null am_refl) hn
    obtain ⟨y,r⟩ := bo_exists w aux (rc_null am_refl) hn
    have xy := bk_sum w aux out add l r scan
    have hu := (bsz_flat_mono w out total hn hn (bo_inside w) scan scan).1
    have ri := cd_axis w (count_add w hk hk kk)
    obtain ⟨a,ix,_⟩ := am_total w ri x
    obtain ⟨b',iy,_⟩ := am_total w ri y
    obtain ⟨s,iu,_⟩ := am_total w ri u
    obtain ⟨t,nn⟩ := (an_group w).reversible.toProbeSum.total n n
    obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
    exact be_order w (rc_succ (count_one w) two) (ri_two_live w two)
      (count_mul w hk hu ku) hn ((ri_double w two).mpr (ad_right w (an_group w) kk ku ku iu))
      ((ri_double w two).mpr nn) (bds_harmonic_add w (first n x a hn bn l ix)
        (second n y b' hn cn r iy) (ag_distrib w xy ix iy iu) nn)
  intro n z hn nn nz zo
  obtain ⟨x,nx⟩ := src.1 n hn nn
  obtain ⟨y,ny⟩ := aux.1 n hn nn
  exact ⟨x,y,nx,ny,ro_proper w (roc_nonnegative w (pos n x hn nn nx))
    (roc_nonnegative w (nonneg n y hn nn ny))
    ((ag_rows w am_refl am_refl zo).mp (add n x y z hn nn nx ny nz))⟩

#print axioms BCvRare
#print axioms bcv_rare_zero
#print axioms bcv_rare_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
