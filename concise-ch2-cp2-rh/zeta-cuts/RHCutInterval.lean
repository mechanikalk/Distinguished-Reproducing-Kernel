import RHCutStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- With n positive, these are the two endpoints S_n and S_n+1/n.
    Positivity follows from the inverse equation and the section. -/
def CutInterval (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (k j n s u : X) : Prop :=
  CutSum Q e o K k j n s ∧ ∃ r, am_mul Q e o n r e ∧ IntrinsicSum Q s r u

theorem cut_interval (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (cn : rc_count Q e o n) (live : ¬ SameRow Q n o) :
    ∃ s h, CutInterval Q e o K k j n s h := by
  obtain ⟨s,sum⟩ := cut_total w kval ck cj cn
  obtain ⟨r,_,_,_,nr,_⟩ := am_inverse w (am_star_axis w (rc_self w cn)) live
  obtain ⟨h,sr⟩ := (an_group w).reversible.toProbeSum.total s r
  exact ⟨s,h,sum,r,nr,sr⟩

theorem cut_data (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (one : CutInterval Q e o K k j n s h) :
    rc_count Q e o n ∧ ro_positive Q e o n ∧ ro_real_square Q e o s ∧ ro_less Q e o s h := by
  obtain ⟨sum,r,nr,sr⟩ := one
  obtain ⟨cn,ps⟩ := cut_valid w kval sum
  have pn : ro_positive Q e o n := ⟨roc_nonnegative w cn,
    fun no => am_one_live w ((am_zero w nr).mpr (.inl no))⟩
  exact ⟨cn,pn,ps,r,cut_inverse w pn nr,sr⟩

theorem cut_same (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (one : CutInterval Q e o K k j n s h)
    (two : CutInterval Q e o K k j m t g) (nm : SameRow Q n m) :
    SameRow Q s t ∧ SameRow Q h g := by
  have pn := (cut_data w kval one).2.1
  have st := cut_unique w kval one.1 two.1 nm
  obtain ⟨r,nr,sr⟩ := one.2
  obtain ⟨u,mu,tu⟩ := two.2
  have ru := (am_cancel w pn.2 nr (am_move w mu (am_rev nm) am_refl am_refl)).mpr am_refl
  exact ⟨st,(an_group w).single ((ag_rows w st ru am_refl).mp sr) tu⟩

/-- Both ends move strictly inwards at every step. -/
theorem cut_inside (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (one : CutInterval Q e o K k j n s h)
    (two : CutInterval Q e o K k j m t g) (nm : IntrinsicSum Q n e m) :
    ro_less Q e o s t ∧ ro_less Q e o g h := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,pn,_⟩ := cut_data w kval one
  obtain ⟨cm,pm,_⟩ := cut_data w kval two
  obtain ⟨b,c,read,term,sb⟩ := cut_successor w kval one.1 two.1 nm
  refine ⟨⟨b,cut_positive w kval pn nm read term,sb⟩,?_⟩
  obtain ⟨_,u,H,mu,uu,δ,pδ,bd⟩ := cut_bound w kval cm pm read term
  obtain ⟨r,nr,sr⟩ := one.2
  obtain ⟨a,ma,ta⟩ := two.2
  have tu := (ag_rows w am_refl ((am_cancel w pm.2 ma mu).mpr am_refl) am_refl).mp ta
  obtain ⟨x,ub⟩ := total u b
  obtain ⟨_,uh⟩ := total u H
  have low := cut_raise w ⟨δ,pδ,defect_assoc w ub bd uh⟩ (cut_drop w pn nm nr mu uu uh)
  exact cut_translate w low (az_rotate w sb (an_swap w ub) tu) sr

#print axioms CutInterval
#print axioms cut_interval
#print axioms cut_data
#print axioms cut_same
#print axioms cut_inside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
