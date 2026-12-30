import BGrBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F : X → X → Prop}
variable {e o f a b d k p r s u x y z t : X}

/-- For either reading of the sign of x, the new value t has that
    same sign and no larger magnitude. Zero admits both readings. -/
def BGrClip (Q : X → X → Prop) (e o x t : X) : Prop :=
  (∀ u, rc_count Q e o u → SameRow Q x u →
    ∃ a, rc_count Q e o a ∧ Within Q e o a u ∧ SameRow Q t a) ∧
  (∀ u, rc_count Q e o u → IntrinsicSum Q u x o →
    ∃ a, rc_count Q e o a ∧ Within Q e o a u ∧ IntrinsicSum Q a t o)

theorem bgr_alternate_clip (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (ha : rc_count Q e o a) (au : Within Q e o a u)
    (sign : (SameRow Q x u ∧ SameRow Q t a) ∨
      (IntrinsicSum Q u x o ∧ IntrinsicSum Q a t o)) : BGrClip Q e o x t := by
  have fit : ∀ v, SameRow Q u v → Within Q e o a v := fun _ uv =>
    within_trans w au ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uv⟩
  have blank : ∀ v, rc_count Q e o v → IntrinsicSum Q u v o →
      Within Q e o a v ∧ SameRow Q a o := by
    intro v hv uv
    obtain ⟨uo,vo⟩ := ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hv) uv
    refine ⟨fit v (am_trans uo (am_rev vo)),?_⟩
    obtain ⟨d,hd,ad⟩ := au
    exact (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl uo).mp ad)).1
  rcases sign with ⟨xu,ta⟩|⟨ux,at'⟩
  · refine ⟨fun v _ xv => ⟨a,ha,fit v (am_trans (am_rev xu) xv),ta⟩,?_⟩
    intro v hv vx
    obtain ⟨av,ao⟩ := blank v hv ((ag_rows w xu am_refl am_refl).mp (an_swap w vx))
    exact ⟨a,ha,av,an_swap w ((rc_add_zero w ao).mpr (am_trans ta ao))⟩
  refine ⟨?_,fun v _ vx => ⟨a,ha,fit v ((an_group w).cancel
    (an_swap w ux) (an_swap w vx) am_refl),at'⟩⟩
  intro v hv xv
  obtain ⟨av,ao⟩ := blank v hv ((ag_rows w am_refl xv am_refl).mp ux)
  exact ⟨a,ha,av,am_trans ((rc_add_zero w ao).mp (an_swap w at')) (am_rev ao)⟩

/-- At a new power the divisor scan adds y to the previous scan t.
    Its magnitude is the old magnitude v less the magnitude of t. -/
theorem bgr_alternate_pair (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p)
    (hs : rc_count Q e o s) (sr : IntrinsicSum Q s e r) (alt : BGrAlt Q e o p r F)
    (pow : rpow_at Q e o p k d) (pd : am_mul Q e o p d b)
    (dx : F d x) (by' : F b y) (dt : BODiv Q e o F d t) (bz : BODiv Q e o F b z)
    (clip : BGrClip Q e o x t) :
    BGrClip Q e o y z ∧ ∃ a c h, rc_count Q e o a ∧ rc_count Q e o c ∧
      Within Q e o a d ∧ Within Q e o c b ∧ am_mul Q e o s a h ∧ Within Q e o h c ∧
      ((SameRow Q t a ∧ IntrinsicSum Q c z o) ∨ (IntrinsicSum Q a t o ∧ SameRow Q z c)) := by
  obtain ⟨u,v,g,hu,hv,ud,vb,ru,gv,sign⟩ := alt k d b x y pow pd dx by'
  obtain ⟨a,ha,au,orient⟩ : ∃ a, rc_count Q e o a ∧ Within Q e o a u ∧
      ((SameRow Q t a ∧ IntrinsicSum Q v y o) ∨
        (IntrinsicSum Q a t o ∧ SameRow Q y v)) := by
    rcases sign with ⟨xu,vy⟩|⟨ux,yv⟩
    · obtain ⟨a,ha,au,ta⟩ := clip.1 u hu xu
      exact ⟨a,ha,au,.inl ⟨ta,vy⟩⟩
    obtain ⟨a,ha,au,at'⟩ := clip.2 u hu ux
    exact ⟨a,ha,au,.inr ⟨at',yv⟩⟩
  have grp := an_group w
  have hr := rc_succ hs sr
  obtain ⟨h,hh,sa⟩ := cd_mul w hs ha
  obtain ⟨j,_,ra⟩ := cd_mul w hr ha
  have sum := ad_right w grp sr sa am_one_left ra
  have jv := within_trans w (be_mono w hr au ra ru) gv
  obtain ⟨c,hc,ac⟩ := within_trans w ⟨h,hh,an_swap w sum⟩ jv
  have cv : Within Q e o c v := ⟨a,ha,an_swap w ac⟩
  have bound := be_skip w sum (an_swap w ac) jv
  have ty := bv_power w data hp pow pd dt by' bz
  rcases orient with ⟨ta,vy⟩|⟨at',yv⟩
  · have cz := az_rotate w (an_swap w ac) ((ag_rows w ta am_refl am_refl).mp ty) vy
    exact ⟨bgr_alternate_clip w hv hc cv (.inr ⟨vy,cz⟩),
      a,c,h,ha,hc,within_trans w au ud,within_trans w cv vb,sa,bound,.inl ⟨ta,cz⟩⟩
  have zc := grp.cancel (az_rotate w at' ((ag_rows w am_refl yv am_refl).mp ty)
    (grp.reversible.toProbeSum.zero (ra_origin w) v).1) ac am_refl
  exact ⟨bgr_alternate_clip w hv hc cv (.inl ⟨yv,zc⟩),
    a,c,h,ha,hc,within_trans w au ud,within_trans w cv vb,sa,bound,.inr ⟨at',zc⟩⟩

#print axioms BGrClip
#print axioms bgr_alternate_clip
#print axioms bgr_alternate_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
