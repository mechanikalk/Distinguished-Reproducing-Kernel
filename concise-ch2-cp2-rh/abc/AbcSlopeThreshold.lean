import AbcSlopeRepeats

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n p q r t u v x y z B : X}

/-- Multiplying the first comparison by t = ab and the second by r
    gives the same comparison B r t ≤ n since r q = t c = n. -/
theorem abc_slope_threshold (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ax : AbcRepeatLeg Q e o a x) (by' : AbcRepeatLeg Q e o b y) (cz : AbcRepeatLeg Q e o c z)
    (xy : am_mul Q e o x y p) (pz : am_mul Q e o p z q)
    (hB : rc_count Q e o B) (Br : am_mul Q e o B r u)
    (ab : am_mul Q e o a b t) (Bt : am_mul Q e o B t v) :
    Within Q e o u c ↔ Within Q e o v q := by
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have rq := abc_repeat_legs_mul w point ax by' cz xy pz
  have hq := count_mul w (count_mul w ax.1 by'.1 xy) cz.1 pz
  have ht := count_mul w point.1 point.2.1 ab
  have nt := aq_live w ab point.2.2.1 point.2.2.2.1
  have hu := count_mul w hB hr Br
  have hv := count_mul w hB ht Bt
  obtain ⟨g,ag,gc⟩ := point.2.2.2.2.2.2.1
  have tc := am_move w gc (am_congr w ag ab am_refl am_refl) am_refl am_refl
  obtain ⟨m,_,tu⟩ := cd_mul w ht hu
  have vr := am_compose w (aq_comm w Bt (cd_axis w ht)) Br tu
  have rv := aq_comm w vr (cd_axis w hr)
  have test := (abc_dilate w hc hu ht nt tc tu).trans (abc_dilate w hq hv hr nr rq rv).symm
  constructor
  · exact fun uc => (abc_order w hv hq).resolve_right (fun qv => read_no_back w (test.mpr qv) uc)
  exact fun vq => (abc_order w hu hc).resolve_right (fun cu => read_no_back w (test.mp cu) vq)

#print axioms abc_slope_threshold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
