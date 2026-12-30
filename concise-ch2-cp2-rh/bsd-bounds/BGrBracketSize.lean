import BGrBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d r u n : X}

/-- Once the cutoff fits, twice the spacing fits. Removing at most
    one spacing still leaves every count whose double fits. -/
theorem bgr_bracket_size (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (aa : IntrinsicSum Q a a b) (bb : IntrinsicSum Q b b c)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dd : am_mul Q e o d d r) (cr : am_mul Q e o c r u) (un : Within Q e o u n) :
    Within Q e o d n ∧ ∀ i x l j, rc_count Q e o i → Within Q e o i d →
      IntrinsicSum Q x i n → rc_count Q e o l → IntrinsicSum Q l l j →
      Within Q e o j n → Within Q e o l x := by
  have grp := an_group w
  have hr := count_mul w hd hd dd
  obtain ⟨m,hm,br⟩ := cd_mul w (count_add w ha ha aa) hr
  have mm := ad_right w grp bb br br cr
  have eb := within_trans w (be_pos w ha na) ⟨a,ha,aa⟩
  have dr := be_mono w hd (be_pos w hd nd) (am_one_right w (cd_axis w hd)) dd
  have dm := within_trans w dr (be_mono w hr eb (am_one_right w (cd_axis w hr))
    (aq_comm w br (cd_axis w hr)))
  refine ⟨within_trans w dm (within_trans w ⟨m,hm,mm⟩ un),?_⟩
  intro i x l j hi id xi hl ll jn
  obtain ⟨s,li⟩ := grp.reversible.toProbeSum.total l i
  refine be_skip w li xi ?_
  obtain ⟨g,hg,ig|lg⟩ := rc_distance w hi hl
  · exact within_trans w (bds_harmonic_add w (bo_inside w) ⟨g,hg,ig⟩ li ll) jn
  have im := within_trans w id dm
  exact within_trans w (bds_harmonic_add w (within_trans w ⟨g,hg,lg⟩ im) im li mm) un

#print axioms bgr_bracket_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
