import OPThreeReturns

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

/-- Doubling three twice gives twelve. Write fifteen as twelve
    plus three and double it twice to recover sixty. The readings
    at thirteen then agree since 13·14 + 1 = 12·15 + 3. -/
theorem op_row_steps (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l r)
    (six : IntrinsicSum Q t t i) (twelve : IntrinsicSum Q i i j)
    (thirteen : IntrinsicSum Q j e m) (ten : IntrinsicSum Q r t k)
    (sixty : am_mul Q e o i k a) (next : IntrinsicSum Q a e b) :
    am_mul Q e o t l j ∧ ∃ x y z, IntrinsicSum Q m e x ∧ IntrinsicSum Q r r x ∧
      am_mul Q e o m x y ∧ IntrinsicSum Q y e z ∧ am_mul Q e o t b z := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hi := count_add w ht ht six
  have hj := count_add w hi hi twelve
  have hm := rc_succ hj thirteen
  have hr := count_add w ht (rc_succ ht four) seven
  have hk := count_add w hr ht ten
  have dd := op_four w two three four
  have dt := (ri_double w two).mpr six
  have lt := am_compose w dd dt ((ri_double w two).mpr twelve)
  have tl := aq_comm w lt (cd_axis w ht)
  have ir := bezout_translate w four six seven
  have im := az_rotate w twelve ir thirteen
  obtain ⟨x,me⟩ := plus m e
  have rr := az_rotate w (an_swap w im) ir me
  obtain ⟨n,xe⟩ := plus x e
  have jt := az_rotate w (az_rotate w thirteen two me) three xe
  have ld := bezout_translate w (an_swap w three) four six
  have li := az_rotate w (an_swap w seven) six ten
  obtain ⟨v,_,ti⟩ := cd_mul w ht hi
  obtain ⟨u,_,tk⟩ := cd_mul w ht hk
  have ji := ag_distrib w ld tl (aq_comm w dt (cd_axis w ht)) ti
  have jv := ag_distrib w li tl ti tk
  have tn := az_rotate w six (an_swap w jt) (an_swap w ji)
  have nn := az_rotate w (an_swap w tn) (an_swap w jt) (an_swap w jv)
  have uu := ad_right w law six tk tk sixty
  have ln := am_compose w dd ((ri_double w two).mpr nn) ((ri_double w two).mpr uu)
  have hx := rc_succ hm me
  obtain ⟨y,_,mx⟩ := cd_mul w hm hx
  obtain ⟨p,_,jx⟩ := cd_mul w hj hx
  obtain ⟨q,_,jn⟩ := cd_mul w hj (rc_succ hx xe)
  obtain ⟨z,_,tb⟩ := cd_mul w ht (rc_succ (count_mul w hi hk sixty) next)
  have pj := ag_distrib w xe jx (am_one_right w (cd_axis w hj)) jn
  have qt := ag_distrib w next (op_reassociate w tl ln jn) (am_one_right w (cd_axis w ht)) tb
  have px := ad_right w law thirteen jx am_one_left mx
  exact ⟨tl,x,y,z,me,rr,mx,bezout_translate w xe px (az_rotate w pj jt qt),tb⟩

#print axioms op_row_steps
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
