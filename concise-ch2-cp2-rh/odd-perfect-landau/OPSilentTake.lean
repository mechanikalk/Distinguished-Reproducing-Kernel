import OPSilentPortion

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

/-- At a single pair keep a copy at both positions. An odd
    first position also supplies the doubled lower bound. -/
theorem op_silent_one (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (hq : rc_count Q e o q) (oq : ¬ CountDvd Q e o d q)
    (dq : am_mul Q e o d q z) (xy : IntrinsicSum Q x z y)
    (ha : OPSilent Q e o a) (ax : CountDvd Q e o a x) (aq : CountDvd Q e o a q)
    (mul : am_mul Q e o x y u)
    (take : SameRow Q h e ∨ SameRow Q h d ∧ ¬ CountDvd Q e o d x) :
    OPSilentPortion Q e o a h u := by
  obtain ⟨i,hi,aa⟩ := cd_mul w ha.1 ha.1
  have hu := count_mul w hx hy mul
  rcases take with he|⟨hd,ox⟩
  · exact ⟨ha.1,count_move w (count_one w) (am_rev he),hu,i,i,i,aa,
      am_move w (am_one_right w (cd_axis w hi)) am_refl (am_rev he) am_refl,
      op_silent_mul w ha ha aa,op_silent_copy w two hx hy hq dq xy ha ax aq mul aa,
      o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨c,ii⟩ := (an_group w).reversible.toProbeSum.total i i
  obtain ⟨b,hb,bu,cb⟩ := op_silent_gain w two three four hx hy ox hq oq dq xy ha ax aq mul aa ii
  exact ⟨ha.1,count_move w (rc_succ (count_one w) two) (am_rev hd),hu,i,c,b,aa,
    am_move w (aq_comm w ((ri_double w two).mpr ii) (cd_axis w hi)) am_refl (am_rev hd) am_refl,
    hb,bu,cb⟩

/-- Strip the last positions simultaneously and split the chosen
    divisor of the first product along that very factorization. -/
theorem op_silent_take (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (hq : rc_count Q e o q) (oq : ¬ CountDvd Q e o d q)
    (dq : am_mul Q e o d q z) (bz : IntrinsicSum Q b z c)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (left : OPTrail Q e o b j u) (right : OPTrail Q e o c j v) (uv : am_mul Q e o u v r)
    (ha : OPSilent Q e o a) (au : CountDvd Q e o a u) (aq : CountDvd Q e o a q)
    (bx : IntrinsicSum Q b j x) (take : SameRow Q h e ∨ SameRow Q h d ∧ ¬ CountDvd Q e o d x) :
    ∃ g m n p s y, OPTrail Q e o b i m ∧ OPTrail Q e o c i n ∧ am_mul Q e o m n p ∧
      OPSilent Q e o g ∧ CountDvd Q e o g m ∧ CountDvd Q e o g q ∧
      OPSilentPortion Q e o s h y ∧ am_mul Q e o s g a ∧ am_mul Q e o y p r := by
  have hj := rc_succ hi ij
  have hx := count_add w hb hj bx
  have hz := count_mul w (rc_succ (count_one w) two) hq dq
  obtain ⟨k,xz⟩ := (an_group w).reversible.toProbeSum.total x z
  have ck := an_swap w (az_rotate w (an_swap w bx) bz xz)
  obtain ⟨m,first,xm⟩ := op_trail_strip w hi ij left bx
  obtain ⟨n,second,kn⟩ := op_trail_strip w hi ij right ck
  obtain ⟨s,g,hs,hg,sg,sx,gm⟩ := op_strip_factor w ha.1 hx first.2.1 xm au
  have sa : CountDvd Q e o s a := ⟨g,hg,sg⟩
  have ga : CountDvd Q e o g a := ⟨s,hs,aq_comm w sg (cd_axis w hg)⟩
  have hk := count_add w hx hz xz
  obtain ⟨y,_,xk⟩ := cd_mul w hx hk
  obtain ⟨p,_,mn⟩ := cd_mul w first.2.1 second.2.1
  exact ⟨g,m,n,p,s,y,first,second,mn,op_silent_div w ha hg ga,gm,cd_trans w ga aq,
    op_silent_one w two three four hx hk hq oq dq xz (op_silent_div w ha hs sa) sx
      (cd_trans w sa aq) xk take,sg,aq_quad w xm kn xk mn uv⟩

#print axioms op_silent_one
#print axioms op_silent_take
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
