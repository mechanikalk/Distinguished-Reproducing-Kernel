import OPRowSteps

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

/-- The step from thirteen to sixty-one also supplies the next
    reading. Set u + 1 = 7·14 and g = 13u. Then 7·(3·61) = g + 20.
    Tripling gives 61·63 = 3g + 60, hence 61·62 + 1 = 3g. -/
theorem op_row_values (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l r)
    (six : IntrinsicSum Q t t i) (twelve : IntrinsicSum Q i i j)
    (thirteen : IntrinsicSum Q j e m) (ten : IntrinsicSum Q r t k)
    (sixty : am_mul Q e o i k a) (next : IntrinsicSum Q a e b) :
    am_mul Q e o t l j ∧
    (∃ x y z, IntrinsicSum Q m e x ∧ IntrinsicSum Q r r x ∧ am_mul Q e o m x y ∧
      IntrinsicSum Q y e z ∧ am_mul Q e o t b z) ∧
    ∃ x y z u g h, rc_count Q e o u ∧ IntrinsicSum Q b e x ∧ am_mul Q e o b x y ∧
      IntrinsicSum Q y e z ∧ am_mul Q e o t g z ∧ am_mul Q e o m u g ∧
      IntrinsicSum Q u e h ∧ CountDvd Q e o r h := by
  obtain ⟨tl,first⟩ := op_row_steps w two three four seven six twelve thirteen ten sixty next
  refine ⟨tl,first,?_⟩
  obtain ⟨x,y,z,me,rr,mx,ye,tb⟩ := first
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hi := count_add w ht ht six
  have hm := rc_succ (count_add w hi hi twelve) thirteen
  have hr := count_add w ht (rc_succ ht four) seven
  have hk := count_add w hr ht ten
  have hb := rc_succ (count_mul w hi hk sixty) next
  have hx := rc_succ hm me
  have hy := count_mul w hm hx mx
  have hz := rc_succ hy ye
  have ir := bezout_translate w four six seven
  have nr := roc_live w hi ir
  have im := az_rotate w twelve ir thirteen
  obtain ⟨n,rm⟩ := plus r m
  have hn := count_add w hr hm rm
  have tk := az_rotate w six (an_swap w ten) im
  have kk := az_rotate w (an_swap w tk) (an_swap w ten) (an_swap w rm)
  obtain ⟨v,_,tv⟩ := cd_mul w ht hk
  obtain ⟨u',_,tu⟩ := cd_mul w ht hn
  have ua := law.single (ag_distrib w kk tv tv tu) (ad_right w law six tv tv sixty)
  have tn := am_move w tu am_refl am_refl ua
  obtain ⟨p,hp,tr⟩ := cd_mul w ht hr
  obtain ⟨q,_,tp⟩ := cd_mul w ht hp
  have xr := ad_right w law three ((ri_double w two).mpr rr) am_one_left tr
  have ne := bezout_translate w me rm (an_swap w xr)
  have at' := ag_distrib w ne tn (am_one_right w (cd_axis w ht)) tp
  have bd := bezout_translate w (an_swap w three) next at'
  obtain ⟨x',be⟩ := plus b e
  have xe := bezout_translate w two be bd
  obtain ⟨h,hh,rx⟩ := cd_mul w hr hx
  obtain ⟨u,hu,ue⟩ := (rc_cases hh).resolve_left (aq_live w rx nr (roc_live w hm me))
  obtain ⟨g,hg,mu⟩ := cd_mul w hm hu
  obtain ⟨c,_,ry⟩ := cd_mul w hr hy
  obtain ⟨s,hs,rz⟩ := cd_mul w hr hz
  have mh := op_reassociate w mx (aq_comm w rx (cd_axis w hx)) (aq_comm w ry (cd_axis w hy))
  have gm := ag_distrib w ue mu (am_one_right w (cd_axis w hm)) mh
  have cr := ag_distrib w ye ry (am_one_right w (cd_axis w hr)) rz
  have gn := az_rotate w gm (an_swap w rm) cr
  obtain ⟨z',_,tg⟩ := cd_mul w ht hg
  obtain ⟨j',_,ts⟩ := cd_mul w ht hs
  obtain ⟨y',_,bx⟩ := cd_mul w hb (rc_succ hb be)
  have pb := am_compose w (aq_comm w tr (cd_axis w hr)) tb rz
  have qb := am_compose w tp pb ts
  have za := ag_distrib w gn tg tn ts
  have yb := ad_right w law xe (aq_comm w bx (cd_axis w (rc_succ hb be))) am_one_left qb
  obtain ⟨l',y'e⟩ := plus y' e
  have la := bezout_translate w (an_swap w next) y'e yb
  have lz := law.cancel (an_swap w la) (an_swap w za) am_refl
  exact ⟨x',y',z',u,g,h,hu,be,bx,(ag_rows w am_refl am_refl lz).mp y'e,tg,mu,ue,⟨x,hx,rx⟩⟩

#print axioms op_row_values
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
