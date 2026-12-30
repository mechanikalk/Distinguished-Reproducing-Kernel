import OPFold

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

/-- For t = 2u² + u, first recover (t + u + 1)c = t² + u².
    Doubling this comparison and adding t + u + 1 gives the split. -/
theorem op_fold_split (w : rw_marked Q e o f M D P) (hu : rc_count Q e o u)
    (uu : am_mul Q e o u u a) (aa : IntrinsicSum Q a a c)
    (cu : IntrinsicSum Q c u t) (tu : IntrinsicSum Q t u v)
    (ve : IntrinsicSum Q v e r) (cc : IntrinsicSum Q c c h)
    (he : IntrinsicSum Q h e s) (tt : am_mul Q e o t t l)
    (ll : IntrinsicSum Q l l x) (xe : IntrinsicSum Q x e j)
    (tv : IntrinsicSum Q t t y) (jy : IntrinsicSum Q j y g) :
    am_mul Q e o r s g := by
  have ha := count_mul w hu hu uu
  have hc := count_add w ha ha aa
  have ht := count_add w hc hu cu
  have hv := count_add w ht hu tu
  have rr := cd_axis w (rc_succ hv ve)
  obtain ⟨b,_,tc⟩ := cd_mul w ht hc
  obtain ⟨d,_,uc⟩ := cd_mul w hu hc
  obtain ⟨i,_,ut⟩ := cd_mul w hu ht
  obtain ⟨m,_,vc⟩ := cd_mul w hv hc
  obtain ⟨q,rc,_⟩ := am_total w rr c
  have da := ag_distrib w cu uc uu ut
  have bi := ag_distrib w cu tc (aq_comm w ut (cd_axis w ht)) tt
  have bd := ad_right w (an_group w) tu tc uc vc
  have mc := ad_right w (an_group w) ve vc am_one_left rc
  have la := bezout_translate w aa (bezout_translate w da bd bi) mc
  obtain ⟨z,rh,_⟩ := am_total w rr h
  have xc := raq_medial w la la ll aa (ag_distrib w cc rc rc rh)
  have vy := bezout_translate w (an_swap w cu) tu tv
  have zr := raq_medial w xe (an_swap w vy) xc (an_swap w ve) jy
  obtain ⟨n,rs,_⟩ := am_total w rr s
  exact am_move w rs am_refl am_refl
    ((an_group w).single (ag_distrib w he rh (am_one_right w rr) rs) zr)

#print axioms op_fold_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
