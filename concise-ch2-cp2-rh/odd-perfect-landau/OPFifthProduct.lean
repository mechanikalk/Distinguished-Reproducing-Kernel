import OPFifthLength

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


/-- The five terms grouped as 1 + (a+a²)(a²+1). The base a
    is a count, so it can itself be the result of a power. -/
def OPFifthBlock (Q : X → X → Prop) (e o a H : X) : Prop :=
  ∃ c i r k, am_mul Q e o a a c ∧ IntrinsicSum Q a c i ∧ IntrinsicSum Q c e r ∧
    am_mul Q e o i r k ∧ IntrinsicSum Q k e H

/-- At a=x² put E=1+x²+x⁴ and j=x+x³. The two readings
    E−j and E+j have product 1 + (a+a²)(a²+1). -/
theorem op_fifth_product {E H : X} (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (xa : am_mul Q e o x a b) (xb : am_mul Q e o x b c)
    (ac : IntrinsicSum Q a c i) (xj : IntrinsicSum Q x b j) (ie : IntrinsicSum Q i e E)
    (hy : rc_count Q e o y) (yj : IntrinsicSum Q y j E) (ej : IntrinsicSum Q E j z)
    (yz : am_mul Q e o y z H) : OPFifthBlock Q e o a H := by
  have ha := count_mul w hx hx xx
  have hb := count_mul w hx ha xa
  have hc := count_mul w hx hb xb
  have hi := count_add w ha hc ac
  have hj := count_add w hx hb xj
  have hE := rc_succ hi ie
  have aa := am_compose w xx xa xb
  have xi : am_mul Q e o x j i := by
    obtain ⟨s,_,xs⟩ := cd_mul w hx hj
    exact am_move w xs am_refl am_refl ((an_group w).single (ag_distrib w xj xx xb xs) ac)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,ea⟩ := plus e a
  obtain ⟨r,ce⟩ := plus c e
  have hs := count_add w (count_one w) ha ea
  have sc := bezout_translate w ac ea (an_swap w ie)
  obtain ⟨g,_,xs⟩ := cd_mul w hx hs
  have xg := ag_distrib w ea (am_one_right w (cd_axis w hx)) xa xs
  have xS := am_move w xs am_refl am_refl ((an_group w).single xg xj)
  obtain ⟨u,_,jj⟩ := cd_mul w hj hj
  have is' := am_compose w (aq_comm w xi (cd_axis w hj)) xS jj
  obtain ⟨n,_,ic⟩ := cd_mul w hi hc
  obtain ⟨k,_,ir⟩ := cd_mul w hi (rc_succ hc ce)
  obtain ⟨v,_,iE⟩ := cd_mul w hi hE
  obtain ⟨g',_,ee⟩ := cd_mul w hE hE
  have un := ag_distrib w sc is' ic iE
  have ni := ag_distrib w ce ic (am_one_right w (cd_axis w hi)) ir
  have ve := ad_right w (an_group w) ie iE am_one_left ee
  have uh := op_gap_difference w hj hy hE (an_swap w yj) ej jj yz ee
  obtain ⟨l,ke⟩ := plus k e
  have ul := az_rotate w un (az_rotate w ni ie ke) ve
  exact ⟨c,i,r,k,aa,ac,ce,ir,(ag_rows w am_refl am_refl
    ((an_group w).cancel ul uh am_refl)).mp ke⟩

#print axioms OPFifthBlock
#print axioms op_fifth_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
