import OPCapShortIndex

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

/-- Fix K = 24 + 2v² and take the square of 2(v·2K)² as
    the cap. Only v is chosen before this bound. The prime
    and both exponents may vary after the bound is fixed. -/
theorem op_cap_short (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o) :
    ∃ D, rc_count Q e o D ∧ ∀ p k i L A U r y Z, CountPrime Q e o p →
      rpow_at Q e o p k A → rpow_at Q e o p i U → IntrinsicSum Q k e L →
      (∃ s, IntrinsicSum Q i i s ∧ Within Q e o k s) →
      am_mul Q e o v L r → am_mul Q e o r r y → IntrinsicSum Q y y Z →
      Within Q e o U Z → Within Q e o A D := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  obtain ⟨F,five⟩ := plus l e
  have hd := rc_succ (count_one w) two
  have hf := op_five_prime w two three four five
  obtain ⟨G,hG,ff⟩ := cd_mul w hf.1 hf.1
  obtain ⟨q,hq,qe⟩ := (rc_cases hG).resolve_left (aq_live w ff hf.2.1 hf.2.1)
  obtain ⟨a,ha,vv⟩ := cd_mul w hv hv
  obtain ⟨b,hb,da⟩ := cd_mul w hd ha
  have nb := aq_live w da (roc_live w (count_one w) two) (aq_live w vv nv nv)
  obtain ⟨K,qb⟩ := plus q b
  have hK := count_add w hq hb qb
  have gk := op_many_succ w (show Smaller Q e o q K from ⟨b,hb,nb,qb⟩) qe
  have bk : Within Q e o b K := ⟨q,hq,an_swap w qb⟩
  obtain ⟨T,hT,dk⟩ := cd_mul w hd hK
  obtain ⟨R,hR,vt⟩ := cd_mul w hv hT
  obtain ⟨H,hH,sq⟩ := cd_mul w hR hR
  obtain ⟨W,hW,dH⟩ := cd_mul w hd hH
  obtain ⟨Y,hY,ww⟩ := cd_mul w hW hW
  refine ⟨Y,hY,?_⟩
  rintro p k i L A U r y Z hp pa pu ke ⟨s,ii,ks⟩ vl rr yy uz
  have hL := rc_succ (rpow_count pa) ke
  obtain ⟨J,ie⟩ := plus i e
  obtain ⟨x,_,dj⟩ := cd_mul w hd (rc_succ (rpow_count pu) ie)
  have lx := op_cap_short_double w two ke ii ks ie ((ri_double w two).mp dj)
  have jk := op_cap_short_index w two three four five ff vv da hK gk bk hp pu ie hL dj lx vl rr yy uz
  have lt := within_trans w lx (op_within_mul w hd jk dj dk)
  have lr := op_within_mul w hv lt vl vt
  have yh := op_mul_limits w hR (count_mul w hv hL vl) lr lr rr sq
  have zw := op_within_mul w hd yh ((ri_double w two).mpr yy) dH
  exact op_cap_short_square w hp pa pu ii ks hW (within_trans w uz zw) ww

#print axioms op_cap_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
