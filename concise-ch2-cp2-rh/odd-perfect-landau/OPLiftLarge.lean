import OPLiftRange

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

/-- For positive h, its square contains a unit. Thus N(h) ≤ 2h²,
    and two copies of N(h) fit inside the square of 2h. -/
theorem op_lift_half (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (h2 : am_mul Q e o h h i)
    (ie : IntrinsicSum Q i e b) (bb : IntrinsicSum Q b b v) :
    Within Q e o v a := by
  have hi := count_mul w hh hh h2
  obtain ⟨j,hj,je⟩ := (rc_cases hi).resolve_left (aq_live w h2 nh nh)
  obtain ⟨u,_,hx⟩ := cd_mul w hh (count_add w hh hh dbl)
  have ii := ag_distrib w dbl h2 h2 hx
  have uu := ad_right w (an_group w) dbl hx hx xx
  have bu := (op_shift w ie ii).mpr ⟨j,hj,an_swap w je⟩
  exact op_within_mul w (rc_succ (count_one w) two) bu
    ((ri_double w two).mpr bb) ((ri_double w two).mpr uu)

/-- A prime of the lift above half of p cannot occur in N(h).
    It must divide p, where any proper divisor would be too small. -/
theorem op_lift_large (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (pd : IntrinsicSum Q p d g) (gh : am_mul Q e o g h z)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s) :
    (CountPrime Q e o p ↔ ∃ r t, CountPrime Q e o r ∧ CountDvd Q e o r s ∧
      IntrinsicSum Q r r t ∧ Smaller Q e o p t) ∧
    (∀ r t, CountPrime Q e o r → CountDvd Q e o r s →
      IntrinsicSum Q r r t → Smaller Q e o p t →
      SameRow Q r p ∧ CountMultiplicity Q e o r s d) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have hx := count_add w hh hh dbl
  have ha := count_mul w hx hx xx
  have hp := rc_succ ha ae
  have np := roc_live w ha ae
  obtain ⟨q,hq,pp⟩ := cd_mul w hp hp
  obtain ⟨i,hi,h2⟩ := cd_mul w hh hh
  obtain ⟨b,ie⟩ := plus i e
  have hb := rc_succ hi ie
  obtain ⟨v,bb⟩ := plus b b
  have va := op_lift_half w two hh nh dbl xx h2 ie bb
  obtain ⟨qb,_,_,_,full⟩ := op_lift_complete w two hh dbl xx ae pd pp gh zz ce h2 ie
  have hit : ∀ r t, CountPrime Q e o r → CountDvd Q e o r s →
      IntrinsicSum Q r r t → Smaller Q e o p t → SameRow Q r p ∧ CountPrime Q e o p := by
    intro r t hr rs rr pt
    have rq := (count_euclid w hr hq hb qb rs).resolve_right (by
      intro rb
      have le := divisor_within w hr.1 (roc_live w hi ie) rb
      have tv := op_within_mul w hd le ((ri_double w two).mpr rr) ((ri_double w two).mpr bb)
      exact read_no_back w pt (within_trans w tv (within_trans w va ⟨e,one,ae⟩)))
    have rp := (count_euclid w hr hp hp pp rq).elim (fun h => h) (fun h => h)
    have pr := (hs_row_cases w p r).resolve_right
      (fun diff => read_no_back w pt (op_twice w hr.1 np rp diff rr))
    exact ⟨am_rev pr,hp,np,fun pe => hr.2.2.1 (am_trans (am_rev pr) pe),
      fun u y hu hy uy => hr.2.2.2 u y hu hy (am_move w uy am_refl am_refl pr)⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro prime
    obtain ⟨t,pt⟩ := plus p p
    have ps := cd_trans w (show CountDvd Q e o p q from ⟨p,hp,pp⟩)
      (show CountDvd Q e o q s from ⟨b,hb,qb⟩)
    exact ⟨p,t,prime,ps,pt,p,hp,np,pt⟩
  · rintro ⟨r,t,hr,rs,rr,pt⟩
    exact (hit r t hr rs rr pt).2
  intro r t hr rs rr pt
  obtain ⟨rp,prime⟩ := hit r t hr rs rr pt
  exact ⟨rp,multiplicity_move w (full prime) (am_rev rp)⟩

#print axioms op_lift_half
#print axioms op_lift_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
