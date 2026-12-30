import BExAt
import BKSign

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A nonnegative prefix of the actual double sums gives a
    nonnegative cleared mass on that same prefix. -/
theorem bdv_mass (w : rw_marked Q e o f M D P)
    (up : BKUp Q e o G r) (mass : BOScan Q e o (BCnPart Q e o G m) o r v) :
    rc_count Q e o v := by
  refine mass (fun i x => Within Q e o i r → rc_count Q e o x)
    (fun _ _ _ xo _ => rc_null xo) ?_ (bo_inside w)
  intro i d a b hi old step hit dr
  have hd := rc_succ hi step
  obtain ⟨_,s,⟨_,_,_,_,q,y,_,_,_,_,hq,_,dy,qy⟩,as'⟩ :=
    hit.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  exact count_add w (old (within_trans w ⟨e,count_one w,step⟩ dr))
    (count_mul w hq (up d y hd dr dy) qy) as'

/-- A single live entry and recurrence of the next pass suffice.
    If the prefix has no negative total, the sign chosen against its
    nonzero mass forces a negative total beyond the prefix. -/
theorem bdv_negative (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (recur : BExRecur Q e o (BODiv Q e o G))
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (da : G d a) (na : ¬ SameRow Q a o) :
    ∃ b, BKDown Q e o G b := by
  obtain ⟨r,m,v,p,q,y,u,j,x,z,hr,_,_,hm,nm,_,mass,_,two,four,fm,_,hj,_,jv,xy,low,_⟩ :=
    bex_at w data hd nd da na
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have force := bex_follow w data recur hr hm nm mass hj jv two four fm xy low
  obtain ⟨n,a',t,_,_,_,hn,_,rn,read,ja,ht,nt,_⟩ :=
    force o e e e o o (rc_null am_refl) (zero e).1 (zero e).1
      (brv_unit w (count_one w)) (rc_null am_refl) am_one_left ⟨r,hr,(zero r).1⟩
  refine ⟨n,(bk_search w data hn).resolve_left ?_⟩
  intro up
  rcases hj with hj|⟨k,hk,kj⟩
  · obtain ⟨s,hs,_,rs⟩ := rn
    have hv := bdv_mass w (fun i a hi ir => up i a hi (within_trans w ir ⟨s,hs,rs⟩)) mass
    have hx := count_mul w hj hv jv
    have hp := rc_succ (count_one w) two
    have hy := count_mul w (count_add w hp hp four) hm fm
    have np := ri_two_live w two
    have ny := aq_live w fm (aq_live w ((ri_double w two).mpr four) np np) nm
    exact read_no_back w (show Smaller Q e o o z from
      ⟨z,count_add w hx hy xy,(ro_rise w (roc_nonnegative w hx) ⟨roc_nonnegative w hy,ny⟩ xy).2,
        (zero z).1⟩) low
  obtain ⟨b,hb,ka⟩ := cd_mul w hk (up n a' hn (bo_inside w) read)
  exact nt (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w ht)
    (ad_right w (an_group w) kj ka ja am_zero_left)).2

#print axioms bdv_mass
#print axioms bdv_negative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
