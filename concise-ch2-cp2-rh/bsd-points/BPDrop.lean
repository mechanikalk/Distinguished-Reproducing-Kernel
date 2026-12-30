import BPParity
import BPThree

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f n a b g B x d D u : X}

/-- Reading the same x at the two scales gives da = gu after cancellation
    of b. The prime divides g but cannot divide a, so it also divides d.
    This does not require a reduced fraction. -/
theorem bp_divides (w : rw_marked Q e o f M D₀ P)
    (hp : CountPrime Q e o n) (ha : Whole Q e o a) (odd : ¬ BPEven Q e o n a)
    (nb : ¬ SameRow Q b o) (bg : am_mul Q e o b g B) (even : BPEven Q e o n g)
    (Bx : am_mul Q e o B x a) (hd : rc_count Q e o d)
    (db : am_mul Q e o d b D) (Dx : am_mul Q e o D x u) (hu : Whole Q e o u) :
    CountDvd Q e o n d := by
  obtain ⟨s,hs,ns⟩ := even
  have rs := am_star_axis w (whole_real w hs)
  have rb := ad_axis w bg
  obtain ⟨v,da,_⟩ := am_total w (cd_axis w hd) a
  obtain ⟨j,bv,_⟩ := am_total w rb v
  have Da := am_compose w (aq_comm w db rb) da bv
  have Bu := raq_cross w Dx Bx Da
  obtain ⟨k,gu,_⟩ := am_total w (am_closed w ns rs) u
  obtain ⟨_,bk,_⟩ := am_total w rb k
  have kv := (am_cancel w nb bk bv).mpr (am_rev (am_assoc w bg gu Bu bk))
  obtain ⟨l,su,_⟩ := am_total w rs u
  obtain ⟨_,nl,_⟩ := am_total w (cd_axis w hp.1) l
  have ev : BPEven Q e o n v :=
    ⟨l,whole_mul w hs hu su,am_move w nl am_refl am_refl
      (am_trans (am_rev (am_assoc w ns su gu nl)) kv)⟩
  have ed := (bp_even_product w hp (.inl hd) ha da ev).resolve_right odd
  exact bp_even_count w hp hd ed

/-- Divide the test multiplier and the new scale by the same prime. -/
theorem bp_drop (w : rw_marked Q e o f M D₀ P)
    (hp : CountPrime Q e o n) (bg : am_mul Q e o b g B) (even : BPEven Q e o n g)
    (nd : ¬ SameRow Q d o) (db : am_mul Q e o d b D) (ed : CountDvd Q e o n d) :
    ∃ r s t, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ Smaller Q e o r d ∧
      Whole Q e o s ∧ am_mul Q e o r B t ∧ am_mul Q e o D s t := by
  obtain ⟨s,hs,ns⟩ := even
  have rb := ad_axis w bg
  obtain ⟨r,hr,nr⟩ := ed
  have rr := cd_axis w hr
  have drop := cd_drop w hr hp.1 nd (aq_comm w nr rr) hp.2.2.1
  obtain ⟨p,rp,_⟩ := am_total w rr b
  obtain ⟨_,np,_⟩ := am_total w (cd_axis w hp.1) p
  have npD := am_move w np am_refl am_refl (am_rev (am_assoc w nr rp db np))
  obtain ⟨t,rt,_⟩ := am_total w rr B
  exact ⟨r,s,t,hr,fun ro => nd ((am_zero w nr).mpr (.inr ro)),drop,hs,rt,
    am_compose w (aq_comm w npD (am_closed w rp rb)) ns (am_compose w rp bg rt)⟩

#print axioms bp_divides
#print axioms bp_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
