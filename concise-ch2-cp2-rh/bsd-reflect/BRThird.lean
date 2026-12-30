import BZReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h k m n p r x y z A B K U V : X}

/-- Multiplying the slope by r and the horizontal distance by h
    multiplies both the intercept and the ordinate by b = rh. -/
theorem br_line_at (w : rw_marked Q e o f M D P)
    (rh : am_mul Q e o r h b) (hn : am_mul Q e o h n d)
    (hx : am_mul Q e o h x a) (bu : am_mul Q e o b U A)
    (rm : am_mul Q e o r m p) (bk : am_mul Q e o b k K)
    (line : BPLineAt Q e o n m k x U) : BPLineAt Q e o d p K a A := by
  obtain ⟨s,t,xn,ms,tk⟩ := line
  obtain ⟨S,hs,_⟩ := am_total w (ad_axis w hn) s
  obtain ⟨T,bt,_⟩ := am_total w (ad_axis w bu) t
  exact ⟨S,T,ag_distrib w xn hx hn hs,aq_quad w rh ms rm hs bt,ag_distrib w tk bt bk bu⟩

/-- The two terms in the contact equation scale by the same
    factor because r times b is h squared. -/
theorem br_contact (w : rw_marked Q e o f M D P)
    (rr : am_mul Q e o r r h) (rh : am_mul Q e o r h b)
    (hx : am_mul Q e o h x a) (bu : am_mul Q e o b U A)
    (rm : am_mul Q e o r m p) (hit : BPContact Q e o m x U) : BPContact Q e o p a A := by
  obtain ⟨i,j,l,t,xx,ii,ji,mu,tt⟩ := hit
  have ah := ad_axis w hx
  obtain ⟨q,hh,_⟩ := am_total w ah h
  have rb := bhc_assoc w rr rh hh
  have aq := am_closed w hh ah
  obtain ⟨I,qi,_⟩ := am_total w aq i
  obtain ⟨J,qj,_⟩ := am_total w aq j
  obtain ⟨L,ql,_⟩ := am_total w aq l
  obtain ⟨T,qt,_⟩ := am_total w aq t
  exact ⟨I,J,L,T,aq_quad w hh xx hx hx qi,ag_distrib w ii qi qi qj,
    ag_distrib w ji qj qi ql,aq_quad w rb mu rm bu qt,ag_distrib w tt qt qt ql⟩

/-- A live scale preserves distinct abscissas and repeated contacts.
    In both cases the remaining abscissa scales by r². -/
theorem br_third (w : rw_marked Q e o f M D P)
    (ar : Aligned Q e r) (nr : ¬ SameRow Q r o)
    (rr : am_mul Q e o r r h) (rh : am_mul Q e o r h b)
    (hn : am_mul Q e o h n d) (hx : am_mul Q e o h x a)
    (bu : am_mul Q e o b U A) (hy : am_mul Q e o h y c)
    (bv : am_mul Q e o b V B) (hz : am_mul Q e o h z g)
    (line : BJThird Q e o n x U y V z) : BJThird Q e o d a A c B g := by
  obtain ⟨m,l,u,xy,lz,mm,branch⟩ := line
  obtain ⟨p,rm,_⟩ := am_total w ar m
  have ah := ad_axis w hn
  obtain ⟨L,hl,_⟩ := am_total w ah l
  obtain ⟨T,hu,_⟩ := am_total w ah u
  refine ⟨p,L,T,ag_distrib w xy hx hy hl,ag_distrib w lz hl hz hu,
    aq_quad w rr mm rm rm hu,?_⟩
  have eq := am_cancel w (aq_live w rr nr nr) hx hy
  rcases branch with ⟨ne,k,left,right⟩|⟨same,hit⟩
  · obtain ⟨K,bk,_⟩ := am_total w (ad_axis w bu) k
    exact .inl ⟨fun ac => ne (eq.mpr ac),K,br_line_at w rh hn hx bu rm bk left,
      br_line_at w rh hn hy bv rm bk right⟩
  exact .inr ⟨eq.mp same,br_contact w rr rh hx bu rm hit⟩

#print axioms br_line_at
#print axioms br_contact
#print axioms br_third
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
