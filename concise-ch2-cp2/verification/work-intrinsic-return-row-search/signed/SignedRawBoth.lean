import SignedRawProduct
import SignedMate
import TransportCompose

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Reflecting the second argument exchanges the two responses by
    the same extended reciprocal as reflecting the first argument. -/
theorem hs_raw_right (w : rw_marked Q e o f M D P)
    (yz : IntrinsicSum Q y z o) (h : ac_compact Q e o x y u)
    (g : ac_partner Q e o x z v) : ac_recip Q e o u v := by
  obtain ⟨i,xy,iu⟩ := h
  obtain ⟨j,k,t,xz,jk,kt,tv⟩ := g
  obtain ⟨l,ji⟩ := (an_group w).reversible.total j i
  have lo := ap_unique w (ah_add_right w xz xy (an_swap w yz) ji) (ap_null w (ra_origin w) x)
  have ik := (an_group w).cancel ji jk lo
  have ut := ac_shift_unique w iu kt ik
  rcases tv with ⟨to',vo⟩|m
  · exact .inl ⟨am_trans ut to',vo⟩
  exact .inr (am_move w m (am_rev ut) am_refl am_refl)

/-- The pairing of reciprocal scalar names is the reciprocal of
    their pairing. This includes zero in either slot. -/
theorem hs_raw_invert (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y q)
    (xu : ac_recip Q e o x u) (yv : ac_recip Q e o y v) (qr : ac_recip Q e o q r) :
    ap_value Q e o u v r := by
  have rx := ta_recip_axis w (hs_inverse_flip w xu)
  have ry := ta_recip_axis w (hs_inverse_flip w yv)
  obtain ⟨b,rb,yb,_⟩ := am_star_total w ry
  obtain ⟨c,bc⟩ := ac_recip_total w rb
  obtain ⟨p,xb,_⟩ := am_total w rx b
  have pq := ap_unique w (ah_right w (ap_scalar w rx) yb (am_one_right w ry) xb) xy
  have xq := am_move w xb am_refl am_refl pq
  exact ah_right w (ap_scalar w (ta_recip_axis w xu)) (ac_star_recip w yb yv bc)
    (am_one_right w (ta_recip_axis w yv)) (ta_recip_mul w xq xu bc qr)

/-- Coupled closure. Fix the initial compact path. Reflect its outer
    endpoints for the partner path, leaving the middle point alone.
    The closing points are opposite and the paired readings reciprocal.
    The compact choice precedes every choice of partner output names. -/
theorem hs_raw_coupled (w : rw_marked Q e o f M D P)
    (ax : ac_compact Q e o a b x) (cy : ac_compact Q e o b c y) :
    ∃ d n u v q r, IntrinsicSum Q d n o ∧ ac_compact Q e o d b u ∧
      ac_compact Q e o b d v ∧ ap_value Q e o x y q ∧ ap_value Q e o u v q ∧
      ac_recip Q e o q r ∧
      ∀ {i j p t l m}, IntrinsicSum Q a i o → IntrinsicSum Q c j o →
        ac_partner Q e o i b p → ac_partner Q e o b j t →
        ac_partner Q e o n b l → ac_partner Q e o b n m →
        ap_value Q e o p t r ∧ ap_value Q e o l m r := by
  obtain ⟨d,u,v,q,du,dv,xy,uv⟩ := hs_raw_close w ax cy
  obtain ⟨n,dn,_⟩ := (an_group w).inverse d
  obtain ⟨r,qr⟩ := ac_recip_total w xy.1
  refine ⟨d,n,u,v,q,r,dn,du,dv,xy,uv,qr,?_⟩
  intro i j p t l m ai cj ip jt nl nm
  exact ⟨hs_raw_invert w xy (ac_duality w (an_swap w ai) ax ip) (hs_raw_right w cj cy jt) qr,
    hs_raw_invert w uv (ac_duality w (an_swap w dn) du nl) (hs_raw_right w dn dv nm) qr⟩

theorem hs_raw_close_partner (w : rw_marked Q e o f M D P)
    (ax : ac_partner Q e o a b x) (cy : ac_partner Q e o b c y) :
    ∃ d u v q, ac_partner Q e o d b u ∧ ac_partner Q e o b d v ∧
      ap_value Q e o x y q ∧ ap_value Q e o u v q := by
  obtain ⟨i,ai,_⟩ := (an_group w).inverse a
  obtain ⟨j,cj,_⟩ := (an_group w).inverse c
  obtain ⟨_,ip,_⟩ := (ac_total w i b).1
  obtain ⟨_,jt,_⟩ := (ac_total w b j).1
  obtain ⟨_,d,_,_,_,q,_,_,_,_,_,_,close⟩ := hs_raw_coupled w ip jt
  obtain ⟨u,du,_⟩ := (ac_total w d b).2
  obtain ⟨v,dv,_⟩ := (ac_total w b d).2
  exact ⟨d,u,v,q,du,dv,close (an_swap w ai) (an_swap w cj) ax cy du dv⟩

#print axioms hs_raw_right
#print axioms hs_raw_invert
#print axioms hs_raw_coupled
#print axioms hs_raw_close_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
