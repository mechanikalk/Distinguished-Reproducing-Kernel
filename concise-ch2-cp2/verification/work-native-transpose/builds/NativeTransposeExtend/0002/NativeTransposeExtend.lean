import NativeTransposeOrder
import NativeTransposeTwin
import NativeTransposeExchange

/-! Agreement on a single line propagates to every ordered pair, to both signs, and to every label. No pivot is fixed by hypothesis. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o) (anc : Anchor Q e)

include p anc in
theorem Crosses.bridge (r : Crosses (Dual Q e true) D) : Bridge Q Q D := by
  refine ⟨r.1,r.2.1,?_⟩
  intro x y u v dx dy
  obtain ⟨z,_,t,_⟩ := compact_value p x y
  have l := (r.2.2 dx dy _).mp t
  exact ((compact_zero p anc t).symm.trans (compact_zero p anc l)).trans ⟨p.symmetric,p.symmetric⟩

include p in
theorem Crosses.shares (r : Crosses (Dual Q e true) D) (de : D e g) :
    SharesRow (Dual Q e true) Q D e g := by
  intro x u _ dx
  obtain ⟨_,_,k,_⟩ := compact_value p e x
  exact ⟨_,k,(r.2.2 de dx _).mp k⟩

variable (d : Bridge Q Q D) (de : D e g) (h : SharesRow (Dual Q e true) Q D e g)
include p anc d de h

theorem extend_pair (dx : D x u) (dy : D y v) (z : X) :
    Projective.pairing Q e x y z ↔ Projective.pairing Q e v u z := by
  obtain ⟨a,ra,xy,la⟩ := pair_value p x y
  obtain ⟨b,rb,vu,lb⟩ := pair_value p v u
  suffices a=b by
    subst b
    exact ⟨fun k => (la _ k).symm ▸ vu,fun k => (lb _ k).symm ▸ xy⟩
  apply p.axis_unique ra rb
  intro s rs
  rcases p.split rs with hs|ns
  · exact ⟨fun t => (hs _ (p.symmetric t)).elim,fun t => (hs _ (p.symmetric t)).elim⟩
  obtain ⟨M,m,mo,ms⟩ := p.normalize rs ns
  obtain ⟨w,mw⟩ := m.total y
  obtain ⟨r,dr⟩ := d.left w
  have n := transport_parallel d m
  obtain ⟨t,nt⟩ := n.total e
  have j := moved_factor p anc d de h m mo ms nt
  obtain ⟨_,tb⟩ := p.product j.1 rb
  have ru := pair_left p n ⟨_,_,p.bridge_pin d,mo,p.bridge_pin d⟩ nt ⟨_,_,dy,mw,dr⟩ vu tb
  have sym {x y : X} : Q x y ↔ Q y x := ⟨p.symmetric,p.symmetric⟩
  have endpt := (j.reverse p).at_unit p (shared_order p anc d de h tb)
  exact (xy.2 _ _ (move_scale p m mo ms mw)).trans
    ((d.edge dx dr).trans (sym.trans ((pair_hit p ru).trans (endpt.symm.trans sym))))

theorem extend_form (dx : D x u) (dy : D y v) (sign : Bool) (z : X) :
    Projective.form Q e sign x y z ↔ Projective.form Q e sign v u z :=
  exists_congr fun _ => and_congr (extend_pair p anc d de h dx dy _) Iff.rfl

theorem extend_cross (sign : Bool) : Crosses (Dual Q e sign) D :=
  ⟨d.left,d.right,fun dx dy _ =>
    exists_congr fun _ => and_congr (extend_form p anc d de h dx dy sign _) Iff.rfl⟩

#print axioms Crosses.bridge
#print axioms Crosses.shares
#print axioms extend_pair
#print axioms extend_form
#print axioms extend_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
