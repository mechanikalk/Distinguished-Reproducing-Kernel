import BRPoint
import BRThird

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- The square and cube of the slope scale the two coordinates.
    The constants are still read from the two anchors. -/
def BRScale (Q : X → X → Prop) (e o n c d k r h b : X) : Prop :=
  ZRational Q e o r ∧ ¬ SameRow Q r o ∧ am_mul Q e o r r h ∧ am_mul Q e o r h b ∧
    am_mul Q e o h n d ∧ hs_cube Q e o n c ∧ hs_cube Q e o d k

theorem br_units (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b) :
    ZRational Q e o h ∧ ¬ SameRow Q h o ∧ ZRational Q e o b ∧ ¬ SameRow Q b o := by
  obtain ⟨hr,nr,rr,rh,_⟩ := ch
  have hh := zr_mul w hr hr rr
  have nh := aq_live w rr nr nr
  exact ⟨hh,nh,zr_mul w hr hh rh,aq_live w rh nr nh⟩

theorem br_inverse (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b) :
    ∃ s t u, BRScale Q e o d k n c s t u ∧
      (∀ x a, am_mul Q e o h x a ↔ am_mul Q e o t a x) ∧
      (∀ y A, am_mul Q e o b y A ↔ am_mul Q e o u A y) := by
  obtain ⟨hr,nr,rr,rh,hn,old,new⟩ := ch
  obtain ⟨s,axis,ns,_,rs,sr,_⟩ := am_inverse w (zr_axis w hr) nr
  have hs := bp_div w hr (zr_whole w (.inl (count_one w))) nr rs
  obtain ⟨t,ss,_⟩ := am_total w axis s
  obtain ⟨u,st,_⟩ := am_total w axis t
  have th := aq_quad w sr sr ss rr am_one_left
  have ht := aq_quad w rs rs rr ss am_one_left
  have ub := aq_quad w sr th st rh am_one_left
  have bu := aq_quad w rs ht rh st am_one_left
  exact ⟨s,t,u,⟨hs,ns,ss,st,bhc_assoc w th hn am_one_left,new,old⟩,
    fun _ _ => ⟨fun hx => bhc_assoc w th hx am_one_left,fun ta => bhc_assoc w ht ta am_one_left⟩,
    fun _ _ => ⟨fun by' => bhc_assoc w ub by' am_one_left,fun uA => bhc_assoc w bu uA am_one_left⟩⟩

theorem br_send (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b)
    (hx : am_mul Q e o h x a) (bu : am_mul Q e o b U A)
    (pt : BJPoint Q e o c x U) : BJPoint Q e o k a A := by
  obtain ⟨hr,_,rr,rh,hn,old,new⟩ := ch
  have ah := ad_axis w hn
  obtain ⟨g,hh,_⟩ := am_total w ah h
  obtain ⟨l,gh,_⟩ := am_total w (am_closed w hh ah) h
  exact br_point w hr rr rh hh gh (br_cube w hh gh hn old new) hx bu pt

/-- Both point membership and the third abscissa are preserved
    and reflected, even when the two input abscissas agree. -/
theorem br_incidence (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b)
    (hx : am_mul Q e o h x a) (bu : am_mul Q e o b U A) :
    (BJPoint Q e o c x U ↔ BJPoint Q e o k a A) ∧
    ∀ y V z F B G, am_mul Q e o h y F → am_mul Q e o b V B → am_mul Q e o h z G →
      (BJThird Q e o n x U y V z ↔ BJThird Q e o d a A F B G) := by
  obtain ⟨s,t,u,inv,horiz,vert⟩ := br_inverse w ch
  have ta := (horiz x a).mp hx
  have ua := (vert U A).mp bu
  refine ⟨⟨br_send w ch hx bu,br_send w inv ta ua⟩,?_⟩
  obtain ⟨hr,nr,rr,rh,hn,_⟩ := ch
  obtain ⟨hs,ns,ss,st,td,_⟩ := inv
  intro y V z F B G hy bv hz
  exact ⟨br_third w (zr_axis w hr) nr rr rh hn hx bu hy bv hz,
    br_third w (zr_axis w hs) ns ss st td ta ua ((horiz y F).mp hy)
      ((vert V B).mp bv) ((horiz z G).mp hz)⟩

#print axioms BRScale
#print axioms br_units
#print axioms br_inverse
#print axioms br_send
#print axioms br_incidence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
