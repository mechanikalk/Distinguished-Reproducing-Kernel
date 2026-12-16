import RowAreaEffect
import RowAreaCycle

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

variable {R₀ : X → X → X → X → Prop}

def raq_bridge (Q : X → X → Prop) (e f o : X) :=
  ∀ {x y u v a}, wa Q e f o u v a → (ev_link Q x y u v ↔ wa Q e f o x y a)

theorem raq_separate (w : rw_marked Q e o f M D P)
    (all : ∀ k a, wa Q e f o x k a → wa Q e f o y k a) : SameRow Q x y := by
  obtain ⟨a,h⟩ := wa_total w x f
  obtain ⟨b,g⟩ := wa_total w x e
  obtain ⟨c,bc,_⟩ := (an_group w).inverse b
  exact raq_coords w (wa_read w h) (wa_other w (wa_flip w g bc))
    (wa_read w (all f a h)) (wa_other w (wa_flip w (all e b g) bc))

/-- The stationary readout of a simultaneous change is multiplication
    by its area factor, including when this factor vanishes. -/
theorem raq_stationary (w : rw_marked Q e o f M D P) (link : raq_bridge Q e f o)
    (rq : Aligned Q e q) (total : ∀ p, ∃ u, A p u)
    (effect : ∀ {i j u v a b}, A i u → A j v → wa Q e f o i j a →
      am_mul Q e o q a b → wa Q e f o u v b) :
    rf_reproduce Q A x z ↔ am_mul Q e o q x z := by
  constructor
  · intro test
    obtain ⟨t,xt,_⟩ := am_total w rq x
    apply am_move w xt am_refl am_refl
    apply raq_separate w
    intro k b tb
    obtain ⟨u,xu⟩ := total x
    obtain ⟨v,kv⟩ := total k
    obtain ⟨a,h⟩ := wa_total w x k
    obtain ⟨d,ad,_⟩ := am_total w rq a
    have db := wa_unique w (wa_scale w h xt ad) tb
    exact (link (effect xu kv h (am_move w ad am_refl am_refl db))).mp (test xu kv)
  intro xz k u v xu kv
  obtain ⟨a,h⟩ := wa_total w x k
  obtain ⟨b,ab,_⟩ := am_total w rq a
  exact (link (effect xu kv h ab)).mpr (wa_scale w h xz ab)

theorem raq_first (w : rw_marked Q e o f M D P) (link : raq_bridge Q e f o)
    (r : raq_move Q e o R₀) (h : ap_value Q e o x y a) (s : IntrinsicSum Q e a q) :
    rf_reproduce Q (R₀ x y) v z ↔ am_mul Q e o q v z :=
  raq_stationary w link (an_sum_axis w am_unit h.1 s) (r.1 x y)
    (fun m n t p => raq_factor w h s _ _ (r.2 m) (r.2 n) t p)

theorem raq_total (w : rw_marked Q e o f M D P) (link : raq_bridge Q e f o)
    (r : raq_move Q e o R₀) (x y v : X) : ∃ z, rf_action Q R₀ x y v z := by
  obtain ⟨u,vu⟩ := r.1 x y v
  obtain ⟨a,h,_⟩ := ap_total w x y
  obtain ⟨q,rq,s,_⟩ := ah_sum w am_unit h.1
  obtain ⟨z,uz,_⟩ := am_total w rq u
  exact ⟨z,u,vu,(raq_first w link r h s).mpr uz⟩

/-- For the second observation, each displaced vector is read at its
    own output. Both columns carry the first scaling, in addition to
    the change of area of the original map. -/
theorem raq_second (w : rw_marked Q e o f M D P) (link : raq_bridge Q e f o)
    (r : raq_move Q e o R₀) (p : ac_compact Q e o x y c) :
    rf_reproduce Q (rf_action Q R₀ x y) v z ↔ am_mul Q e o c v z := by
  obtain ⟨a,h,q,d,s,qq,qd⟩ := p
  have rq := ad_axis w qq
  refine raq_stationary w link (am_closed w qd (am_closed w qq rq)) (raq_total w link r x y) ?_
  rintro i j u t b l ⟨g,ig,gu⟩ ⟨m,jm,mt⟩ ij bl
  obtain ⟨k,bk,_⟩ := am_total w rq b
  obtain ⟨n,kn,_⟩ := am_total w rq k
  obtain ⟨p,np,_⟩ := am_total w rq n
  have gm := raq_factor w h s i j (r.2 ig) (r.2 jm) ij bk
  have um := wa_scale w gm ((raq_first w link r h s).mp gu) kn
  have ut := raq_scale_two w um ((raq_first w link r h s).mp mt) np
  exact wa_compat w ut am_refl am_refl (am_congr w
    (am_compose w qd (am_compose w qq bk kn) np) bl am_refl am_refl)

#print axioms raq_bridge
#print axioms raq_separate
#print axioms raq_stationary
#print axioms raq_first
#print axioms raq_total
#print axioms raq_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
