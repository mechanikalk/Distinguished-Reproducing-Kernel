import RowAreaLinear
import ReturnReflexReverse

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

/-- The two channels use the same displacement. Totality and soundness
    suffice even when it returns just one of several names of a row. -/
def raq_move (Q : X → X → Prop) (e o : X) (R₀ : X → X → X → X → Prop) :=
  (∀ x y v, ∃ u, R₀ x y v u) ∧ ∀ {x y v u}, R₀ x y v u → rmv Q e o x y v u

theorem raq_canonical (w : rw_marked Q e o f M D P) :
    raq_move Q e o (rmv Q e o) := ⟨rmv_total w,fun g => g⟩

/-- A common contact keeps the same nonzero coefficient through the
    cycle. Thus this calculation works with either polarity of Q. -/
theorem raq_back (w : rw_marked Q e o f M D P)
    (vk : Q v k) (uk : Q u k) (r : rmv Q e o x k v u) (s : rmv Q e o t k u z) :
    SameRow Q z v ↔ IntrinsicSum Q x t o := by
  obtain ⟨a,b,h,ax,vb⟩ := r
  obtain ⟨c,d,g,ct,ud⟩ := s
  have ae := (ap_contact h).mp vk
  have ca := (ac_level w g.1 h.1 ae).mpr ((ap_contact g).mp uk)
  have at' := am_move w ct ca am_refl am_refl
  have law := an_group w
  obtain ⟨l,xt⟩ := law.reversible.total x t
  obtain ⟨p,al,_⟩ := am_total w h.1 l
  have bd := ag_distrib w xt ax at' al
  have vp := az_rotate w vb bd ud
  have na : ¬ SameRow Q a o := fun h => ra_origin w e ((h e).mp ae)
  have zero := law.reversible.zero law.origin v
  constructor
  · intro zv
    have po := law.cancel vp zero.2 zv
    exact (ag_rows w am_refl am_refl ((am_zero w al).mp po |>.resolve_left na)).mp xt
  intro s
  have po := (am_zero w al).mpr (.inr (law.single xt s))
  exact law.single ((ag_rows w am_refl po am_refl).mp vp) zero.2

theorem raq_cycle (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀) :
    rf_cycle Q R₀ x t ↔ IntrinsicSum Q x t o := by
  constructor
  · rintro ⟨_,_,_,_,vk,uk,m,n,h⟩
    exact (raq_back w vk uk (r.2 m) (r.2 n)).mp h
  intro xt
  obtain ⟨k,nk,q⟩ := rsl_perp w x
  obtain ⟨v,kv⟩ := (ag_classify w k).resolve_left nk
  have vk := w.1 _ _ kv
  obtain ⟨u,m⟩ := r.1 x k v
  have uk : Q u k := by
    obtain ⟨a,b,h,ax,s⟩ := r.2 m
    have xo : Same Q k x o := fun z rz =>
      ⟨fun p => (q z rz p).elim,fun p => (ra_origin w z p).elim⟩
    have bo := ad_compare w nk ax (am_zero_right w h.1) xo
    have g := an_group w
    have vu : Same Q k u v := g.reversible.compatible nk
      (fun _ _ => Iff.rfl) bo s (g.reversible.zero g.origin v).2
    exact (vu k (.inl rfl)).mpr vk
  obtain ⟨z,n⟩ := r.1 t k u
  exact ⟨k,v,u,z,vk,uk,m,n,(raq_back w vk uk (r.2 m) (r.2 n)).mpr xt⟩

#print axioms raq_move
#print axioms raq_canonical
#print axioms raq_back
#print axioms raq_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
