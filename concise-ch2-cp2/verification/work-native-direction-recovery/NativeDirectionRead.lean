import NativeDirectionPlane
import NativeDirectionRange

/-! Recover both compact readings, operations and the two signed tables
from a single table with no tag. Incidence is detected by row omissions.
No limit, integer enumeration or fourth-order motion enters. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

structure Reading (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) : Prop where
  decodes : Flow.Decodes Q e A
  arithmetic : Flow.Arithmetic Q e A
  first : Flow.IsQuadrance A ↔ Agree A (quadrance Q e true)
  second : ¬ Flow.IsQuadrance A ↔ Agree A (spread Q e true)
  full : Filled (Flow.Rebuild A)
  fixed : ∀ x y q t, Fill (Flow.Rebuild A) x y q t ↔ Flow.Rebuild A x y q t

theorem Mobile.read (m : Mobile Q e f i) (a : Flow.Channel Q e A) : Reading Q e A := by
  have p := m.panel
  have clean := m.bootstrap.clean
  obtain ⟨d,qu,sp⟩ := Flow.decode p clean (repeatable p (mobile_iff.mp m).2) a
  have frag := d.fragment p clean a
  exact ⟨d,Flow.arithmetic d.contact d.unit,qu,sp,frag.filled,frag.fixed⟩

theorem Mobile.decode (m : Mobile Q e f i) (a : Flow.Channel Q e A) :
    Mobile (Flow.Contact A) e f i ∧ Flow.Channel (Flow.Contact A) e A := by
  have s := (m.read a).decodes.contact
  exact ⟨m.transfer s,a.transfer s⟩

def Observed (A : X → X → X → Prop) :=
  (∀ x y, ∃ z, A x y z) ∧
  ∃ e f, PlaneData (Flow.Contact A) e f ∧ Flow.Describes A (Flow.Contact A) e

theorem exact_reading (m : Mobile Q e f i) (total : ∀ x y, ∃ z, A x y z)
    (a : Flow.Describes A Q e) : Flow.Channel Q e A := by
  have p := m.panel
  rcases a with qu|sp
  · left
    intro x y z
    refine ⟨fun a => qu a,?_⟩
    rintro ⟨t,k⟩
    obtain ⟨v,h⟩ := total x y
    exact ((p.measurements.unique true x y z t k).1 v |>.mp (qu h)) ▸ h
  · right
    intro x y z
    refine ⟨fun a => sp a,?_⟩
    rintro ⟨q,k⟩
    obtain ⟨v,h⟩ := total x y
    exact ((p.measurements.unique true x y q z k).2 v |>.mp (sp h)) ▸ h

theorem observed_iff :
    Observed A ↔ ∃ Q e f i, Mobile Q e f i ∧ Flow.Channel Q e A := by
  constructor
  · rintro ⟨total,e,f,d,a⟩
    obtain ⟨i,m⟩ := plane_iff.mp d
    exact ⟨_,e,f,i,m,exact_reading m total a⟩
  · rintro ⟨Q,e,f,i,m,a⟩
    obtain ⟨n,c⟩ := m.decode a
    refine ⟨?_,e,f,n.plane,c.imp (fun h _ _ _ k => (h _ _ _).mp k)
      (fun h _ _ _ k => (h _ _ _).mp k)⟩
    intro x y
    obtain ⟨q,t,g,_⟩ := m.bootstrap.full x y
    exact a.elim (fun h => ⟨q,(h _ _ _).mpr ⟨t,g⟩⟩) (fun h => ⟨t,(h _ _ _).mpr ⟨q,g⟩⟩)

theorem Observed.solution (h : Observed A) :
    ∃ e f, let Q := Flow.Contact A
      PlaneData Q e f ∧ Flow.Channel Q e A ∧ Reading Q e A ∧ Basis.Bootstrap Q e f := by
  obtain ⟨_,_,_,_,m,a⟩ := observed_iff.mp h
  obtain ⟨n,c⟩ := m.decode a
  exact ⟨_,_,n.plane,c,n.read c,n.bootstrap⟩

theorem paired (m : Mobile Q e f i) (a : Flow.Channel Q e A) (b : Flow.Channel Q e B) :
    (∀ x y q t, Flow.Rebuild A x y q t ↔ Flow.Rebuild B x y q t) ∧
    (∀ s, Agree (Flow.Signed A s) (Flow.Signed B s)) := by
  have u := m.read a
  have v := m.read b
  exact ⟨fun x y q t => (u.decodes.read x y q t).trans (v.decodes.read x y q t).symm,
    fun s x y z => (u.arithmetic.signed s x y z).trans (v.arithmetic.signed s x y z).symm⟩

#print axioms Mobile.read
#print axioms observed_iff
#print axioms Observed.solution
#print axioms paired
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
