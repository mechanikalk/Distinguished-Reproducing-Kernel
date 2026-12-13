import NativeProjectiveBalanceInverse
import NativeProjectiveBalanceObstruction

/-! Either complete metric projection recovers every operation, the second projection, and the entire completion. No channel bit, frame or calibrated cell is supplied to the decoder. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem Admits.arithmetic (d : Admits K e f o) (r : Reversal K e o)
    (v : Projected K e f o A) :
    Calculates K e f o A ∧ Agree (Expand K) (Reconstitute A) ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ Ratios K e f o x y q t) ∧
    Extends K (Reconstitute A) e f o := by
  have l := d.complete r
  have w := fixed_iff.mp l.1
  have u := (d.1.same_projections l.1.1 l.2.1).mp v
  obtain ⟨m,_,c,_,b,j⟩ := motion_arithmetic w.synchronized u
  have a := j.mpr (rebuilds_iff.mpr (fixed_datum.mp l.1))
  exact ⟨d.1.same_calculations l.1.1 l.2.1 c,
    fun x y z => (d.expand x y z).trans (a x y z),
    fun x y q t => (b x y q t).trans (d.1.same_ratios l.1.1 l.2.1 x y q t).symm,
    fixed_datum.mpr (rebuilds_iff.mp m),fun x y => (l.2.1 x y).trans (a.edges x y),
    fun x y z k => (a x y z).mp (d.2 x y z k)⟩

theorem Returns.arithmetic (h : Returns K) (m : Frame K e f o) (r : ConstantRow K o e)
    (v : Reading K A) :
    Calculates K e f o A ∧ Agree (Expand K) (Reconstitute A) ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ Ratios K e f o x y q t) ∧
    Extends K (Reconstitute A) e f o := by
  have d := h.admits m r
  have a : Agree (Expand K) (Expand K) := fun _ _ _ => Iff.rfl
  exact d.arithmetic (keep d a (h.2.2 o e r)) (d.input.sound.projected.mpr v)

theorem Returns.shared (h : Returns K) (l : Returns L) (v : Reading K A) (w : Reading L A) :
    Agree K L ∧ Agree (Expand K) (Expand L) := by
  obtain ⟨_,_,_,m,r⟩ := h.1
  obtain ⟨_,_,_,n,s⟩ := l.1
  have a := (h.arithmetic m r v).2.1
  have b := (l.arithmetic n s w).2.1
  have t : Agree (Expand K) (Expand L) :=
    fun x y z => (a x y z).trans (b x y z).symm
  exact ⟨fun x y z => (h.2.1 x y z).trans
    ((extract_under t x y z).trans (l.2.1 x y z).symm),t⟩

theorem Returns.both (h : Returns K) (m : Frame K e f o) (r : ConstantRow K o e) :
    Calculates K e f o (ReadQ K) ∧ Calculates K e f o (ReadS K) ∧
    Agree (Reconstitute (ReadQ K)) (Reconstitute (ReadS K)) ∧
    (∀ x y, ∃ q t, Ratios K e f o x y q t ∧ ShiftBy (KernelEdges K) e f o t q e ∧
      ∀ u v, Ratios K e f o x y u v → u=q ∧ v=t) := by
  have a := h.arithmetic (A:=ReadQ K) m r (.inl fun _ _ _ => Iff.rfl)
  have b := h.arithmetic (A:=ReadS K) m r (.inr fun _ _ _ => Iff.rfl)
  exact ⟨a.1,b.1,fun x y z => (a.2.1 x y z).symm.trans (b.2.1 x y z),
    (h.admits m r).input.sound.measurements⟩

#print axioms Admits.arithmetic
#print axioms Returns.arithmetic
#print axioms Returns.shared
#print axioms Returns.both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
