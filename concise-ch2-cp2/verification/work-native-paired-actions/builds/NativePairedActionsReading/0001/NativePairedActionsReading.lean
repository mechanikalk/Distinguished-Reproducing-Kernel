import NativePairedActionsBootstrap

/-! One unlabelled reading suffices even on partial inputs with one response per probe class. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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

theorem Input.channel (d : Input K e f o) (w : Reading K A) : Reading (Reread K) A :=
  w.imp (fun h x y z => (h x y z).trans (d.sound.preserved.1 x y z))
    (fun h x y z => (h x y z).trans (d.sound.preserved.2 x y z))

theorem Input.decode (d : Input K e f o) (v : Occupied K e o) (w : Reading K A) :
    let Q := KernelEdges K
    Flow.Arithmetic Q e A ∧ AreaArithmetic Q e f A ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ GramAreas Q e f true x y q t) ∧
    Agree (Remeasure A) (Reply K e f o) := by
  have ch : Flow.Channel (KernelEdges K) e A :=
    w.imp (fun h x y z => (h x y z).trans (d.sound.readings.1 x y z))
      (fun h x y z => (h x y z).trans (d.sound.readings.2 x y z))
  have p := d.sound.spine
  have a := d.sound.anchor
  obtain ⟨r,s⟩ := Polar.decode p a (d.comm v) ch
  exact ⟨r,direct_area_arithmetic p a r,s,fun x y z =>
    (remeasure p a (d.comm v) ch x y z).trans
      ((d.sound.dual x y z).symm.trans (d.reply x y z).symm)⟩

theorem Input.returned (d : Input K e f o) (v : Occupied K e o) (w : Reading K A) :
    Agree (Remeasure A) (Reread K) :=
  fun x y z => ((d.decode v w).2.2.2 x y z).trans (d.reply x y z)

theorem Input.unique (d : Input K e f o) (v : Occupied K e o) (w : Reading K A) :
    let J := Remeasure A
    Rebuilds J e f o ∧ Reading J A ∧ (∀ x y z, K x y z → J x y z) ∧
    ∀ L g i j, Rebuilds L g i j → Reading L A → e=g ∧ o=j ∧ Agree J L := by
  obtain ⟨h,r,q,_,one⟩ := (d.synchronized v).unique (d.channel w)
  exact ⟨rebuilds_iff.mpr (quadrance_iff.mpr ⟨h,q⟩),r,
    fun x y z k => (d.returned v w x y z).mpr (d.sound.2 x y z k),
    fun _ _ _ _ l a => one _ _ _ _ (quadrance_iff.mp (rebuilds_iff.mp l)).1 a
       (.inl (quadrance_iff.mp (rebuilds_iff.mp l)).2)⟩

theorem Input.pair (d : Input K e f o) (v : Occupied K e o) (w : Reading K A) :
    ∃ L, Polar.Closure (Remeasure A) L e f o ∧
      ∀ B, Polar.Closure (Remeasure A) B e f o → Agree B L :=
  bootstrap.mp (d.unique v w).1

theorem Rebuilds.occupied (h : Rebuilds K e f o) : Occupied K e o :=
  h.1.occupied.mpr (visible_of_total (h.input.full.mp h))

theorem Rebuilds.recover (h : Rebuilds K e f o) (w : Reading K A) :
    Agree (Remeasure A) K :=
  fun x y z => ((h.input.decode h.occupied w).2.2.2 x y z).trans (h.2 x y z).symm

theorem Rebuilds.shared (h : Rebuilds K e f o) (w : Reading K A)
    (l : Rebuilds L g i j) (r : Reading L A) :
    e=g ∧ o=j ∧ Agree K L := by
  obtain ⟨a,b,t⟩ := (h.input.unique h.occupied w).2.2.2 L g i j l r
  exact ⟨a,b,fun x y z => (h.recover w x y z).symm.trans (t x y z)⟩

#print axioms Input.channel
#print axioms Input.decode
#print axioms Input.returned
#print axioms Input.unique
#print axioms Input.pair
#print axioms Rebuilds.occupied
#print axioms Rebuilds.recover
#print axioms Rebuilds.shared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
