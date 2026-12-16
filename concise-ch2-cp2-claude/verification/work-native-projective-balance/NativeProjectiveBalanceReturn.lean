import NativeProjectiveBalanceNormalize
import NativeProjectiveBalanceReversal

/-! The spread-controlled construction agrees with the earlier chord test on every admissible partial input. The two descriptions have exactly the same fixed tables. -/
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

theorem admits_iff : Admits K e f o ↔ Input K e f o := by
  constructor
  · intro d
    exact ⟨d.1,fun x y z k => (d.1.reply x y z).mpr ((walk_scan d.1 d.anchor x y z).mp
      (d.2 x y z k))⟩
  · intro d
    exact ⟨d.1,fun x y z k => (walk_scan d.1 d.sound.anchor x y z).mpr (d.sound.value _ _ _ k)⟩

theorem Admits.input (d : Admits K e f o) : Input K e f o := admits_iff.mp d

theorem Admits.agree (d : Admits K e f o) :
    Agree (Walk K e f o) (Reread K) :=
  fun x y z => (walk_scan d.1 d.anchor x y z).trans (d.input.sound.reread x y z).symm

theorem Admits.edges (d : Admits K e f o) :
    Equivalent (KernelEdges K) (KernelEdges (Walk K e f o)) :=
  fun x y => (d.input.sound.edges x y).trans (d.agree.edges x y).symm

theorem Admits.rows (d : Admits K e f o) (x z : X) :
    ConstantRow K x z ↔ ConstantRow (Walk K e f o) x z :=
  (d.input.sound.rows x z).trans (forall_congr' fun y => (d.agree x y z).symm)

theorem Admits.repeat (d : Admits K e f o) :
    Agree (Walk K e f o) (Reread (Walk K e f o)) :=
  fun x y z => (d.agree x y z).trans (reread_under d.edges d.rows x y z)

def Fixed (K : X → X → X → Prop) (e f o : X) :=
  Frame K e f o ∧ Agree K (Walk K e f o)

theorem fixed_iff : Fixed K e f o ↔ Whole K e f o := by
  constructor
  · intro h
    have d : Admits K e f o := ⟨h.1,fun x y z => (h.2 x y z).mp⟩
    exact whole_iff.mpr (Paired.fixed_iff.mpr ⟨d.input.sound.1,fun x y z =>
      (h.2 x y z).trans (d.agree x y z)⟩)
  · intro h
    have d := admits_iff.mpr h.1.input
    exact ⟨d.1,fun x y z => (datum_fixed (whole_iff.mp h) x y z).trans (d.agree x y z).symm⟩

theorem fixed_datum : Fixed K e f o ↔ Datum K e f o :=
  fixed_iff.trans whole_iff

theorem Admits.full (d : Admits K e f o) : Fixed K e f o ↔ ∀ x y, ∃ z, K x y z :=
  fixed_datum.trans (rebuilds_iff.symm.trans d.input.full)

#print axioms admits_iff
#print axioms Admits.input
#print axioms Admits.agree
#print axioms Admits.edges
#print axioms Admits.rows
#print axioms Admits.repeat
#print axioms Fixed
#print axioms fixed_iff
#print axioms fixed_datum
#print axioms Admits.full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
