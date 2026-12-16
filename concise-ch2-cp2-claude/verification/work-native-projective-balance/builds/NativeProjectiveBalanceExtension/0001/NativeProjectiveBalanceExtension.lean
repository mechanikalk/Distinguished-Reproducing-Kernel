import NativeProjectiveBalanceReturn
import NativeProjectiveBalanceRetention

/-! The common reversal is necessary and sufficient for a compatible completion. A completion here preserves every present label and the full incidence relation. -/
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

def Extends (K L : X → X → X → Prop) (e f o : X) :=
  Fixed L e f o ∧ Equivalent (KernelEdges K) (KernelEdges L) ∧
    ∀ x y z, K x y z → L x y z

theorem Fixed.admits (d : Fixed K e f o) : Admits K e f o :=
  ⟨d.1,fun x y z => (d.2 x y z).mp⟩

theorem Fixed.reversal (d : Fixed K e f o) : Reversal K e o :=
  (reversal_iff d.1).mpr (fixed_iff.mp d).commutative

theorem frame_scan (d : Frame K e f o) (g : Equivalent (KernelEdges K) (KernelEdges L))
    (l : Fixed L e f o) : Agree (Walk K e f o) L := by
  have a := anchor_under g.reverse l.admits.anchor
  exact fun x y z => (walk_scan d a x y z).trans ((scan_under g e x y z).trans
    ((walk_scan l.1 l.admits.anchor x y z).symm.trans (l.2 x y z).symm))

theorem Extends.reverse (d : Frame K e f o) (u : Extends K L e f o) :
    Reversal K e o :=
  (reversal_iff d).mpr ((central_iff d.spine).mp
    (central_under u.2.1.reverse ((central_iff u.1.1.spine).mpr
      (fixed_iff.mp u.1).commutative)))

theorem Extends.admits (d : Frame K e f o) (u : Extends K L e f o) :
    Admits K e f o :=
  ⟨d,fun x y z k => (frame_scan d u.2.1 u.1 x y z).mpr (u.2.2 x y z k)⟩

theorem Admits.complete (d : Admits K e f o) (r : Reversal K e o) :
    Extends K (Walk K e f o) e f o := by
  have h := d.input.sound
  have l : Agree (Walk K e f o) (Dual (KernelEdges K) e true) := fun x y z =>
    (d.agree x y z).trans (h.dual x y z)
  exact ⟨fixed_datum.mpr (regenerate d.1.spine d.anchor ((reversal_iff d.1).mp r) l
    (L:=Dual (KernelEdges K) e false) (fun _ _ _ => Iff.rfl)).1,d.edges,d.2⟩

theorem completion_iff (d : Frame K e f o) :
    (∃ L, Extends K L e f o) ↔ Admits K e f o ∧ Reversal K e o :=
  ⟨fun ⟨_,h⟩ => ⟨h.admits d,h.reverse d⟩,fun h => ⟨_,h.1.complete h.2⟩⟩

theorem Admits.unique (d : Admits K e f o) (r : Reversal K e o) :
    let J := Walk K e f o
    Extends K J e f o ∧ ∀ L, Extends K L e f o → Agree J L :=
  ⟨d.complete r,fun _ u => frame_scan d.1 u.2.1 u.1⟩

#print axioms Extends
#print axioms Fixed.admits
#print axioms Fixed.reversal
#print axioms frame_scan
#print axioms Extends.reverse
#print axioms Extends.admits
#print axioms Admits.complete
#print axioms completion_iff
#print axioms Admits.unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
