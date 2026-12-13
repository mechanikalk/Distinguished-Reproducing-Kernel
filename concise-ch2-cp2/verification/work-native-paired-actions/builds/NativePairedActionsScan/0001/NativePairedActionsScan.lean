import NativePairedActionsLocal
import NativePairedActionsDensity

/-! One column of chord densities is read at the radial representative of each comparison. The return operator uses the table alone and checks every constant-row label. -/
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

def Scan (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, Radial Q e a ∧ SameProbes Q x y a e ∧ Density Q e a z

def Reread (K : X → X → X → Prop) (x y z : X) :=
  ∀ v e, ConstantRow K v e → Scan (KernelEdges K) e x y z

def Coherent (K : X → X → X → Prop) :=
  ∀ x y z, K x y z → Reread K x y z

def Marked (K : X → X → X → Prop) (e f o : X) :=
  Frame K e f o ∧ ∃ v, ConstantRow K v e

theorem scan_iff (p : Spine Q e f o) (g : Projective.pairing Q e x y a) :
    Scan Q e x y z ↔ Density Q e a z := by
  constructor
  · rintro ⟨_,r,s,v⟩
    obtain rfl := (probe_equal p g (p.unit_pair r)).mp s
    exact v
  · exact fun h => ⟨_,g.1,(probe_equal p g (p.unit_pair g.1)).mpr rfl,h⟩

theorem scan_value (p : Spine Q e f o) (g : Projective.pairing Q e x y a)
    (ea : Plus Q e f e a h) (sq : Times Q e f h h i) (cu : Times Q e f i h c) :
    Scan Q e x y z ↔ z=c :=
  (scan_iff p g).trans (density_iff p ea sq cu)

theorem scan_total (p : Spine Q e f o) (x y : X) : AxisValue Q e (Scan Q e x y) := by
  obtain ⟨_,r,g,_⟩ := pair_value p x y
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (depth_unit p).radial r
  obtain ⟨_,sq⟩ := p.product s.1 s.1
  obtain ⟨_,cu⟩ := p.product (product_axis sq) s.1
  exact ⟨_,product_axis cu,(scan_value p g s sq cu).mpr rfl,fun _ => (scan_value p g s sq cu).mp⟩

#print axioms Scan
#print axioms Reread
#print axioms Coherent
#print axioms Marked
#print axioms scan_iff
#print axioms scan_value
#print axioms scan_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
