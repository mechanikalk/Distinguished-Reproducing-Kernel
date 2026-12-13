import NativeProjectiveBalanceTriangles
import NativeProjectiveBalanceDuration
import NativeProjectiveBalanceMetrics

/-! A common transferred value forces the stopping graph. It constrains every existing label, even if some axial inputs have no entry. -/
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

theorem Balanced.stop (d : Balanced K e f o)
    (two : Plus (KernelEdges K) e f e e h)
    (sq : Times (KernelEdges K) e f h h i) (cu : Times (KernelEdges K) e f i h t) :
    K e e z ↔ z=t := by
  obtain ⟨u,k⟩ := d.1.stop
  have a := d.unit two sq cu k
  exact ⟨d.unit two sq cu,fun b => (a.trans b.symm) ▸ k⟩

theorem Balanced.value (d : Balanced K e f o) (k : K x y z)
    (g : Projective.pairing (KernelEdges K) e x y a)
    (ex : Plus (KernelEdges K) e f e a b)
    (bb : Times (KernelEdges K) e f b b j) (jb : Times (KernelEdges K) e f j b c) : z=c := by
  obtain ⟨_,r,v⟩ := d.1.2.2 a g.1 z ((d.1.column g z).mp k)
  obtain ⟨_,_,_,two,sq,cu⟩ := diagonal_exists d.1.spine
  obtain rfl := d.unit two sq cu r
  exact (reached_three d.1.1 d.1.anchor two sq cu ex bb jb).mp v

theorem Balanced.scans (d : Balanced K e f o) (k : K x y z) :
    Scan (KernelEdges K) e x y z := by
  have p := d.1.spine
  obtain ⟨_,r,g,_⟩ := pair_value p x y
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) r
  obtain ⟨_,m⟩ := p.product s.1 s.1
  obtain ⟨_,n⟩ := p.product (product_axis m) s.1
  exact (scan_value p g s m n).mpr (d.value k g s m n)

theorem Balanced.input (d : Balanced K e f o) : Input K e f o :=
  ⟨d.1.1,fun _ _ _ k => (d.1.1.reply _ _ _).mpr (d.scans k)⟩

theorem Balanced.at_unit (d : Balanced K e f o) : AtUnit K e f o :=
  fun _ k => d.1.1.measure.mpr
    ((scan_iff d.1.spine (d.1.spine.unit_pair (.inl rfl))).mp (d.scans k))

#print axioms Balanced.stop
#print axioms Balanced.value
#print axioms Balanced.scans
#print axioms Balanced.input
#print axioms Balanced.at_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
