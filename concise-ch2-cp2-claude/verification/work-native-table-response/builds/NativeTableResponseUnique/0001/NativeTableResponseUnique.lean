import NativeTableResponseIdentity

/-! Every comparison projects to one marked-column label. This also forces the alternating reading among all orders. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem path_single (p : Spine Q e f o) (a : Anchor Q e) (probes : PreservesProbes Q K)
    (resp : Responds Q e K) (test : Sample Q e f K) (k : K x y u) (l : K x y v) : u=v := by
  obtain ⟨r,rr,g,_⟩ := pair_value p x y
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (a:=e) (.inl rfl) rr
  obtain ⟨_,sq⟩ := p.product s.1 s.1
  obtain ⟨_,cu⟩ := p.product (product_axis sq) s.1
  have one {z} (m : K x y z) :=
    (path_unit p a resp test rr s sq cu).mp ((project_label p probes g).mp m)
  exact (one k).trans (one l).symm

theorem path_return (p : Spine Q e f o) (a : Anchor Q e) (probes : PreservesProbes Q K)
    (resp : Responds Q e K) (test : Sample Q e f K) : LineRule Q e K := by
  intro D E x y k d g dx ek ry same z
  have inside {w} (h : Return Q e D E w) : K x y w := by
    obtain ⟨_,val,r⟩ := (stop_iff p a test).mpr h
    exact (resp D E x y k d g dx ek ry same _).mpr ⟨_,val,r.path⟩
  refine ⟨fun h => ?_,inside⟩
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  obtain ⟨_,xk⟩ := p.product (d.ray dx) (g.ray ek)
  obtain ⟨_,kx⟩ := p.product (g.ray ek) (d.ray dx)
  obtain ⟨_,ea⟩ := m.sum_exists p.origin one (product_axis xk)
  obtain ⟨_,eb⟩ := m.sum_exists p.origin one (product_axis kx)
  obtain ⟨_,ht⟩ := p.product ea.1 eb.1
  obtain ⟨_,uh⟩ := p.product (product_axis ht) ea.1
  have j := (return_iff p d g dx ek xk kx ea eb ht uh).mpr rfl
  exact path_single p a probes resp test (inside j) h ▸ j

#print axioms path_single
#print axioms path_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
