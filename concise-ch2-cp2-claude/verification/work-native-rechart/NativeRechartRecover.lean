import NativeTransposeDual

/-! A nonzero point realizes every scalar by varying the second input of its pairing. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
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
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem pair_zero_left (p : Spine Q e f o) (y : X) : Projective.pairing Q e o y o :=
  origin_pair p y

theorem row_probe_value (p : Spine Q e f o) (nx : ¬ Origin Q x) (ra : Radial Q e a) :
    ∃ v, Projective.pairing Q e x v a := by
  obtain ⟨c,d,g⟩ := p.cover x
  have m := Seed.moves p.incidence p.moves
  have sum := m.plus_zero ra p.origin
  rcases p.split g.1 with hc|nc
  · have nd : ¬ Origin Q d := by
      intro hd
      obtain rfl := p.pin hc
      obtain rfl := p.pin hd
      have same := p.labels g (p.row_zero (zero_axis p.origin))
      exact nx (fun z hz => p.origin z ((same z).mp hz))
    obtain ⟨_,rt,dt,_⟩ := p.divide_left g.2.1 nd ra
    obtain ⟨_,adj⟩ := adjoint_exists p rt
    obtain ⟨_,v⟩ := p.incidence.make p.moves (zero_axis p.origin) adj.1
    exact ⟨_,pair_grid p g v (adjoint_zero p) (adj.reverse p) (p.times_zero_right g.1) dt
      (m.commute p.origin sum)⟩
  obtain ⟨_,rt,ct,_⟩ := p.divide_left g.1 nc ra
  obtain ⟨_,adj⟩ := adjoint_exists p rt
  exact ⟨_,pair_grid p g (p.row_zero adj.1) (adj.reverse p) (adjoint_zero p) ct
    (p.times_zero_right g.2.1) sum⟩

#print axioms pair_zero_left
#print axioms row_probe_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
