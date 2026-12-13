import NativeShearSound

/-! Rescale each column, then undo both changes in the same order. Uniqueness at the seed forces commutation of the two motions. -/
shear adds the same term to both products in the difference. -/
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
theorem seed_commute (p : Spine Q e f o) (s : ∀ z, GeneratedPair Q e f e f z → z=e) :
    Commute Q := by
  apply (commute_iff p).mpr
  intro M N m n mo no a b u v ma nb mu nv
  obtain ⟨w,nw⟩ := n.total f
  obtain ⟨_,mi⟩ := m.onto e
  obtain ⟨_,ni⟩ := n.onto e
  obtain ⟨r,mr⟩ := m.onto v
  obtain ⟨t,nt⟩ := n.onto r
  have g := generated_stable Q e f
  have me := move_scale p m mo ma ma
  have first := g.first g.seed me me
  have second := g.second first (move_scale p n no nb nw) (move_scale p n no nb nv)
  have back := g.first second (move_scale p (parallel_reverse m) mo mi ma)
    (move_scale p (parallel_reverse m) mo mi mr)
  have loop := g.second back (move_scale p (parallel_reverse n) no ni nw)
    (move_scale p (parallel_reverse n) no ni nt)
  obtain rfl := s t loop
  obtain rfl := p.axis_unique (p.parallel_axis n no (.inl rfl) nt)
    (p.parallel_axis n no (.inl rfl) nb) ((n.compare p.unit nt nb).mp ident)
  have ra := p.parallel_axis m mo (.inl rfl) ma
  exact p.axis_unique (p.parallel_axis m mo (p.parallel_axis n no (.inl rfl) nt) mu)
    (p.parallel_axis n no ra nv) ((m.compare p.unit mu mr).mp ident)

theorem seed_radial (p : Spine Q e f o) (h : GeneratedPair Q e f x y z) : Radial Q e z := by
  exact h (fun _ _ t => Radial Q e t) ⟨.inl rfl,
    fun r _ t => product_axis (scaled_value p r t),
    fun r _ t => product_axis (scaled_value p r t),fun r _ => r,fun r _ => r⟩

#print axioms seed_commute
#print axioms seed_radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
