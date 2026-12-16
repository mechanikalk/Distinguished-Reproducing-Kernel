import NativeHomogeneousDual

/-! Perpendicular extension and separation by transport of a silent class. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem normal_live (p : Spine Q e f o) (u : Normal Q x) : ¬ Origin Q x := by
  obtain ⟨_,_,_,_,edge⟩ := u
  exact fun hx => hx _ (p.symmetric edge)

/- Carry the entire silent class of x to the distinguished scalar ray.
   Neither the length of x nor a normalization of the axes is needed. -/
theorem silent_ray (p : Spine Q e f o) (nx : ¬ Origin Q x) :
    ∃ D, Bridge Q Q D ∧ ∀ {y t}, D y t → (Same Q x o y ↔ Radial Q e t) := by
  obtain ⟨_,_,d,dx,rx⟩ := p.orbits.transitive x
  obtain ⟨_,m,ef,_⟩ := p.exchange
  have change := p.change rx (fun h => nx ((d.origin dx).mpr h))
  have od := p.bridge_pin d
  have om := p.bridge_pin m
  refine ⟨_,compose_bridge d m,?_⟩
  rintro y t ⟨_,dy,mt⟩
  exact ⟨fun s => (p.low t).mpr (m.same ef om mt ((change _ _).mp (d.same dx od dy s))),
    fun r => d.flip.same dx od dy ((change _ _).mpr (m.flip.same ef om mt ((p.low t).mp r)))⟩

theorem normal_span_of_live (p : Spine Q e f o) (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (r : Same Q x o y) (b : Same Q x o z) (d : Same Q y o z) : z=o := by
  obtain ⟨_,m,fibre⟩ := silent_ray p nx
  obtain ⟨_,my⟩ := m.left y
  obtain ⟨_,mz⟩ := m.left z
  have change := p.change ((fibre my).mp r) (fun h => ny ((m.origin my).mpr h))
  have eq := p.silent ((fibre mz).mp b)
    ((change _ _).mp (m.same my (p.bridge_pin m) mz d))
  exact p.pin ((m.origin mz).mpr (eq.symm ▸ p.origin))

theorem normal_extend_live (p : Spine Q e f o) (a : Anchor Q e) (nx : ¬ Origin Q x) :
    ∃ y, Normal Q y ∧ Same Q x o y := by
  obtain ⟨_,m,fibre⟩ := silent_ray p nx
  obtain ⟨_,my⟩ := m.right e
  obtain ⟨_,_,ho,_,s,edge⟩ := a
  exact ⟨_,normal_image m.flip my ⟨_,_,ho,s,edge⟩,(fibre my).mpr (.inl rfl)⟩

theorem normal_span (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (u : Normal Q x) (v : Normal Q y) (r : Same Q x o y) (b : Same Q x o z)
    (d : Same Q y o z) : z=o := by
  clear a c
  exact normal_span_of_live p (normal_live p u) (normal_live p v) r b d

theorem normal_extend (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (u : Normal Q x) : ∃ y, Normal Q y ∧ Same Q x o y := by
  clear c
  exact normal_extend_live p a (normal_live p u)

#print axioms normal_live
#print axioms silent_ray
#print axioms normal_span_of_live
#print axioms normal_extend_live
#print axioms normal_span
#print axioms normal_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
